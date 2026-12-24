//! How many cycles a processor needs for a run, computed from what the run did.
//!
//!     race trace N ENOUGH | clock COSTS STEPS
//!     race trace N ENOUGH | clock places
//!     race trace N ENOUGH | clock rounds
//!
//! `race trace` lets the real processor stop after each instruction, and writes down where the
//! instruction is and what is in the registers. STEPS says for each place in the code what the
//! instruction there does, and COSTS describes the processor. `scripts/clock` writes both.
//! The second form only says which places ran, and the third which way through the loop with the
//! most rounds was taken most often.
//!
//! The model is `Clock::instruction`. Each instruction goes through five stations:
//!
//!     fetched     a few in a cycle
//!     let in      6 in a cycle, if there is room among the 512 that aren't finished
//!     started     when what it needs is there, and a unit that can do it is free
//!     done        so many cycles later
//!     finished    in the order of the program, 8 in a cycle
//!
//! After a wrong guess nothing is fetched until the jump is done, and some cycles more.
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, VecDeque};
use std::io::{BufRead, Write};

type Costs = HashMap<String, u64>;

/// One piece of an instruction, which one unit does.
struct Piece {
    kind: Kind,
    /// A bit for each unit that can do it. Without one, it needs none.
    units: u32,
    takes: u64,
    /// So long the unit does nothing else.
    busy: u64,
    needs: Vec<usize>,
    gives: Vec<usize>,
}

impl Piece {
    /// Where it waits, and how many can wait there.
    fn queue(&self, c: &Costs) -> (usize, u64) { if self.kind == Kind::Load { (0, c["loads_waiting"]) } else { (1, c["waiting"]) } }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind { Plain, Load, Address, Store }

#[derive(Clone, Copy)]
struct Place { base: usize, index: usize, scale: u64, far: u64, size: u64 }

/// What an instruction does.
struct Step {
    at: u64,
    after: u64,
    slots: u64,
    pieces: Vec<Piece>,
    place: Option<Place>,
    /// Goes elsewhere, maybe.
    jumps: bool,
    /// Its direction has to be guessed.
    asks: bool,
    /// Loads what the next instruction changes at once. The two go together, and then a value isn't taken from a store for nothing.
    joined: bool,
    /// `rep movsb`, which is one instruction for a whole copy.
    copies: bool,
    /// Register `.0` is register `.1` and a constant. So two addresses can be seen to be the same.
    moved: Option<(usize, usize, i64)>,
}

/// The number of a register that isn't there. The numbers below are the 16 of the processor.
const NOTHING: usize = 16;
const REGISTERS: usize = 64;

/// A cache that forgets the line of a set that wasn't used for the longest time.
struct Cache { sets: Vec<Vec<u64>>, ways: usize }
impl Cache {
    fn new(bytes: u64, ways: u64) -> Cache { Cache { sets: vec![Vec::new(); (bytes / 64 / ways) as usize], ways: ways as usize } }
    /// Was it there? Now it is.
    fn use_line(&mut self, line: u64) -> bool {
        let n = self.sets.len() as u64;
        let set = &mut self.sets[(line % n) as usize];
        let found = set.iter().position(|&l| l == line);
        if let Some(i) = found { set.remove(i); }
        set.insert(0, line);
        set.truncate(self.ways);
        found.is_some()
    }
}

/// Guesses whether a jump is taken. It remembers what happened the last times at this place after
/// the same 34, 66 or 194 taken jumps, and the longest past that it knows decides. If it knows
/// none, it goes by the place alone.
const PASTS: [usize; 3] = [34, 66, 194];
const SPREAD: u64 = 0x9e3779b97f4a7c15;
#[derive(Clone, Copy, Default)]
struct Memory { tag: u16, count: i8, useful: u8 }
struct Guesser { past: VecDeque<u64>, sums: [u64; 3], powers: [u64; 3], plain: Vec<i8>, tables: Vec<Vec<[Memory; 4]>>, turn: u64, doubt: i8, fast: VecDeque<u64>, fast_size: usize, fast_past: usize }
impl Guesser {
    fn new(sets: usize, fast_size: usize, fast_past: usize) -> Guesser {
        let power = |n: usize| (0..n).fold(1u64, |p, _| p.wrapping_mul(SPREAD));
        Guesser { past: vec![0; 200].into(), sums: [0; 3], powers: PASTS.map(power), plain: vec![0; 1 << 13], tables: vec![vec![Default::default(); sets]; 3], turn: 0, doubt: 0, fast: VecDeque::new(), fast_size, fast_past }
    }
    /// The jump at `from` is taken. Does the fast table know it?
    fn went(&mut self, from: u64, to: u64) -> bool {
        let key = self.past.iter().take(self.fast_past).fold(0u64, |sum, p| sum.wrapping_mul(SPREAD).wrapping_add(*p)) ^ from.wrapping_mul(SPREAD);
        let found = self.fast.iter().position(|&k| k == key);
        if let Some(i) = found { self.fast.remove(i); }
        self.fast.push_front(key);
        self.fast.truncate(self.fast_size);
        let new = (from.wrapping_mul(0xff51afd7ed558ccd) ^ to.wrapping_mul(0xc4ceb9fe1a85ec53)) >> 7;
        for t in 0..3 { self.sums[t] = self.sums[t].wrapping_mul(SPREAD).wrapping_add(new).wrapping_sub(self.past[PASTS[t] - 1].wrapping_mul(self.powers[t])); }
        self.past.push_front(new);
        self.past.pop_back();
        found.is_some()
    }
    /// Whether the guess is right.
    fn right(&mut self, at: u64, taken: bool) -> bool {
        let spots: Vec<(usize, u16)> = (0..3).map(|t| {
            let h = (self.sums[t] ^ at.wrapping_mul(0xc4ceb9fe1a85ec53)).wrapping_mul(0xff51afd7ed558ccd);
            let h = (h ^ h >> 31).wrapping_mul(SPREAD);
            ((h >> 40) as usize % self.tables[t].len(), (h >> 20) as u16 | 1)
        }).collect();
        let plain = at as usize & 8191;
        let known: Vec<(usize, usize)> = (0..3).rev().filter_map(|t| self.tables[t][spots[t].0].iter().position(|m| m.tag == spots[t].1).map(|w| (t, w))).collect();
        let guess_of = |s: &Guesser, k: Option<&(usize, usize)>| k.map_or(s.plain[plain] >= 0, |&(t, w)| s.tables[t][spots[t].0][w].count >= 0);
        let (long, other) = (guess_of(self, known.first()), guess_of(self, known.get(1)));
        // What was seen only once may have been chance. Whether that is so is learned too.
        let new = known.first().is_some_and(|&(t, w)| { let m = self.tables[t][spots[t].0][w]; m.useful == 0 && (m.count == 0 || m.count == -1) });
        let guess = if new && self.doubt >= 0 { other } else { long };
        if new && long != other { self.doubt = if other == taken { (self.doubt + 1).min(7) } else { (self.doubt - 1).max(-8) }; }
        let step = |c: i8, most: i8| if taken { (c + 1).min(most) } else { (c - 1).max(-most - 1) };
        match known.first() {
            Some(&(t, w)) => {
                let m = &mut self.tables[t][spots[t].0][w];
                if long != other { m.useful = if long == taken { (m.useful + 1).min(3) } else { m.useful.saturating_sub(1) }; }
                m.count = step(m.count, 3);
            }
            None => self.plain[plain] = step(self.plain[plain], 1),
        }
        if guess != taken {
            // Remember it with a longer past.
            for t in known.first().map_or(0, |k| k.0 + 1)..3 {
                self.turn = self.turn.wrapping_mul(SPREAD).wrapping_add(1);
                let set = &mut self.tables[t][spots[t].0];
                let first = (self.turn >> 60) as usize;
                let way = (0..4).find(|&w| set[w].tag == 0).or_else(|| (0..4).map(|w| (first + w) % 4).find(|&w| set[w].useful == 0));
                if let Some(w) = way { set[w] = Memory { tag: spots[t].1, count: if taken { 0 } else { -1 }, useful: 0 }; break; }
                set[first % 4].useful -= 1;
            }
        }
        guess == taken
    }
}

/// What each unit does in each cycle.
struct Units { first: u64, busy: VecDeque<u32>, used: [u64; 32] }
impl Units {
    /// The first cycle from `from` on in which one of `units` is free, for `long` cycles.
    fn take(&mut self, from: u64, units: u32, long: u64) -> u64 {
        if units == 0 { return from; }
        let mut c = from.max(self.first);
        loop {
            let i = (c - self.first) as usize;
            if self.busy.len() <= i + long as usize { self.busy.resize(i + long as usize + 64, 0); }
            let free = units & !self.busy[i];
            // The one that had the least to do lately.
            if let Some(u) = (0..32).filter(|u| free >> u & 1 == 1 && (1..long as usize).all(|k| self.busy[i + k] >> u & 1 == 0)).min_by_key(|&u| self.used[u]) {
                for k in 0..long as usize { self.busy[i + k] |= 1 << u; }
                self.used[u] += long;
                return c;
            }
            c += 1;
        }
    }
    fn forget_before(&mut self, c: u64) {
        while self.first < c {
            self.busy.pop_front();
            self.first += 1;
            if self.first % 32 == 0 { self.used.iter_mut().for_each(|u| *u /= 2); }
        }
    }
}

/// So many of something in each cycle.
#[derive(Clone, Copy, Default)]
struct Row { now: u64, had: u64 }
impl Row {
    /// Not before `from`. `n` of them count as one thing.
    fn next(&mut self, from: u64, n: u64, most: u64) -> u64 {
        if from > self.now { *self = Row { now: from, had: 0 }; }
        if self.had + n > most { *self = Row { now: self.now + 1, had: 0 }; }
        self.had += n;
        self.now
    }
}

/// A store that is on its way to the cache.
#[derive(Clone, Copy)]
struct Stored { from: u64, to: u64, ready: u64, kept: u64, name: Option<(u64, i64)> }

#[derive(Clone, Copy, Default)]
struct Seen { times: u64, waited: u64, wrong: u64 }

struct Clock<'a> {
    costs: &'a Costs,
    /// When the value of each register is there.
    ready: [u64; REGISTERS],
    /// Each register is a value that has a number, and a constant.
    names: [(u64, i64); 17],
    names_given: u64,
    units: Units,
    fetched: Row,
    entered: Row,
    finished: Row,
    inside: VecDeque<u64>,
    /// When each piece that hasn't started yet starts: in the queue for loads, and in that for the rest.
    waiting: [BinaryHeap<Reverse<u64>>; 2],
    kept: Row,
    kept_line: u64,
    stores: VecDeque<Stored>,
    levels: [Cache; 3],
    coming: HashMap<u64, u64>,
    streams: VecDeque<(u64, u64, i64)>,
    guesser: Guesser,
    seen: Vec<Seen>,
}

impl<'a> Clock<'a> {
    fn new(costs: &'a Costs, steps: usize) -> Clock<'a> {
        Clock {
            costs, ready: [0; REGISTERS], names: std::array::from_fn(|i| (i as u64, 0)), names_given: 17, units: Units { first: 0, busy: VecDeque::new(), used: [0; 32] },
            fetched: Row::default(), entered: Row::default(), finished: Row::default(), inside: VecDeque::new(), waiting: Default::default(), kept: Row::default(), kept_line: 0, stores: VecDeque::new(),
            levels: [Cache::new(costs["l1"], costs["l1_ways"]), Cache::new(costs["l2"], costs["l2_ways"]), Cache::new(costs["l3"], costs["l3_ways"])],
            coming: HashMap::new(), streams: VecDeque::new(), guesser: Guesser::new(costs["guess_sets"] as usize, costs["fast_jumps"] as usize, costs["fast_past"] as usize), seen: vec![Seen::default(); steps],
        }
    }

    /// How much longer than usual a line takes that is asked for in cycle `now`.
    fn later(&mut self, line: u64, now: u64) -> u64 {
        let c = self.costs;
        let took = |s: &mut Self, line: u64| if s.levels[0].use_line(line) { 0 } else if s.levels[1].use_line(line) { c["l2_takes"] - c["l1_takes"] } else if s.levels[2].use_line(line) { c["l3_takes"] - c["l1_takes"] } else { c["memory_takes"] - c["l1_takes"] };
        let late = match took(self, line) {
            0 => self.coming.get(&line).map_or(0, |t| t.saturating_sub(now)),
            n => { self.coming.insert(line, now + n); n }
        };
        // The processor sees that lines are read one after the other, and asks for the next ones early.
        if let Some(i) = self.streams.iter().position(|s| s.0.abs_diff(line) <= 2) {
            let (last, ahead, step) = self.streams[i];
            if last != line {
                let way = if line > last { 1 } else { -1 };
                let ahead = if way == step { ahead.max(1) } else { 1 };
                let more = if way == step { (ahead + 2).min(c["streams_ahead"]) } else { 1 };
                for k in 1..=more {
                    let next = line.wrapping_add_signed(way * k as i64);
                    if next / 64 != line / 64 { break; }
                    let n = took(self, next);
                    if n > 0 { self.coming.insert(next, now + n); }
                }
                self.streams.remove(i);
                self.streams.push_front((line, more, way));
            }
        } else { self.streams.push_front((line, 0, 0)); self.streams.truncate(32); }
        if self.coming.len() > 4096 { self.coming.retain(|_, t| *t > now); }
        late
    }

    fn instruction(&mut self, id: usize, s: &Step, registers: &[u64; 17], next: Option<u64>, copied: u64) {
        let c = self.costs;
        self.fetched.next(0, s.slots, c["fetch"]);
        let mut from = self.fetched.now;
        while self.inside.len() as u64 + s.slots > c["window"] { from = from.max(self.inside.pop_front().unwrap()); }
        if s.pieces.iter().any(|p| p.kind == Kind::Store) && self.stores.len() as u64 >= c["stores"] { from = from.max(self.stores.pop_front().unwrap().kept); }
        for p in s.pieces.iter().filter(|p| p.units != 0) {
            let (queue, most) = p.queue(c);
            while self.waiting[queue].len() as u64 >= most { from = from.max(self.waiting[queue].pop().unwrap().0); }
        }
        let entered = self.entered.next(from, s.slots, c["width"]);
        for queue in &mut self.waiting { while queue.peek().is_some_and(|t| t.0 <= entered) { queue.pop(); } }

        let mut done = entered;
        let mut address = 0;
        let place = s.place.map(|p| {
            let at = registers[p.base].wrapping_add(registers[p.index].wrapping_mul(p.scale)).wrapping_add(p.far);
            // Without an index the processor sees that two addresses are the same before it knows them.
            (at, at.wrapping_add(p.size), (p.index == NOTHING).then(|| (self.names[p.base].0, self.names[p.base].1.wrapping_add(p.far as i64))))
        });
        for piece in &s.pieces {
            let ready = piece.needs.iter().map(|&r| self.ready[r]).max().unwrap_or(0).max(entered + 1);
            let started = self.units.take(ready, piece.units, piece.busy);
            if piece.units != 0 { self.waiting[piece.queue(c).0].push(Reverse(started)); }
            let mut end = started + piece.takes;
            match piece.kind {
                Kind::Plain => {}
                Kind::Address => address = end,
                Kind::Load => {
                    let (from, to, name) = place.unwrap();
                    let stored = self.stores.iter().rev().find(|w| w.from < to && from < w.to && w.kept > started).copied();
                    end = match stored {
                        // It is taken from the store that is still on its way.
                        Some(w) if w.from <= from && to <= w.to => if !s.joined && w.name.is_some() && name.is_some() { w.ready.max(entered + 1) + c["handed_over_same"] } else { w.ready.max(started) + c["handed_over"] },
                        // Only a part of it is there.
                        Some(w) => w.kept.max(started) + c["handed_over_parts"],
                        None => end + (from / 64..=(to - 1) / 64).map(|l| self.later(l, started)).max().unwrap_or(0),
                    };
                }
                Kind::Store => {
                    let (from, to, name) = place.unwrap();
                    let line = from / 64;
                    let late = self.later(line, started);
                    let after = (self.finished.now + 1).max(end).max(address).max(started + late);
                    let kept = self.kept.next(after, if line == self.kept_line { 1 } else { c["stores_kept"] }, c["stores_kept"]);
                    self.kept_line = line;
                    self.stores.push_back(Stored { from, to, ready: started.max(address.saturating_sub(1)), kept, name });
                }
            }
            for &r in &piece.gives {
                self.ready[r] = end;
                if r < NOTHING && s.moved.is_none() { self.names_given += 1; self.names[r] = (self.names_given, 0); }
            }
            done = done.max(end);
        }
        if let Some((to, from, far)) = s.moved { self.names[to] = (self.names[from].0, self.names[from].1.wrapping_add(far)); }
        if s.copies {
            done += c["copy_start"] + copied / c["copy_bytes"];
            self.entered = Row { now: done, had: 0 };
            for r in [1, 6, 7] { self.ready[r] = done; }
        }
        let finished = self.finished.next(done, s.slots, c["leave"]);
        for _ in 0..s.slots { self.inside.push_back(finished); }

        let right = !s.asks || self.guesser.right(s.at, next.is_some());
        let seen = &mut self.seen[id];
        seen.times += 1;
        seen.waited += done - entered;
        if let Some(to) = next && !self.guesser.went(s.at, to) && right { self.fetched = Row { now: self.fetched.now + c["slow_guess"], had: 0 }; }
        if !right {
            seen.wrong += 1;
            self.fetched = Row { now: self.fetched.now.max(done + c["wrong_guess"]), had: 0 };
        }
        self.units.forget_before(entered);
    }
}

fn read_steps(text: &str) -> Vec<Step> {
    let mut steps: Vec<Step> = Vec::new();
    for line in text.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        let list = |t: &str| t.split(',').filter(|r| *r != "-").map(|r| r.parse().unwrap()).collect();
        let number = |i: usize| w[i].parse::<usize>().unwrap();
        match w[0] {
            // step AT SLOTS FLAGS AFTER
            "step" => steps.push(Step { at: u64::from_str_radix(w[1], 16).unwrap(), slots: w[2].parse().unwrap(), pieces: Vec::new(), place: None, jumps: w[3].contains('j'), asks: w[3].contains('a'), copies: w[3].contains('c'), joined: w[3].contains('o'), moved: None, after: u64::from_str_radix(w[4], 16).unwrap() }),
            // place BASE INDEX SCALE FAR SIZE
            "place" => steps.last_mut().unwrap().place = Some(Place { base: number(1), index: number(2), scale: w[3].parse().unwrap(), far: w[4].parse().unwrap(), size: w[5].parse().unwrap() }),
            // moved TO FROM FAR
            "moved" => steps.last_mut().unwrap().moved = Some((number(1), number(2), w[3].parse().unwrap())),
            // piece KIND UNITS TAKES BUSY NEEDS GIVES
            "piece" => steps.last_mut().unwrap().pieces.push(Piece {
                kind: match w[1] { "load" => Kind::Load, "address" => Kind::Address, "store" => Kind::Store, _ => Kind::Plain },
                units: w[2].parse().unwrap(), takes: w[3].parse().unwrap(), busy: w[4].parse().unwrap(), needs: list(w[5]), gives: list(w[6]),
            }),
            _ => panic!("{line}"),
        }
    }
    steps
}

/// The instructions that ran, one after the other: where it is, and the registers before it.
/// `None` stands before a run.
struct Trace<R> { from: R, registers: [u64; 17] }
impl<R: BufRead> Iterator for Trace<R> {
    type Item = Option<(u64, [u64; 17])>;
    fn next(&mut self) -> Option<Self::Item> {
        let mut word = [0; 8];
        self.from.read_exact(&mut word).ok()?;
        let first = u64::from_le_bytes(word);
        if first == 0 { return Some(None); }
        for i in (0..16).filter(|i| first >> (48 + i) & 1 == 1) { self.from.read_exact(&mut word).unwrap(); self.registers[i] = u64::from_le_bytes(word); }
        Some(Some((first & 0xffff_ffff_ffff, self.registers)))
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut trace = Trace { from: std::io::BufReader::with_capacity(1 << 20, std::io::stdin().lock()), registers: [0; 17] }.peekable();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    if args[1] == "places" {
        let places: std::collections::BTreeSet<u64> = trace.flatten().map(|r| r.0).collect();
        for p in places { writeln!(out, "{p:x}").unwrap(); }
        return;
    }
    if args[1] == "rounds" {
        let ran: Vec<u64> = trace.map(|r| r.map_or(0, |r| r.0)).collect();
        // Where a loop begins, a jump back goes to it.
        let mut heads: HashMap<u64, usize> = HashMap::new();
        for w in ran.windows(2).filter(|w| w[1] != 0 && w[1] <= w[0]) { *heads.entry(w[1]).or_default() += 1; }
        let Some((&head, _)) = heads.iter().max_by_key(|(at, n)| (**n, **at)) else { return };
        let mut ways: HashMap<&[u64], usize> = HashMap::new();
        for round in ran.chunk_by(|_, b| *b != head).filter(|r| r[0] == head && !r.contains(&0)) { *ways.entry(round).or_default() += 1; }
        let (way, times) = ways.iter().max_by_key(|(way, n)| (**n, way.len())).unwrap();
        writeln!(out, "{} {} {}", times, ways.values().sum::<usize>(), way.iter().map(|p| format!("{p:x}")).collect::<Vec<_>>().join(" ")).unwrap();
        return;
    }
    let costs: Costs = std::fs::read_to_string(&args[1]).unwrap().lines().map(|l| { let (k, v) = l.split_once(' ').unwrap(); (k.to_string(), v.trim().parse().unwrap()) }).collect();
    let steps = read_steps(&std::fs::read_to_string(&args[2]).unwrap());
    let at: HashMap<u64, usize> = steps.iter().enumerate().map(|(i, s)| (s.at, i)).collect();
    let mut clock = Clock::new(&costs, steps.len());
    let mut runs: Vec<(u64, u64)> = Vec::new();
    let mut started = 0;
    while let Some(now) = trace.next() {
        let Some((place, registers)) = now else {
            // The race measures each run alone, so it begins when the one before is finished.
            started = clock.finished.now;
            clock.fetched = Row { now: started, had: 0 };
            clock.seen.iter_mut().for_each(|s| *s = Seen::default());
            continue;
        };
        let id = at[&place];
        if steps[id].copies { while let Some(Some(Some(_))) = trace.next_if(|n| matches!(n, Some((p, _)) if *p == place)).map(|n| Some(n)) {} }
        let to = match trace.peek() { Some(Some((to, _))) => Some(*to), _ => None };
        let next = to.filter(|&to| steps[id].jumps && steps[id].after != to);
        clock.instruction(id, &steps[id], &registers, next, registers[1]);
        if to.is_none() { runs.push((clock.finished.now - started, clock.seen.iter().map(|s| s.wrong).sum())); }
    }
    // The caches and the guesses need some runs until they are as they stay. So this is about the second half.
    let half = &runs[runs.len() / 2..];
    writeln!(out, "runs {} cycles {} wrong {}", runs.len(), half.iter().map(|r| r.0).sum::<u64>() / half.len() as u64, half.iter().map(|r| r.1).sum::<u64>() / half.len() as u64).unwrap();
    for (s, w) in steps.iter().zip(&clock.seen) { if w.times > 0 { writeln!(out, "{:x} {} {} {}", s.at, w.times, w.waited, w.wrong).unwrap(); } }
}
