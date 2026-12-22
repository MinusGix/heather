//! Circuits a whole word at a time, as `lib/std/tactic/bv/gate.hthr` has
//! them, and the way from there to clauses and back.
//!
//! Bit variables come in families, one for each word or carry chain. A line
//! says that a gate holds at each of the first `count` positions of its four
//! input wires. A refutation names the clauses it uses by the line, position
//! and rule that give them, so the checker never sees a list of clauses.
use crate::{Answer, SatError, solve};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WireId(u32);

/// Where the bits of a word come from. See `Wire` in `gate.hthr`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Wire {
    /// The low `width` bits of a number, in words of 64 bits.
    Num(u32, Vec<u64>),
    Family(u32),
    Inverted(WireId),
    /// The first bits from one wire, and the rest from another.
    Join(u32, WireId, WireId),
    Skip(u32, WireId),
    Spread(u32, WireId),
}

/// The truth table of a gate. Bit `a + 2b + 4c + 8d` says whether it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Gate(pub u16);

impl Gate {
    pub fn new(f: impl Fn(bool, bool, bool, bool) -> bool) -> Gate {
        Gate((0..16).filter(|i| f(i & 1 != 0, i & 2 != 0, i & 4 != 0, i & 8 != 0)).fold(0, |t, i| t | 1 << i))
    }

    /// The smallest clauses about the inputs that follow from the gate.
    pub fn rules(self) -> Vec<Rule> {
        let all: Vec<Rule> = (0..81u32).map(|mut n| std::array::from_fn(|_| {
            let use_ = [None, Some(false), Some(true)][(n % 3) as usize];
            n /= 3;
            use_
        })).filter(|r| self.gives(r)).collect();
        let within = |a: &Rule, b: &Rule| a.iter().zip(b).all(|(x, y)| x.is_none() || x == y);
        all.iter().filter(|r| !all.iter().any(|q| q != *r && within(q, r))).copied().collect()
    }

    fn gives(self, rule: &Rule) -> bool {
        (0..16).filter(|i| self.0 >> i & 1 != 0)
            .all(|i| rule.iter().enumerate().any(|(k, u)| *u == Some(i >> k & 1 != 0)))
    }
}

/// What a clause says about each input of a gate, if anything.
pub type Rule = [Option<bool>; 4];

#[derive(Clone, Debug)]
pub struct Line {
    pub gate: Gate,
    pub count: u32,
    pub inputs: [WireId; 4],
}

/// A variable, or its opposite.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Literal {
    pub var: u32,
    pub yes: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Known(bool),
    Reads(Literal),
    /// Past the end of a family.
    Outside,
}

#[derive(Default)]
pub struct Circuit {
    /// How far apart the first variables of two families are.
    pub stride: u32,
    pub families: u32,
    pub lines: Vec<Line>,
    wires: Vec<Wire>,
    ids: BTreeMap<Wire, WireId>,
}

/// One clause of a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    pub line: usize,
    pub at: u32,
    pub rule: Rule,
    /// The variable each used input reads, if it isn't constant.
    pub reads: [Option<u32>; 4],
}

/// A clause that follows from earlier ones. Suppose all its literals are
/// false. Then each hint, a clause with one literal left, makes that literal
/// true, and the last clause has none left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Learned {
    pub clause: Vec<Literal>,
    pub hints: Vec<(usize, Literal)>,
    pub last: usize,
}

/// Clauses count from 0, the given ones first. The last one is empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refutation {
    pub given: Vec<Given>,
    pub learned: Vec<Learned>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decision {
    /// The value of each variable.
    Possible(Vec<bool>),
    Impossible(Refutation),
}

impl Circuit {
    pub fn wire(&mut self, w: Wire) -> WireId {
        if let Some(&id) = self.ids.get(&w) { return id }
        let id = WireId(self.wires.len() as u32);
        self.wires.push(w.clone());
        self.ids.insert(w, id);
        id
    }

    pub fn get(&self, w: WireId) -> &Wire { &self.wires[w.0 as usize] }

    pub fn family(&mut self) -> WireId {
        let j = self.families;
        self.families += 1;
        self.wire(Wire::Family(j))
    }

    pub fn number(&mut self, width: u32, n: u64) -> WireId { self.wire(Wire::Num(width, if n == 0 { vec![] } else { vec![n] })) }

    pub fn vars(&self) -> u32 { self.families * self.stride }

    fn source(&self, mut w: WireId, mut at: u32) -> Source {
        let mut flip = false;
        loop {
            match *self.get(w) {
                Wire::Num(width, ref n) => {
                    let bit = at < width && n.get(at as usize / 64).is_some_and(|x| x >> (at % 64) & 1 != 0);
                    return Source::Known(bit != flip);
                }
                Wire::Family(j) => return if at < self.stride {
                    Source::Reads(Literal { var: j * self.stride + at, yes: !flip })
                } else { Source::Outside },
                Wire::Inverted(x) => { flip = !flip; w = x }
                Wire::Join(n, lo, hi) => if at < n { w = lo } else { w = hi; at -= n },
                Wire::Skip(k, x) => { w = x; at += k }
                Wire::Spread(k, x) => { w = x; at = k }
            }
        }
    }

    /// Every clause of every line, each once, as sorted literals.
    fn clauses(&self) -> Result<(Vec<Vec<Literal>>, Vec<Given>), SatError> {
        let mut seen = BTreeMap::new();
        let mut out = vec![];
        let mut given = vec![];
        let mut rules: BTreeMap<Gate, Vec<Rule>> = BTreeMap::new();
        for (i, line) in self.lines.iter().enumerate() {
            let rules = rules.entry(line.gate).or_insert_with(|| line.gate.rules());
            for at in 0..line.count {
                let sources = line.inputs.map(|w| self.source(w, at));
                let mut here: Vec<(Vec<Literal>, Given)> = vec![];
                'rule: for rule in rules.iter() {
                    let mut clause = vec![];
                    let mut reads = [None; 4];
                    for (k, u) in rule.iter().enumerate() {
                        let Some(b) = *u else { continue };
                        match sources[k] {
                            Source::Known(c) => if c == b { continue 'rule },
                            Source::Reads(l) => {
                                clause.push(Literal { var: l.var, yes: l.yes == b });
                                reads[k] = Some(l.var);
                            }
                            Source::Outside => return Err(SatError::Proof("a line reads past the end of a family".into())),
                        }
                    }
                    clause.sort_unstable();
                    clause.dedup();
                    if clause.windows(2).any(|w| w[0].var == w[1].var) { continue }
                    here.push((clause, Given { line: i, at, rule: *rule, reads }));
                }
                // A constant or repeated input can make one clause cover another.
                let covers = |a: &[Literal], b: &[Literal]| a.iter().all(|l| b.contains(l));
                for (j, (clause, g)) in here.iter().enumerate() {
                    if here.iter().enumerate().any(|(k, (c, _))| k != j && covers(c, clause) && (c.len() < clause.len() || k < j)) {
                        continue;
                    }
                    if seen.insert(clause.clone(), ()).is_none() {
                        out.push(clause.clone());
                        given.push(g.clone());
                    }
                }
            }
        }
        Ok((out, given))
    }

    /// Find values for the variables that make every line true, or show that
    /// there are none. Gives up after this many conflicts.
    pub fn decide(&self, conflicts: u32) -> Result<Decision, SatError> {
        let (clauses, given) = self.clauses()?;
        // The solver only hears about variables that some clause mentions.
        let mut names = vec![0; self.vars() as usize];
        let mut vars = vec![];
        let numbered: Vec<Vec<i32>> = clauses.iter().map(|c| c.iter().map(|l| {
            let name = &mut names[l.var as usize];
            if *name == 0 {
                vars.push(l.var);
                *name = vars.len() as i32;
            }
            if l.yes { *name } else { -*name }
        }).collect()).collect();
        let steps = match solve(vars.len() as u32, &numbered, conflicts)? {
            Answer::Satisfiable(model) => {
                let mut values = vec![false; self.vars() as usize];
                for (v, b) in vars.iter().zip(model) { values[*v as usize] = b }
                return Ok(Decision::Possible(values));
            }
            Answer::Refuted(steps) => steps,
        };
        let literal = |l: i32| Literal { var: vars[l.unsigned_abs() as usize - 1], yes: l > 0 };
        let bad = |id: u64, why: &str| SatError::Proof(format!("step {id}: {why}"));
        // Number the clauses that are used, given ones first.
        let mut place = vec![usize::MAX; clauses.len() + steps.len() + 1];
        let mut used = vec![];
        for h in steps.iter().flat_map(|s| &s.hints) {
            let i = *h as usize;
            if (1..=clauses.len()).contains(&i) && place[i] == usize::MAX {
                place[i] = used.len();
                used.push(i - 1);
            }
        }
        for (k, s) in steps.iter().enumerate() { place[s.id as usize] = used.len() + k }
        let mut known: Vec<Vec<Literal>> = used.iter().map(|&i| clauses[i].clone()).collect();
        let mut learned = vec![];
        for s in &steps {
            let clause: Vec<Literal> = s.clause.iter().map(|&l| literal(l)).collect();
            let mut refuted: Vec<Literal> = clause.clone();
            let mut hints = vec![];
            let mut last = None;
            for &h in &s.hints {
                let c = place[h as usize];
                let mut open = known.get(c).ok_or_else(|| bad(s.id, "hints a later clause"))?.iter()
                    .filter(|l| !refuted.contains(l)).copied();
                match (open.next(), open.next()) {
                    (None, _) => { last = Some(c); break }
                    (Some(l), None) => {
                        let opposite = Literal { yes: !l.yes, ..l };
                        // Already known, so this hint says nothing new.
                        if refuted.contains(&opposite) { continue }
                        refuted.push(opposite);
                        hints.push((c, l));
                    }
                    _ => return Err(bad(s.id, "a hint leaves two literals")),
                }
            }
            let last = last.ok_or_else(|| bad(s.id, "no conflict"))?;
            known.push(clause.clone());
            learned.push(Learned { clause, hints, last });
        }
        let given = used.iter().map(|&i| given[i].clone()).collect();
        Ok(Decision::Impossible(Refutation { given, learned }))
    }
}
