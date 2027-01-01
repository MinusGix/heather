//! Circuits a whole word at a time, as `lib/std/tactic/bv/gate.hthr` has
//! them, and the way from there to clauses and back.
//!
//! Bit variables come in families, one for each word or carry chain. A line
//! says that a gate holds at each of the first `count` positions of its four
//! input wires. A refutation names the clauses it uses by the line, position
//! and rule that give them, so the checker never sees a list of clauses.
use crate::{Answer, SatError, solve_within};
use std::collections::BTreeMap;

mod share;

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

impl Refutation {
    fn hints(&self) -> usize {
        self.learned.iter().map(|s| s.hints.len()).sum()
    }

    // Rough certificate size in propagations. An instance needs the
    // gate, position, rule and inputs. Learning a clause also needs its
    // literals, the initial assumption and the final conflict.
    fn cost(&self) -> usize {
        4 * self.given.len() + 3 * self.learned.len() + self.hints()
    }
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
    fn clauses(&self) -> Result<Vec<(Vec<Literal>, Given)>, SatError> {
        let mut seen = BTreeMap::new();
        let mut out = vec![];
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
                        out.push((clause.clone(), g.clone()));
                    }
                }
            }
        }
        Ok(out)
    }

    /// Find values for the variables that make every line true, or show that
    /// there are none. Gives up after this many conflicts.
    pub fn decide(&self, mut conflicts: u32) -> Result<Decision, SatError> {
        let mut clauses = self.clauses()?;
        let first = self.search(&clauses, &mut conflicts)?;
        let Decision::Impossible(proof) = &first else { return Ok(first) };
        // Numbering high bits first often gives much shorter proofs of
        // carry chains. Spend a bounded part of the remaining conflicts
        // on this only for long proofs, and keep the first on any failure.
        if conflicts != 0 && proof.hints() >= 8192 && self.lines.iter().any(|l| l.count > 1) {
            high_bits_first(&mut clauses);
            let mut left = conflicts.min(16_384);
            if let Ok(Decision::Impossible(other)) = self.search(&clauses, &mut left)
                && other.cost() < proof.cost() {
                return Ok(Decision::Impossible(other));
            }
        }
        Ok(first)
    }

    fn search(&self, clauses: &[(Vec<Literal>, Given)], conflicts: &mut u32) -> Result<Decision, SatError> {
        // The solver only hears about variables that some clause mentions.
        let mut names = vec![0; self.vars() as usize];
        let mut vars = vec![];
        let numbered: Vec<Vec<i32>> = clauses.iter().map(|(c, _)| c.iter().map(|l| {
            let name = &mut names[l.var as usize];
            if *name == 0 {
                vars.push(l.var);
                *name = vars.len() as i32;
            }
            if l.yes { *name } else { -*name }
        }).collect()).collect();
        let steps = match solve_within(vars.len() as u32, &numbered, conflicts)? {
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
        let mut known: Vec<Vec<Literal>> = used.iter().map(|&i| clauses[i].0.clone()).collect();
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
        let given = used.iter().map(|&i| clauses[i].1.clone()).collect();
        let proof = Refutation { given, learned };
        Ok(Decision::Impossible(share::shorten(&proof, &known[..used.len()]).unwrap_or(proof)))
    }
}

/// Reverse the positions in each line, keeping the rules at a given
/// position in order and every clause together with its justification.
fn high_bits_first(clauses: &mut [(Vec<Literal>, Given)]) {
    for line in clauses.chunk_by_mut(|a, b| a.1.line == b.1.line) {
        line.reverse();
        for bit in line.chunk_by_mut(|a, b| a.1.at == b.1.at) { bit.reverse() }
    }
}

#[cfg(all(test, not(target_family = "wasm")))]
mod tests {
    use super::*;

    /// The sum of families `a` and `b` in `z`, with its carries in `c`.
    fn sum(circuit: &mut Circuit, n: u32, [a, b, c, z]: [WireId; 4]) {
        let parity = Gate::new(|a, b, c, z| a ^ b ^ c == z);
        let carry = Gate::new(|a, b, c, d| (a & b | a & c | b & c) == d);
        let (next, none) = (circuit.wire(Wire::Skip(1, c)), circuit.number(1, 0));
        let start = circuit.wire(Wire::Inverted(c));
        circuit.lines.push(Line { gate: parity, count: n, inputs: [a, b, c, z] });
        circuit.lines.push(Line { gate: carry, count: n, inputs: [a, b, c, next] });
        circuit.lines.push(Line { gate: Gate::new(|a, _, _, _| a), count: 1, inputs: [start, none, none, none] });
    }

    fn two_sums(n: u32, swap: bool) -> Circuit {
        let mut circuit = Circuit { stride: n + 1, ..Default::default() };
        let [a, b, c, z, d, y] = std::array::from_fn(|_| circuit.family());
        sum(&mut circuit, n, [a, b, c, z]);
        sum(&mut circuit, n, if swap { [b, a, d, y] } else { [b, b, d, y] });
        // Some bit differs.
        let e = circuit.family();
        let next = circuit.wire(Wire::Skip(1, e));
        let last = circuit.wire(Wire::Skip(n, e));
        let start = circuit.wire(Wire::Inverted(e));
        circuit.lines.push(Line { gate: Gate::new(|e, y, z, f| (e | (y ^ z)) == f), count: n, inputs: [e, y, z, next] });
        for w in [start, last] { circuit.lines.push(Line { gate: Gate::new(|a, _, _, _| a), count: 1, inputs: [w; 4] }) }
        circuit
    }

    /// Follow a refutation as `run` in `clause.hthr` does.
    fn follows(circuit: &Circuit, r: &Refutation) -> bool {
        let mut known: Vec<Vec<Literal>> = r.given.iter().map(|g| {
            let line = &circuit.lines[g.line];
            assert!(g.at < line.count && line.gate.rules().contains(&g.rule));
            g.rule.iter().enumerate().filter_map(|(k, u)| match circuit.source(line.inputs[k], g.at) {
                Source::Reads(l) => u.map(|b| Literal { var: l.var, yes: l.yes == b }),
                Source::Known(b) => { assert!(*u != Some(b)); None }
                Source::Outside => panic!(),
            }).collect()
        }).collect();
        for step in &r.learned {
            let mut refuted = step.clause.clone();
            for &(c, l) in &step.hints {
                if !known[c].iter().all(|x| *x == l || refuted.contains(x)) { return false }
                refuted.push(Literal { yes: !l.yes, ..l });
            }
            if !known[step.last].iter().all(|x| refuted.contains(x)) { return false }
            known.push(step.clause.clone());
        }
        known.last().is_some_and(|c| c.is_empty())
    }

    #[test]
    fn two_steps_share_the_same_intermediate_clause() {
        // (a ∨ x), (¬x ∨ b) give (a ∨ b). Using it twice with
        // (¬b ∨ ±c) gives (a ∨ ±c), which together contradict ¬a.
        let mut circuit = Circuit { stride: 1, ..Default::default() };
        let [a, x, b, c] = std::array::from_fn(|_| circuit.family());
        let nx = circuit.wire(Wire::Inverted(x));
        let nb = circuit.wire(Wire::Inverted(b));
        let nc = circuit.wire(Wire::Inverted(c));
        for (p, q) in [(a, x), (nx, b), (nb, c), (nb, nc)] {
            circuit.lines.push(Line { gate: Gate::new(|x, y, _, _| x || y), count: 1, inputs: [p, q, p, q] });
        }
        circuit.lines.push(Line { gate: Gate::new(|x, _, _, _| !x), count: 1, inputs: [a; 4] });
        let (clauses, given): (Vec<_>, _) = circuit.clauses().unwrap().into_iter().unzip();
        let lit = |var, yes| Literal { var, yes };
        let (a, b, c) = (lit(0, true), lit(2, true), lit(3, true));
        let use_b = |last, l| Learned {
            clause: vec![a, l], hints: vec![(last, lit(2, false)), (1, lit(1, false))], last: 0,
        };
        let proof = Refutation { given, learned: vec![
            use_b(2, c), use_b(3, lit(3, false)),
            Learned { clause: vec![], hints: vec![(4, lit(0, false)), (5, c)], last: 6 },
        ] };
        assert!(follows(&circuit, &proof));
        let mut short = share::shorten(&proof, &clauses).unwrap();
        assert!(follows(&circuit, &short));
        assert_eq!(short.learned[0].clause, [a, b]);
        assert_eq!(short.learned.iter().map(|s| s.hints.len()).sum::<usize>(), 5);
        short.learned[0].hints.clear();
        assert!(!follows(&circuit, &short));
    }

    #[test]
    fn equal_sums_have_a_refutation_that_can_be_followed() {
        let circuit = two_sums(8, true);
        let Decision::Impossible(r) = circuit.decide(100_000).unwrap() else { panic!("a sum depends on the order") };
        assert!(follows(&circuit, &r));
        assert_eq!(circuit.decide(100_000), Ok(Decision::Impossible(r.clone())), "not the same twice");
        let mut short = r.clone();
        short.learned.last_mut().unwrap().hints.pop();
        assert!(!follows(&circuit, &short));
    }

    #[test]
    fn either_bit_order_uses_the_original_gates_and_positions() {
        let circuit = two_sums(32, true);
        let mut clauses = circuit.clauses().unwrap();
        let original = clauses.clone();
        high_bits_first(&mut clauses);
        assert_ne!(clauses, original);
        assert!(clauses.windows(2).all(|w| {
            let (a, b) = (&w[0].1, &w[1].1);
            a.line < b.line || (a.line == b.line && a.at >= b.at)
        }));
        let Decision::Impossible(mut proof) = circuit.search(&clauses, &mut 100_000).unwrap() else { panic!() };
        assert!(follows(&circuit, &proof));
        proof.learned.last_mut().unwrap().hints.clear();
        assert!(!follows(&circuit, &proof));
        high_bits_first(&mut clauses);
        assert_eq!(clauses, original);
    }

    #[test]
    fn different_sums_have_an_example() {
        let n = 8;
        let circuit = two_sums(n, false);
        let mut clauses = circuit.clauses().unwrap();
        high_bits_first(&mut clauses);
        for result in [circuit.decide(100_000), circuit.search(&clauses, &mut 100_000)] {
            let Decision::Possible(values) = result.unwrap() else { panic!("a + b isn't always b + b") };
            let word = |j: u32| (0..n).map(|i| u32::from(values[(j * circuit.stride + i) as usize]) << i).sum::<u32>();
            assert_eq!((word(0) + word(1)) % 256, word(3));
            assert_eq!((word(1) + word(1)) % 256, word(5));
            assert_ne!(word(3), word(5));
        }
    }

    #[test]
    fn a_search_has_a_limit() {
        assert_eq!(two_sums(24, true).decide(1), Err(SatError::Unknown));
    }

    #[test]
    fn a_line_cannot_read_past_a_family() {
        let mut circuit = Circuit { stride: 4, ..Default::default() };
        let a = circuit.family();
        circuit.lines.push(Line { gate: Gate::new(|a, _, _, _| a), count: 5, inputs: [a; 4] });
        assert_eq!(circuit.decide(10), Err(SatError::Proof("a line reads past the end of a family".into())));
    }
}
