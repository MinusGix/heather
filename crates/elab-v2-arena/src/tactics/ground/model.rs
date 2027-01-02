//! Numbers for which the known claims hold and a wanted one does not.
//!
//! Most of what `ground` asks about numbers can't be proved, and for the same
//! reason in one branch after another. Trying the numbers that were an answer
//! before is much cheaper than a search for a proof.
use super::*;

/// How many answers to keep.
const KEPT: usize = 8;
/// How often to change a number in one search, and how many claims to evaluate.
#[derive(Clone, Copy)]
pub(super) struct Effort { steps: usize, looks: usize }
/// Before trying to prove the opposite, which often works.
pub(super) const BRIEF: Effort = Effort { steps: 3, looks: 2_000 };
pub(super) const LONG: Effort = Effort { steps: 40, looks: 20_000 };

/// Children come before their parents and the last part is the result.
/// Reading a shared sum once also lets every trial value use the sum once.
struct Term(Vec<Part>);

#[derive(Clone, Copy)]
enum Part {
    Number(u128),
    Atom(usize),
    Two(Known, usize, usize),
}

struct Claim {
    kind: Known,
    left: Term,
    right: Term,
    holds: bool,
}

struct Problem {
    atoms: Vec<Local>,
    claims: Vec<Claim>,
    numbers: Vec<u128>,
}

fn calculate(k: Known, a: u128, b: u128) -> Option<u128> {
    match k {
        Known::Plus => a.checked_add(b),
        Known::Times => a.checked_mul(b),
        Known::Over => a.checked_div(b),
        Known::Rest => a.checked_rem(b),
        _ => Some(a.saturating_sub(b)),
    }
}

impl Term {
    fn fold<T>(&self, f: impl Fn(Part, &[T]) -> Option<T>) -> Option<T> {
        let (&root, rest) = self.0.split_last()?;
        let mut done = Vec::with_capacity(rest.len());
        for &part in rest { done.push(f(part, &done)?) }
        f(root, &done)
    }

    fn value(&self, at: &[u128]) -> Option<u128> {
        self.fold(|part, done| match part {
            Part::Number(n) => Some(n),
            Part::Atom(i) => Some(at[i]),
            Part::Two(k, a, b) => calculate(k, done[a], done[b]),
        })
    }

    fn atoms(&self, out: &mut Vec<usize>) {
        for &part in &self.0 {
            if let Part::Atom(i) = part && !out.contains(&i) { out.push(i) }
        }
    }
}

/// A term as a function of one of its numbers, `times * n + rest`.
#[derive(Clone, Copy)]
struct Line { times: u128, rest: u128 }

/// With these, no value that is tried overflows.
const STEEP: u128 = 1 << 60;

impl Term {
    /// None if it isn't one, or too steep.
    fn line(&self, i: usize, at: &[u128]) -> Option<Line> {
        self.fold(|part, done: &[Line]| {
            let line = match part {
                Part::Atom(j) if j == i => Line { times: 1, rest: 0 },
                Part::Atom(j) => Line { times: 0, rest: at[j] },
                Part::Number(n) => Line { times: 0, rest: n },
                Part::Two(k, a, b) => match (k, done[a], done[b]) {
                    (Known::Plus, a, b) => Line { times: a.times + b.times, rest: a.rest + b.rest },
                    (Known::Times, Line { times: 0, rest: k }, a) | (Known::Times, a, Line { times: 0, rest: k }) =>
                        Line { times: a.times * k, rest: a.rest * k },
                    (_, Line { times: 0, rest: x }, Line { times: 0, rest: y }) =>
                        Line { times: 0, rest: calculate(k, x, y)? },
                    _ => return None,
                },
            };
            (line.times < STEEP && line.rest < STEEP).then_some(line)
        })
    }
}

impl Term {
    /// The term with everything worked out but one number. None if that fails.
    fn about(&self, i: usize, at: &[u128]) -> Option<Term> {
        let mut done = Vec::with_capacity(self.0.len());
        for &part in &self.0 {
            done.push(match part {
                Part::Atom(j) if j != i => Part::Number(at[j]),
                Part::Two(k, a, b) if let (Part::Number(x), Part::Number(y)) = (done[a], done[b]) =>
                    Part::Number(calculate(k, x, y)?),
                _ => part,
            });
        }
        Some(Term(done))
    }
}

/// `at` is where a claim starts or stops to hold among the values, which are
/// in order, and `by` is how many more are met from there on.
struct Turn { at: usize, by: isize }

impl Claim {
    /// How many claims more than none this one adds to those met at each value.
    /// None if its sides aren't lines.
    fn turns(&self, i: usize, at: &[u128], values: &[u128]) -> Option<[Turn; 4]> {
        let (a, b) = (self.left.line(i, at)?, self.right.line(i, at)?);
        // A test that stays the same once it changed.
        let from = |test: &dyn Fn(u128, u128) -> bool| {
            let holds = |v: u128| test(a.times * v + a.rest, b.times * v + b.rest);
            let first = values.first().is_some_and(|&v| holds(v));
            let place = values.partition_point(|&v| holds(v) == first);
            let sign = if first { 1 } else { -1 };
            [Turn { at: 0, by: isize::from(first) }, Turn { at: place, by: -sign }]
        };
        let never = || [Turn { at: 0, by: 0 }, Turn { at: 0, by: 0 }];
        let [mut p, mut q, mut r, mut s] = match self.kind {
            Known::Lt => { let ([p, q], [r, s]) = (from(&|a, b| a < b), never()); [p, q, r, s] }
            Known::Le => { let ([p, q], [r, s]) = (from(&|a, b| a <= b), never()); [p, q, r, s] }
            // Equal is at most, and not below.
            _ => {
                let ([p, q], [r, s]) = (from(&|a, b| a <= b), from(&|a, b| a < b));
                [p, q, Turn { by: -r.by, ..r }, Turn { by: -s.by, ..s }]
            }
        };
        if !self.holds {
            for t in [&mut p, &mut q, &mut r, &mut s] { t.by = -t.by }
            p.by += 1;
        }
        Some([p, q, r, s])
    }

    fn is_met(&self, at: &[u128]) -> bool {
        let (Some(a), Some(b)) = (self.left.value(at), self.right.value(at)) else { return false };
        self.holds == match self.kind { Known::Lt => a < b, Known::Le => a <= b, _ => a == b }
    }
}

impl Problem {
    fn unmet(&self, at: &[u128]) -> usize { self.claims.iter().filter(|c| !c.is_met(at)).count() }

    /// Change one number at a time, to what leaves the fewest claims unmet.
    fn repair(&self, at: &mut [u128], effort: Effort) -> bool {
        let mut about = vec![vec![]; at.len()];
        for c in &self.claims {
            let mut own = vec![];
            c.left.atoms(&mut own);
            c.right.atoms(&mut own);
            for i in own { about[i].push(c); }
        }
        let mut tried = HashSet::default();
        let mut looks = effort.looks;
        for _ in 0..effort.steps {
            let Some(claim) = self.claims.iter().find(|c| !c.is_met(at)) else { return true };
            let mut own = vec![];
            claim.left.atoms(&mut own);
            claim.right.atoms(&mut own);
            let (l, r) = (claim.left.value(at).unwrap_or(0), claim.right.value(at).unwrap_or(0));
            let mut best: Option<(isize, usize, u128)> = None;
            for &i in &own {
                let old = at[i];
                let before = about[i].iter().filter(|c| !c.is_met(at)).count() as isize;
                let mut values = self.numbers.clone();
                for n in [l, r, old.saturating_add(r).saturating_sub(l), old.saturating_add(l).saturating_sub(r)] {
                    values.extend([n, n.saturating_add(1), n.saturating_sub(1)]);
                    values.extend(self.numbers.iter().filter_map(|k| n.checked_mul(*k)).filter(|&n| n < 1 << 64));
                }
                values.sort_unstable();
                values.dedup();
                // How many of the claims are met at each value.
                let mut met = vec![0isize; values.len() + 1];
                let mut others = vec![];
                let small = values.last().is_none_or(|&v| v < 1 << 66);
                for &c in &about[i] {
                    match if small { c.turns(i, at, &values) } else { None } {
                        Some(turns) => for t in turns { met[t.at] += t.by },
                        // One that can't be worked out is never met.
                        None => if let (Some(left), Some(right)) = (c.left.about(i, at), c.right.about(i, at)) {
                            others.push(Claim { left, right, ..*c });
                        },
                    }
                }
                let mut sum = 0;
                for (value, met) in values.into_iter().zip(met) {
                    sum += met;
                    if value == old || tried.contains(&(i, value)) { continue }
                    let Some(left) = looks.checked_sub(about[i].len()) else { at[i] = old; return false };
                    looks = left;
                    at[i] = value;
                    // Stop as soon as this can't be the best.
                    let mut more = about[i].len() as isize - sum - others.len() as isize - before;
                    for c in &others {
                        if best.is_some_and(|(least, ..)| more >= least) { break }
                        more += isize::from(!c.is_met(at));
                    }
                    if best.is_none_or(|(least, ..)| more < least) { best = Some((more, i, value)); }
                }
                at[i] = old;
            }
            let Some((_, i, value)) = best else { return false };
            tried.insert((i, value));
            at[i] = value;
        }
        self.unmet(at) == 0
    }
}

impl Ground<'_, '_, '_> {
    /// Whether some numbers meet the facts but not the goal.
    pub(super) fn has_model(&mut self, facts: &[Fact], goal: Local, effort: Effort) -> Result<bool> {
        let mut p = Problem { atoms: vec![], claims: vec![], numbers: vec![0, 1] };
        for f in facts { if !self.read_claim(f.prop, true, &mut p)? { return Ok(false) } }
        if !matches!(self.el.a.get(goal), N::Empty(_)) && !self.read_claim(goal, false, &mut p)? { return Ok(false) }
        p.numbers.sort_unstable();
        p.numbers.dedup();
        p.numbers.truncate(24);
        self.el.a.levels.charge(p.claims.len())?;
        for k in 0..self.models.len().max(1) {
            let old = self.models.get(k);
            let mut at: Vec<u128> = p.atoms.iter().map(|x| old.and_then(|m| m.get(x)).copied().unwrap_or(0)).collect();
            if !(p.unmet(&at) == 0 || k == 0 && p.repair(&mut at, effort)) { continue }
            let mut model = if k < self.models.len() { self.models.remove(k).unwrap() } else { HashMap::default() };
            model.extend(p.atoms.iter().copied().zip(at));
            self.models.push_front(model);
            self.models.truncate(KEPT);
            return Ok(true)
        }
        Ok(false)
    }

    fn read_claim(&mut self, x: Local, holds: bool, p: &mut Problem) -> Result<bool> {
        let (kind, a, b) = match self.el.a.get(x) {
            N::Pi(claim, no) if matches!(self.el.a.get(no), N::Empty(_)) => return self.read_claim(claim, !holds, p),
            N::Id(ty, a, b) if matches!(self.el.a.get(ty), N::Nat) => (Known::Same, a, b),
            _ => {
                let (N::Global(id, _), args) = self.el.a.head_args(x) else { return Ok(false) };
                let (Some(&k @ (Known::Lt | Known::Le)), &[a, b]) = (self.known.get(&id), &args[..]) else { return Ok(false) };
                (k, a, b)
            }
        };
        let (Some(left), Some(right)) = (self.read_term(a, p)?, self.read_term(b, p)?) else { return Ok(false) };
        p.claims.push(Claim { kind, left, right, holds });
        Ok(true)
    }

    fn read_term(&mut self, x: Local, p: &mut Problem) -> Result<Option<Term>> {
        let mut parts = vec![];
        let root = self.read_part(x, p, &mut parts, &mut HashMap::default())?;
        Ok(root.map(|_| Term(parts)))
    }

    fn read_part(&mut self, x: Local, p: &mut Problem, parts: &mut Vec<Part>, done: &mut HashMap<Local, usize>) -> Result<Option<usize>> {
        if let Some(&i) = done.get(&x) { return Ok(Some(i)) }
        self.el.a.tick(0)?;
        let part = match self.el.a.get(x) {
            N::Big(i) => match self.el.a.big_number(i) { &[low, high] if high < 1 << 32 => {
                let n = u128::from(high) << 64 | u128::from(low);
                p.numbers.push(n.saturating_sub(1));
                Part::Number(n)
            }, _ => return Ok(None) },
            N::Zero => Part::Number(0),
            N::Lit(n) => {
                let n: u128 = n.into();
                p.numbers.extend([n, n + 1, n.saturating_sub(1)]);
                Part::Number(n)
            }
            N::Succ(n) => {
                let Some(n) = self.read_part(n, p, parts, done)? else { return Ok(None) };
                let one = parts.len();
                parts.push(Part::Number(1));
                Part::Two(Known::Plus, n, one)
            }
            _ => {
                if let Some((kind @ (Known::Plus | Known::Times | Known::Over | Known::Rest | Known::Minus), a, b))
                    = self.binary_number_call(x)
                {
                    let Some(a) = self.read_part(a, p, parts, done)? else { return Ok(None) };
                    let Some(b) = self.read_part(b, p, parts, done)? else { return Ok(None) };
                    Part::Two(kind, a, b)
                } else {
                    Part::Atom(p.atoms.iter().position(|&y| y == x).unwrap_or_else(|| { p.atoms.push(x); p.atoms.len() - 1 }))
                }
            }
        };
        let i = parts.len();
        if matches!(part, Part::Two(..)) { done.insert(x, i); }
        parts.push(part);
        Ok(Some(i))
    }
}

#[cfg(test)]
mod tests {
    use super::{Known::{Over, Plus, Times}, Part::{Atom, Two}, Term};

    #[test]
    fn changing_one_number_reuses_the_sum_on_both_sides() {
        // z = x + y. First a line in x, then z * z, which needs trials.
        let mut term = Term(vec![Atom(0), Atom(1), Two(Plus, 0, 1), Two(Plus, 2, 2)]);
        let line = term.line(0, &[2, 3]).unwrap();
        assert_eq!((line.times, line.rest), (2, 6));
        assert_eq!(term.value(&[2, 3]), Some(10));
        term.0[3] = Two(Times, 2, 2);
        assert!(term.line(0, &[2, 3]).is_none());
        let trial = term.about(0, &[2, 3]).unwrap();
        assert_eq!(trial.value(&[4, 8]), Some(49));
        assert_eq!(term.value(&[4, 8]), Some(144));
        assert_eq!(trial.value(&[u128::MAX, 8]), None);
        term.0.push(Two(Over, 3, 1));
        assert_eq!(term.value(&[4, 0]), None);
        assert_eq!(term.about(1, &[u128::MAX, 1]).unwrap().value(&[0, 1]), None);
    }
}
