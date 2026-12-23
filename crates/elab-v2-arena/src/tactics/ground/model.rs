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

enum Term {
    Number(u128),
    Atom(usize),
    Two(Known, Box<Term>, Box<Term>),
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

impl Term {
    fn value(&self, at: &[u128]) -> Option<u128> {
        Some(match self {
            Term::Number(n) => *n,
            Term::Atom(i) => at[*i],
            Term::Two(k, a, b) => {
                let (a, b) = (a.value(at)?, b.value(at)?);
                match k {
                    Known::Plus => a.checked_add(b)?,
                    Known::Times => a.checked_mul(b)?,
                    Known::Over => a.checked_div(b)?,
                    Known::Rest => a.checked_rem(b)?,
                    _ => a.saturating_sub(b),
                }
            }
        })
    }

    fn atoms(&self, out: &mut Vec<usize>) {
        match self {
            Term::Number(_) => {}
            Term::Atom(i) => if !out.contains(i) { out.push(*i) },
            Term::Two(_, a, b) => { a.atoms(out); b.atoms(out) }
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
        let line = match self {
            Term::Atom(j) if *j == i => Line { times: 1, rest: 0 },
            Term::Number(_) | Term::Atom(_) => Line { times: 0, rest: self.value(at)? },
            Term::Two(k, a, b) => match (k, a.line(i, at)?, b.line(i, at)?) {
                (Known::Plus, a, b) => Line { times: a.times + b.times, rest: a.rest + b.rest },
                (Known::Times, Line { times: 0, rest: k }, a) | (Known::Times, a, Line { times: 0, rest: k }) =>
                    Line { times: a.times * k, rest: a.rest * k },
                (_, Line { times: 0, .. }, Line { times: 0, .. }) => Line { times: 0, rest: self.value(at)? },
                _ => return None,
            },
        };
        (line.times < STEEP && line.rest < STEEP).then_some(line)
    }
}

impl Term {
    /// The term with everything worked out but one number. None if that fails.
    fn about(&self, i: usize, at: &[u128]) -> Option<Term> {
        Some(match self {
            Term::Atom(j) if *j == i => Term::Atom(i),
            Term::Two(k, a, b) => {
                let (a, b) = (a.about(i, at)?, b.about(i, at)?);
                let known = matches!((&a, &b), (Term::Number(_), Term::Number(_)));
                let term = Term::Two(*k, Box::new(a), Box::new(b));
                if known { Term::Number(term.value(at)?) } else { term }
            }
            _ => Term::Number(self.value(at)?),
        })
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
                for n in [l, r, (old + r).saturating_sub(l), (old + l).saturating_sub(r)] {
                    values.extend([n, n + 1, n.saturating_sub(1)]);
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
        self.el.a.tick(0)?;
        Ok(Some(match self.el.a.get(x) {
            N::Big(i) => match self.el.a.big_number(i) { &[low, high] if high < 1 << 32 => {
                let n = u128::from(high) << 64 | u128::from(low);
                p.numbers.push(n - 1);
                Term::Number(n)
            }, _ => return Ok(None) },
            N::Zero => Term::Number(0),
            N::Lit(n) => {
                let n: u128 = n.into();
                p.numbers.extend([n, n + 1, n.saturating_sub(1)]);
                Term::Number(n)
            }
            N::Succ(n) => {
                let Some(n) = self.read_term(n, p)? else { return Ok(None) };
                Term::Two(Known::Plus, Box::new(n), Box::new(Term::Number(1)))
            }
            _ => {
                let (h, args) = self.el.a.head_args(x);
                let kind = if let N::Global(id, _) = h { self.known.get(&id).copied() } else { None };
                let kind = match kind {
                    Some(Known::Plus | Known::Add) => Some(Known::Plus),
                    Some(Known::Times | Known::Product) => Some(Known::Times),
                    Some(k @ (Known::Over | Known::Rest | Known::Minus)) => Some(k),
                    _ => None,
                };
                if let (Some(kind), &[a, b]) = (kind, &args[..]) {
                    let (Some(a), Some(b)) = (self.read_term(a, p)?, self.read_term(b, p)?) else { return Ok(None) };
                    return Ok(Some(Term::Two(kind, Box::new(a), Box::new(b))))
                }
                Term::Atom(p.atoms.iter().position(|&y| y == x).unwrap_or_else(|| { p.atoms.push(x); p.atoms.len() - 1 }))
            }
        }))
    }
}
