//! Numbers for which the known claims hold and a wanted one does not.
//!
//! Most of what `ground` asks about numbers can't be proved, and for the same
//! reason in one branch after another. Trying the numbers that were an answer
//! before is much cheaper than a search for a proof.
use super::*;

/// How many answers to keep.
const KEPT: usize = 8;
/// How many claims to evaluate in one search.
const LOOKS: usize = 20_000;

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

impl Claim {
    fn is_met(&self, at: &[u128]) -> bool {
        let (Some(a), Some(b)) = (self.left.value(at), self.right.value(at)) else { return false };
        self.holds == match self.kind { Known::Lt => a < b, Known::Le => a <= b, _ => a == b }
    }
}

impl Problem {
    fn unmet(&self, at: &[u128]) -> usize { self.claims.iter().filter(|c| !c.is_met(at)).count() }

    /// Change one number at a time, to what leaves the fewest claims unmet.
    fn repair(&self, at: &mut [u128], steps: usize) -> bool {
        let mut about = vec![vec![]; at.len()];
        for c in &self.claims {
            let mut own = vec![];
            c.left.atoms(&mut own);
            c.right.atoms(&mut own);
            for i in own { about[i].push(c); }
        }
        let mut tried = HashSet::default();
        let mut looks = LOOKS;
        for _ in 0..steps {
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
                for value in values {
                    if value == old || tried.contains(&(i, value)) { continue }
                    let Some(left) = looks.checked_sub(about[i].len()) else { at[i] = old; return false };
                    looks = left;
                    at[i] = value;
                    let more = about[i].iter().filter(|c| !c.is_met(at)).count() as isize - before;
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
    /// Whether some numbers meet the facts but not the goal. Without `search`,
    /// this only looks at earlier answers.
    pub(super) fn has_model(&mut self, facts: &[Fact], goal: Local, search: bool) -> Result<bool> {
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
            if !(p.unmet(&at) == 0 || k == 0 && p.repair(&mut at, if search { 40 } else { 3 })) { continue }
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
