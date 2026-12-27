//! Linear inequality search over an ordered carrier using [`OrderLemmas`].
use k1::hash::HashSet;
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rel {
    Eq,
    Le,
    Lt,
}

fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}

/// Operations and proof terms specialized to one ordered carrier in the
/// caller's telescope. Translating an inequality takes x, y, z, then x ≤ y.
/// The left variants translate by z on the left.
pub struct OrderLemmas {
    pub carrier: Expr,
    pub algebra: AlgebraLemmas,
    pub le: Expr,
    pub lt: Expr,
    pub le_refl: Expr,
    pub le_trans: Expr,
    pub le_add: Expr,
    pub le_add_left: Expr,
    pub le_cancel: Expr,
    pub lt_le: Expr,
    pub lt_add: Expr,
    pub lt_add_left: Expr,
    pub lt_cancel: Expr,
    pub lt_of_lt_le: Expr,
    pub lt_of_le_lt: Expr,
    pub le_antisymm: Expr,
}

#[derive(Clone)]
struct Inequality {
    x: Expr,
    y: Expr,
    strict: bool,
    proof: Expr,
}

impl Inequality {
    fn weaken(mut self, o: &OrderLemmas) -> Self {
        if self.strict {
            self.proof = o.lt_le.apps([self.x.clone(), self.y.clone(), self.proof]);
            self.strict = false;
        }
        self
    }

    fn then(self, o: &OrderLemmas, next: Self) -> Self {
        let strict = self.strict || next.strict;
        let law = match (self.strict, next.strict) {
            (true, _) => &o.lt_of_lt_le,
            (false, true) => &o.lt_of_le_lt,
            _ => &o.le_trans,
        };
        let next = if self.strict { next.weaken(o) } else { next };
        let proof = law.apps([self.x.clone(), self.y, next.y.clone(), self.proof, next.proof]);
        Self { x: self.x, y: next.y, strict, proof }
    }

    fn translate(self, o: &OrderLemmas, z: Expr, left: bool) -> Self {
        let law = match (self.strict, left) {
            (false, false) => &o.le_add,
            (false, true) => &o.le_add_left,
            (true, false) => &o.lt_add,
            (true, true) => &o.lt_add_left,
        };
        let add = |x| o.algebra.add.apps(if left { [z.clone(), x] } else { [x, z.clone()] });
        Self {
            x: add(self.x.clone()),
            y: add(self.y.clone()),
            strict: self.strict,
            proof: law.apps([self.x, self.y, z, self.proof]),
        }
    }

    fn plus(self, o: &OrderLemmas, other: Self) -> Self {
        let z = other.x.clone();
        let right = other.translate(o, self.y.clone(), true);
        self.translate(o, z, false).then(o, right)
    }
}

// A certificate is a multiset of local bounds. Search on integer vectors
// only. Keeping the strict bit distinguishes a strict cycle from reflexivity.
fn certificate(target: &[i32], strict: bool, rows: &[(Vec<i32>, bool)]) -> Option<Vec<usize>> {
    use std::collections::VecDeque;
    let mut seen = HashSet::default();
    let mut queue = VecDeque::from([(vec![0i32; target.len()], false, Vec::new())]);
    let mut budget = 16_384;
    while let Some((sum, strong, path)) = queue.pop_front() {
        if sum == target && (!strict || strong) { return Some(path); }
        if path.len() == 32 { continue; }
        for (i, (row, s)) in rows.iter().enumerate() {
            if budget == 0 { break; }
            budget -= 1;
            let next = sum.iter().zip(row).map(|(x, y)| x.checked_add(*y))
                .collect::<Option<Vec<_>>>()?;
            let next_strict = strong || *s;
            if seen.insert((next.clone(), next_strict)) {
                let mut steps = path.clone();
                steps.push(i);
                queue.push_back((next, next_strict, steps));
            }
        }
    }
    None
}


// For setoid carriers, changing the right endpoint of an inequality
// requires explicit congruence for that relation instead of J.
struct OrderCongruence {
    eq: abel::RelationLemmas,
    le: Expr,
    lt: Expr,
}

impl Simp<'_> {
    /// Rational addition respects Rat::Same, not identity of unreduced fractions.
    pub fn rat_linarith(&self, goal: &Expr, lookup: impl Fn(&str) -> Option<u32>) -> Result<Expr> {
        let (algebra, eq) = Self::rat_laws(&lookup)?;
        let law = |name| lookup(name).map(c).ok_or(Error::Expected("rational order law"));
        let o = OrderLemmas {
            carrier: eq.ty.clone(),
            algebra,
            le: law("Rat::Le")?,
            lt: law("Rat::Lt")?,
            le_refl: law("rle_refl")?,
            le_trans: law("rle_trans")?,
            le_add: law("radd_le_mono_r")?,
            le_add_left: law("radd_le_mono_l")?,
            le_cancel: law("add_le_cancel_r")?,
            lt_le: law("rle_of_lt")?,
            lt_add: law("add_lt_mono_r")?,
            lt_add_left: law("add_lt_mono_l")?,
            lt_cancel: law("lt_of_add_lt_add_r")?,
            lt_of_lt_le: law("rlt_of_lt_of_le")?,
            lt_of_le_lt: law("rlt_of_le_of_lt")?,
            le_antisymm: law("le_antisymm")?,
        };
        let respects = OrderCongruence { eq, le: law("rle_respects")?, lt: law("rlt_respects")? };
        self.linear(goal, &o, Some(&respects))
    }

    fn ordered_relation(&self, t: &Expr, o: &OrderLemmas) -> Result<Option<(Rel, Expr, Expr)>> {
        if let Id(a, x, y) = &**t {
            return Ok(self.convertible(a, &o.carrier)?
                .then(|| (Rel::Eq, x.clone(), y.clone())));
        }
        let App(f, y) = &**t else { return Ok(None) };
        let App(op, x) = &**f else { return Ok(None) };
        let rel = if op == &o.le { Rel::Le }
            else if op == &o.lt { Rel::Lt }
            else if self.convertible(op, &o.le)? { Rel::Le }
            else if self.convertible(op, &o.lt)? { Rel::Lt }
            else { return Ok(None) };
        Ok(Some((rel, x.clone(), y.clone())))
    }

    /// Search for an additive combination of local bounds proving the goal.
    /// Recheck the entire proof against the original goal after cancellation.
    pub fn linarith(&self, goal: &Expr, o: &OrderLemmas) -> Result<Expr> {
        self.linear(goal, o, None)
    }

    fn linear(&self, goal: &Expr, o: &OrderLemmas, setoid: Option<&OrderCongruence>) -> Result<Expr> {
        let (rel, x, y) = self.ordered_relation(goal, o)?.ok_or(Error::Expected("order"))?;
        let mut bounds = vec![];
        for (i, dom) in self.ctx.iter().rev().enumerate() {
            let ty = lift(dom, i + 1)?;
            let Some((r, a, b)) = self.ordered_relation(&ty, o)? else { continue };
            let p = v(i as u32);
            if r == Rel::Eq {
                for (lhs, rhs, eq) in [
                    (a.clone(), b.clone(), p.clone()),
                    (b.clone(), a.clone(), sym(o.carrier.clone(), a, b, p)?),
                ] {
                    let proof = eliminate(o.carrier.clone(), lhs.clone(),
                        lift(&o.le, 1)?.apps([lift(&lhs, 1)?, v(0)]),
                        o.le_refl.app(lhs.clone()), eq)?;
                    bounds.push(Inequality { x: lhs, y: rhs, strict: false, proof });
                }
            } else {
                bounds.push(Inequality { x: a, y: b, strict: r == Rel::Lt, proof: p });
            }
        }
        // Search in declaration order for stable certificates and sums.
        bounds.reverse();
        let solve = |a: &Expr, b: &Expr| self.linear_bound(o, setoid, &bounds, a, b, rel == Rel::Lt);
        let p = solve(&x, &y)?;
        let proof = if rel == Rel::Eq {
            let q = solve(&y, &x)?;
            o.le_antisymm.apps([x, y, p, q])
        } else { p };
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    fn linear_bound(&self, o: &OrderLemmas, setoid: Option<&OrderCongruence>, bounds: &[Inequality],
        x: &Expr, y: &Expr, strict: bool) -> Result<Expr> {
        if !strict && x == y { return Ok(o.le_refl.app(x.clone())); }
        let mut atoms = HashMap::default();
        let mut row = |a: &Expr, b: &Expr| -> Result<Vec<i32>> {
            let mut coeff = vec![];
            for (t, sign) in [(a, 1), (b, -1)] {
                let terms = self.additive_terms(t, &o.algebra)?;
                for (atom, n) in terms {
                    let index = atoms.len();
                    let i = *atoms.entry(atom).or_insert(index);
                    if i >= 256 { return Err(Error::Overflow); }
                    if i >= coeff.len() { coeff.resize(i + 1, 0i32); }
                    coeff[i] = coeff[i].checked_add(n * sign).ok_or(Error::Overflow)?;
                }
            }
            Ok(coeff)
        };
        let mut target = row(x, y)?;
        let mut rows = bounds.iter().map(|b| Ok((row(&b.x, &b.y)?, b.strict)))
            .collect::<Result<Vec<_>>>()?;
        target.resize(atoms.len(), 0);
        for (r, _) in &mut rows { r.resize(atoms.len(), 0); }
        let path = certificate(&target, strict, &rows).ok_or(Error::Mismatch)?;
        let sum = path.into_iter().map(|i| bounds[i].clone()).reduce(|a, b| {
            if a.y == b.x { a.then(o, b) }
            else if a.x == b.y { b.then(o, a) }
            else { a.plus(o, b) }
        });
        let rewrite = |bound: Inequality, rhs: Expr| -> Result<Expr> {
            if let Some(r) = setoid {
                let goal = r.eq.relation.apps([bound.y.clone(), rhs.clone()]);
                let eq = self.algebra_with_relation(&goal, &o.algebra, None, Some(&r.eq))?;
                let respects = if strict { &r.lt } else { &r.le };
                return Ok(respects.apps([bound.x.clone(), bound.x.clone(), bound.y, rhs,
                    r.eq.refl.app(bound.x), eq, bound.proof]));
            }
            let eq = self.abel(&Id(o.carrier.clone(), bound.y.clone(), rhs).expr(), &o.algebra)?;
            let rel = if strict { &o.lt } else { &o.le };
            eliminate(o.carrier.clone(), bound.y,
                lift(rel, 1)?.apps([lift(&bound.x, 1)?, v(0)]), bound.proof, eq)
        };
        let Some(sum) = sum else {
            let refl = Inequality {
                x: x.clone(), y: x.clone(), proof: o.le_refl.app(x.clone()), strict: false,
            };
            return rewrite(refl, y.clone());
        };
        let sum = if strict { sum } else { sum.weaken(o) };
        if &sum.x == x && &sum.y == y { return Ok(sum.proof); }
        // From L ≤ R derive x + L ≤ x + R. Rewrite x + R to y + L,
        // then cancel L. Only the last equality needs normalization.
        let l = sum.x.clone();
        let translated = sum.translate(o, x.clone(), true);
        let new_y = o.algebra.add.apps([y.clone(), l.clone()]);
        let step = rewrite(translated, new_y)?;
        let cancel = if strict { &o.lt_cancel } else { &o.le_cancel };
        Ok(cancel.apps([x.clone(), y.clone(), l, step]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use k1::LevelExpr;

    fn n() -> Expr {
        Nat.expr()
    }
    fn z() -> Expr {
        Zero.expr()
    }
    fn pi(a: Expr, b: Expr) -> Expr {
        Pi(a, b).expr()
    }
    fn sort() -> Expr {
        Sort(LevelExpr::zero()).expr()
    }

    #[test]
    fn linear_search_tracks_multiplicities_and_strictness() {
        let rows = [(vec![1, -1, 0], false), (vec![0, 1, -1], true)];
        assert_eq!(certificate(&[2, -1, -1], true, &rows), Some(vec![0, 0, 1]));
        assert!(certificate(&[1, -1, 0], true, &rows).is_none());
        assert!(certificate(&[-1, 1, 0], false, &rows).is_none());
    }

    #[test]
    fn linear_replay_rechecks_the_law_in_the_original_telescope() {
        // A, le, lt, mixed transitivity, x, y, z, x ≤ y, y < z
        let rel = pi(v(0), pi(v(1), sort()));
        let trans = bind(
            &[v(2), v(3), v(4), v(4).apps([v(2), v(1)]), v(4).apps([v(2), v(1)])],
            Pi,
            v(5).apps([v(4), v(2)]),
        );
        let ctx = [
            sort(), rel.clone(), lift(&rel, 1).unwrap(), trans, v(3), v(4), v(5),
            v(5).apps([v(2), v(1)]), v(5).apps([v(2), v(1)]),
        ];
        let mut laws = OrderLemmas {
            carrier: v(8), le: v(7), lt: v(6), lt_of_le_lt: v(5),
            algebra: AlgebraLemmas {
                add: n(), zero: z(), add_assoc: n(), add_comm: n(), add_zero: n(),
                group: None, product: None,
            },
            le_refl: n(), le_trans: n(), le_add: n(), le_add_left: n(),
            le_cancel: n(), lt_le: n(), lt_add: n(), lt_add_left: n(), lt_cancel: n(),
            lt_of_lt_le: n(), le_antisymm: n(),
        };
        let env = Draft::default();
        let simp = Simp::in_context(&env, 0, &ctx);
        let target = v(6).apps([v(4), v(2)]);
        simp.linarith(&target, &laws).unwrap();
        laws.lt_of_le_lt = v(0);
        assert!(simp.linarith(&target, &laws).is_err());
    }
}
