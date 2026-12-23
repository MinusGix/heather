//! Checked Nat definitions and induction lemmas. As in k1-omega, addition
//! and multiplication recurse on the left and x < y means S x <= y.
use k1::hash::HashSet;
use super::*;
use k1::{Draft, Kind, LevelExpr};

fn n() -> Expr {
    Nat.expr()
}
fn z() -> Expr {
    Zero.expr()
}
fn s(x: Expr) -> Expr {
    Succ(x).expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn sort() -> Expr {
    Sort(LevelExpr::zero()).expr()
}
fn triv() -> Expr {
    Triv(LevelExpr::zero()).expr()
}
pub(super) fn empty() -> Expr {
    Empty(LevelExpr::zero()).expr()
}

fn rec(m: Expr, base: Expr, step: Expr, x: Expr) -> Expr {
    ElimNat(lam(n(), m.clone()), base, lam(n(), lam(m, step)), x).expr()
}

// Induct on the last Nat parameter. The step sees the predecessor and IH.
fn induction(params: usize, motive: Expr, base: Expr, step: Expr) -> Result<Decl> {
    let body = ElimNat(
        lift(&lam(n(), motive.clone()), 1)?,
        lift(&base, 1)?,
        lift(&lam(n(), lam(motive.clone(), step)), 1)?,
        v(0),
    )
    .expr();
    Ok(def(&vec![n(); params + 1], motive, body, false))
}

fn def(ctx: &[Expr], ty: Expr, body: Expr, reducible: bool) -> Decl {
    Decl::Def {
        univ_params: 0,
        ty: bind(ctx, Pi, ty),
        body: bind(ctx, Lam, body),
        reducible,
    }
}

/// Absolute references to checked arithmetic in one kernel prefix.
/// Use the same handle to construct hypothesis types and run the tactics.
#[derive(Clone)]
pub struct NatOrder {
    add: u32,
    mul: u32,
    le: u32,
    lt: u32,
    pub(super) refl: Expr,
    pub(super) weaken: Expr,
    pub(super) trans: Expr,
    pub(super) sum: Expr,
    pub(super) scale: Expr,
    pub(super) add_succ: Expr,
    pub(super) absurd: Expr,
    block: Vec<Decl>,
}

impl NatOrder {
    pub fn add(&self, x: Expr, y: Expr) -> Expr {
        c(self.add).apps([x, y])
    }
    pub fn mul(&self, x: Expr, y: Expr) -> Expr {
        c(self.mul).apps([x, y])
    }
    pub fn le(&self, x: Expr, y: Expr) -> Expr {
        c(self.le).apps([x, y])
    }
    pub fn lt(&self, x: Expr, y: Expr) -> Expr {
        c(self.lt).apps([x, y])
    }

    pub(super) fn relation(&self, head: &Expr) -> Option<CalcRel> {
        if head == &c(self.le) {
            Some(CalcRel::Le)
        } else if head == &c(self.lt) {
            Some(CalcRel::Lt)
        } else {
            None
        }
    }

    // Absolute IDs may denote unrelated declarations in another environment.
    pub(super) fn verify(&self, env: &Env) -> Result<()> {
        for (i, d) in self.block.iter().enumerate() {
            let entry = env.decl(self.add + i as u32)?;
            let Decl::Def {
                ty,
                body,
                reducible,
                ..
            } = d
            else {
                return Err(Error::Mismatch);
            };
            let valid = match &entry.kind {
                Kind::Def(b) => *reducible && b == body,
                Kind::Opaque => !*reducible,
                _ => false,
            };
            if !valid || entry.univ_params != 0 || &entry.ty != ty {
                return Err(Error::Mismatch);
            }
        }
        Ok(())
    }

    /// Install as in [Self::install] and return the exact declarations in
    /// insertion order, including proof bodies erased by the kernel. Replay
    /// after the same prefix, since constant references are absolute.
    pub fn install_with_decls(draft: &mut Draft) -> Result<(Self, Vec<Decl>)> {
        let base = draft.len() as u32;
        let order = Self::build(base)?;
        for (id, d) in (base..).zip(&order.block) { draft.assume(id, d.clone())?; }
        let decls = order.block.clone();
        Ok((order, decls))
    }

    /// Append only kernel-checked definitions. Le computes by cancelling
    /// successors, with 0 <= b reducing to Unit and S a <= 0 to Empty.
    pub fn install(env: &mut Env) -> Result<Self> {
        Self::build(0)?.install_into(env)
    }

    // Validate the entire closed block before changing the caller's prefix.
    fn install_into(self, env: &mut Env) -> Result<Self> {
        let mut scratch = Env::default();
        for d in &self.block {
            scratch.add(d, FUEL)?;
        }
        self.verify(&scratch)?;
        if env.is_empty() {
            *env = scratch;
            return Ok(self);
        }

        // Every constant in build refers to an earlier definition in this
        // block. Translating all IDs preserves lookup and checking fuel.
        // Build checks the exclusive end ID before the first append.
        let base = u32::try_from(env.len()).map_err(|_| Error::Overflow)?;
        let order = Self::build(base)?;
        for d in &order.block {
            env.add(d, FUEL).expect("validated NatOrder block with sufficient ID space");
        }
        Ok(order)
    }

    fn build(mut next: u32) -> Result<Self> {
        let mut block = vec![];
        let mut install = |d: Decl| -> Result<u32> {
            let id = next;
            next = next.checked_add(1).ok_or(Error::Overflow)?;
            block.push(d);
            Ok(id)
        };
        let two = [n(), n()];
        let add = install(def(&two, n(), rec(n(), v(0), s(v(0)), v(1)), true))?;
        let a = |x, y| c(add).apps([x, y]);
        let mul = install(def(&two, n(), rec(n(), z(), a(v(2), v(0)), v(1)), true))?;
        let m = |x, y| c(mul).apps([x, y]);
        let le = install(def(
            &two,
            sort(),
            rec(
                pi(n(), sort()),
                lam(n(), Unit(LevelExpr::zero()).expr()),
                lam(n(), rec(sort(), empty(), v(3).app(v(1)), v(0))),
                v(1),
            )
            .app(v(0)),
            true,
        ))?;
        let l = |x, y| c(le).apps([x, y]);
        let lt = install(def(&two, sort(), l(s(v(1)), v(0)), true))?;
        let refl = c(install(induction(0, l(v(0), v(0)), triv(), v(0))?)?);
        let absurd = c(install(induction(
            0,
            pi(l(s(v(0)), v(0)), empty()),
            lam(empty(), v(0)),
            v(0),
        )?)?);

        // Diagonal induction on x,y. Split y only when x is a successor.
        // In the S/S case the outer IH is v(3), the predecessor of y is v(1).
        let diagonal = |property: &dyn Fn(Expr, Expr) -> Result<Expr>, zero, boundary, step| {
            induction(
                0,
                pi(n(), property(v(1), v(0))?),
                zero,
                lam(n(), rec(property(s(v(3)), v(0))?, boundary, step, v(0))),
            )
        };
        let explode = |ty| ElimEmpty(lam(empty(), ty), v(0)).expr();
        let weaken = c(install(diagonal(
            &|x, y| {
                Ok(pi(
                    l(x.clone(), y.clone()),
                    l(lift(&x, 1)?, s(lift(&y, 1)?)),
                ))
            },
            lam(n(), lam(l(z(), v(0)), triv())),
            lam(empty(), explode(l(v(4), z()))),
            v(3).app(v(1)),
        )?)?);

        // x y (x <= y) z (y <= z) -> x <= z. In the S/S case split z,
        // ruling out zero and applying the IH at all three predecessors.
        let tail = |x: Expr, y: Expr| -> Result<Expr> {
            Ok(pi(n(), pi(l(lift(&y, 1)?, v(0)), l(lift(&x, 2)?, v(1)))))
        };
        let trans = c(install(diagonal(
            &|x, y| {
                Ok(pi(
                    l(x.clone(), y.clone()),
                    tail(lift(&x, 1)?, lift(&y, 1)?)?,
                ))
            },
            lam(n(), lam(l(z(), v(0)), lam(n(), lam(l(v(2), v(0)), triv())))),
            lam(empty(), explode(tail(s(v(4)), z())?)),
            lam(
                l(v(4), v(1)),
                lam(
                    n(),
                    rec(
                        pi(l(s(v(4)), v(0)), l(s(v(8)), v(1))),
                        lam(empty(), v(0)),
                        v(7).apps([v(5), v(3), v(1)]),
                        v(0),
                    ),
                ),
            ),
        )?)?);

        // c d b (c <= d) -> c <= b+d, then simultaneous addition
        // c d a b (a <= b) (c <= d) -> a+c <= b+d.
        let pad = c(install(induction(
            2,
            pi(l(v(2), v(1)), l(v(3), a(v(1), v(2)))),
            lam(l(v(1), v(0)), v(0)),
            lam(
                l(v(3), v(2)),
                weaken.apps([v(4), a(v(2), v(3)), v(1).app(v(0))]),
            ),
        )?)?);
        let sum = c(install(induction(
            2,
            pi(
                n(),
                pi(
                    l(v(1), v(0)),
                    pi(l(v(4), v(3)), l(a(v(3), v(5)), a(v(2), v(4)))),
                ),
            ),
            lam(n(), lam(l(z(), v(0)), pad.apps([v(3), v(2), v(1)]))),
            lam(
                n(),
                rec(
                    pi(
                        l(s(v(3)), v(0)),
                        pi(l(v(6), v(5)), l(a(s(v(5)), v(7)), a(v(2), v(6)))),
                    ),
                    lam(
                        empty(),
                        lam(
                            l(v(5), v(4)),
                            ElimEmpty(lam(empty(), l(a(s(v(5)), v(7)), v(6))), v(1)).expr(),
                        ),
                    ),
                    v(3).app(v(1)),
                    v(0),
                ),
            ),
        )?)?);
        // x y k (x <= y) -> k*x <= k*y.
        let scale = c(install(induction(
            2,
            pi(l(v(2), v(1)), l(m(v(1), v(3)), m(v(1), v(2)))),
            lam(l(v(1), v(0)), triv()),
            lam(
                l(v(3), v(2)),
                sum.apps([
                    m(v(2), v(4)),
                    m(v(2), v(3)),
                    v(4),
                    v(3),
                    v(0),
                    v(1).app(v(0)),
                ]),
            ),
        )?)?);
        // y x -> x+S y = S(x+y).
        let add_succ = c(install(induction(
            1,
            Id(n(), a(v(0), s(v(1))), s(a(v(0), v(1)))).expr(),
            super::refl(n(), s(v(0))),
            cong(
                n(),
                n(),
                lam(n(), s(v(0))),
                a(v(1), s(v(2))),
                s(a(v(1), v(2))),
                v(0),
            )?,
        )?)?);
        Ok(Self {
            add,
            mul,
            le,
            lt,
            refl,
            weaken,
            trans,
            sum,
            scale,
            add_succ,
            absurd,
            block,
        })
    }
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
    /// Rational addition respects rSame, not identity of unreduced fractions.
    pub fn rat_linarith(&self, goal: &Expr, lookup: impl Fn(&str) -> Option<u32>) -> Result<Expr> {
        let (algebra, eq) = Self::rat_laws(&lookup)?;
        let law = |name| lookup(name).map(c).ok_or(Error::Expected("rational order law"));
        let o = OrderLemmas {
            carrier: eq.ty.clone(),
            algebra,
            le: law("rLe")?,
            lt: law("rLt")?,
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

    fn ordered_relation(&self, t: &Expr, o: &OrderLemmas) -> Result<Option<(CalcRel, Expr, Expr)>> {
        if let Id(a, x, y) = &**t {
            return Ok(self.convertible(a, &o.carrier)?
                .then(|| (CalcRel::Eq, x.clone(), y.clone())));
        }
        let App(f, y) = &**t else { return Ok(None) };
        let App(op, x) = &**f else { return Ok(None) };
        let rel = if op == &o.le { CalcRel::Le }
            else if op == &o.lt { CalcRel::Lt }
            else if self.convertible(op, &o.le)? { CalcRel::Le }
            else if self.convertible(op, &o.lt)? { CalcRel::Lt }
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
            if r == CalcRel::Eq {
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
                bounds.push(Inequality { x: a, y: b, strict: r == CalcRel::Lt, proof: p });
            }
        }
        // Search in declaration order for stable certificates and sums.
        bounds.reverse();
        let solve = |a: &Expr, b: &Expr| self.linear_bound(o, setoid, &bounds, a, b, rel == CalcRel::Lt);
        let p = solve(&x, &y)?;
        let proof = if rel == CalcRel::Eq {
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

    #[test]
    fn install_checks_the_exclusive_end_id() {
        let count = NatOrder::build(0).unwrap().block.len() as u32;
        assert!(NatOrder::build(u32::MAX - count).is_ok());
        assert!(matches!(NatOrder::build(u32::MAX - count + 1), Err(Error::Overflow)));
    }

    #[test]
    fn invalid_last_definition_leaves_prefix_unchanged() {
        let mut env = Env::default();
        env.add(&def(&[], n(), z(), true), FUEL).unwrap();
        let mut order = NatOrder::build(0).unwrap();
        *order.block.last_mut().unwrap() = def(&[], n(), n(), true);
        assert!(matches!(order.install_into(&mut env), Err(Error::Mismatch)));
        assert_eq!(env.len(), 1);
        assert!(matches!(&env.decl(0).unwrap().kind, Kind::Def(body) if body == &z()));
        let installed = NatOrder::install(&mut env).unwrap();
        assert_eq!(installed.add, 1);
        installed.verify(&env).unwrap();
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
        let env = Env::default();
        let simp = Simp::in_context(&env, 0, &ctx);
        let target = v(6).apps([v(4), v(2)]);
        simp.linarith(&target, &laws).unwrap();
        laws.lt_of_le_lt = v(0);
        assert!(simp.linarith(&target, &laws).is_err());
    }
}
