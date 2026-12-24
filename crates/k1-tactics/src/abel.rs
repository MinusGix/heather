//! Normalize signed sums using paths in an open telescope. Operations and
//! proofs may themselves be dictionary projections containing local variables.
use super::*;

/// All operations and laws are specialized at the carrier and instance.
/// Associativity is oriented to the right, and add_zero proves x + 0 = x.
pub struct AlgebraLemmas {
    pub add: Expr,
    pub zero: Expr,
    pub add_assoc: Expr,
    pub add_comm: Expr,
    pub add_zero: Expr,
    pub group: Option<GroupLemmas>,
    pub product: Option<ProductLemmas>,
}

/// add_neg proves x + (-x) = 0, neg_add distributes negation over a sum.
pub struct GroupLemmas {
    pub neg: Expr,
    pub sub: Expr,
    pub add_neg: Expr,
    pub sub_eq_add_neg: Expr,
    pub neg_add: Expr,
    pub neg_neg: Expr,
}

/// left_distrib expands x * (y + z). mul_neg proves x * (-y) = -(x * y).
pub struct ProductLemmas {
    pub mul: Expr,
    pub one: Expr,
    pub mul_assoc: Expr,
    pub mul_comm: Expr,
    pub mul_one: Expr,
    pub mul_zero: Expr,
    pub left_distrib: Expr,
    pub mul_neg: Option<Expr>,
}

pub(super) fn apply(f: &Expr, x: &Expr, y: &Expr) -> Expr {
    f.apps([x.clone(), y.clone()])
}

pub(super) fn parts<'a>(op: &Expr, e: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
    if let App(f, y) = &**e
        && let App(h, x) = &**f
        && h == op
    {
        Some((x, y))
    } else {
        None
    }
}

impl AlgebraLemmas {
    pub(super) fn negative<'a>(&self, e: &'a Expr) -> Option<&'a Expr> {
        if let App(h, x) = &**e
            && h == &self.group.as_ref()?.neg
        {
            Some(x)
        } else {
            None
        }
    }
}

/// Congruence for a user relation, e.g. equality of unreduced fractions.
/// The normalizer never turns evidence of this relation into identity.
pub struct RelationLemmas {
    pub ty: Expr,
    pub relation: Expr,
    pub refl: Expr,
    pub sym: Expr,
    pub trans: Expr,
    pub add: Expr,
    /// Needed where the laws have a negation or a product.
    pub neg: Option<Expr>,
    pub mul: Option<Expr>,
}

impl Simp<'_> {
    /// Recognize concrete operations as well as projections. Failed conversion
    /// (including a type mismatch at a partial application) leaves an atom.
    fn matches_operation(&self, a: &Expr, b: &Expr) -> bool {
        a == b
            || self
                .env
                .def_eq(
                    self.universes,
                    &bind(self.ctx, Lam, a.clone()),
                    &bind(self.ctx, Lam, b.clone()),
                    FUEL,
                )
                .unwrap_or(false)
    }

    // Replace convertible heads by the exact operations used in law applications.
    // As in nat_ring, bound both depth and expanded factors before building paths.
    fn prepare(
        &self,
        e: &Expr,
        l: &AlgebraLemmas,
        p: Option<&ProductLemmas>,
        depth: u32,
    ) -> Result<(Expr, usize, usize)> {
        if depth > 48 {
            return Err(Error::Fuel);
        }
        let sub = |x| self.prepare(x, l, p, depth + 1);
        if let App(f, y) = &**e {
            if let App(h, x) = &**f {
                let ops = [
                    (Some(&l.add), false),
                    (l.group.as_ref().map(|g| &g.sub), false),
                    (p.map(|m| &m.mul), true),
                ];
                // Prefer a syntactic match before attempting conversion, which
                // otherwise rechecks the whole telescope for each operation.
                let exact = ops.iter().any(|(op, _)| *op == Some(h));
                for (op, product) in ops {
                    if let Some(op) = op
                        && (op == h || (!exact && self.matches_operation(h, op)))
                    {
                        let (a, m, i) = sub(x)?;
                        let (b, n, j) = sub(y)?;
                        let (terms, factors) = if product {
                            (m * n, i * n + j * m)
                        } else {
                            (m + n, i + j)
                        };
                        if factors > 48 {
                            return Err(Error::Fuel);
                        }
                        return Ok((apply(op, &a, &b), terms, factors));
                    }
                }
            }
            if let Some(g) = &l.group
                && self.matches_operation(f, &g.neg)
            {
                let (a, m, i) = sub(y)?;
                return Ok((g.neg.app(a), m, i));
            }
        }
        for unit in [Some(&l.zero), p.map(|m| &m.one)].into_iter().flatten() {
            if self.matches_operation(e, unit) {
                return Ok((unit.clone(), 1, 1));
            }
        }
        Ok((e.clone(), 1, 1))
    }

    /// The same sum, where unknowns that compute to each other are written as
    /// the first of them, such as `leaf.merge(k)` and `k`.
    fn joined_unknowns(&self, e: &Expr, l: &AlgebraLemmas, p: Option<&ProductLemmas>, seen: &mut Vec<Expr>) -> Expr {
        for op in [Some(&l.add), l.group.as_ref().map(|g| &g.sub), p.map(|m| &m.mul)].into_iter().flatten() {
            if let Some((x, y)) = parts(op, e) {
                let x = self.joined_unknowns(x, l, p, seen);
                return apply(op, &x, &self.joined_unknowns(y, l, p, seen));
            }
        }
        if let (Some(g), Some(x)) = (&l.group, l.negative(e)) {
            return g.neg.app(self.joined_unknowns(x, l, p, seen));
        }
        if e == &l.zero || p.is_some_and(|m| e == &m.one) {
            return e.clone();
        }
        if let Some(first) = seen.iter().find(|x| *x == e || self.matches_operation(e, x)) {
            return first.clone();
        }
        seen.push(e.clone());
        e.clone()
    }

    pub(crate) fn additive_terms(&self, e: &Expr, l: &AlgebraLemmas) -> Result<Vec<(Expr, i32)>> {
        fn collect(l: &AlgebraLemmas, e: &Expr, sign: i32, out: &mut Vec<(Expr, i32)>) {
            if let Some((x, y)) = parts(&l.add, e) {
                collect(l, x, sign, out);
                collect(l, y, sign, out);
            } else if let Some((x, y)) = l.group.as_ref().and_then(|g| parts(&g.sub, e)) {
                collect(l, x, sign, out);
                collect(l, y, -sign, out);
            } else if let Some(x) = l.negative(e) {
                collect(l, x, -sign, out);
            } else if e != &l.zero {
                out.push((e.clone(), sign));
            }
        }
        let mut out = vec![];
        collect(l, &self.prepare(e, l, None, 0)?.0, 1, &mut out);
        Ok(out)
    }

    /// Decide identities of additive commutative monoids or abelian groups.
    /// Multiplication and all other unrecognized applications remain atoms.
    pub fn abel(&self, goal: &Expr, laws: &AlgebraLemmas) -> Result<Expr> {
        self.algebra(goal, laws, None)
    }

    /// The same for an equation along another relation, such as the `≈` of a class.
    pub fn abel_along(&self, goal: &Expr, laws: &AlgebraLemmas, relation: &RelationLemmas) -> Result<Expr> {
        self.algebra_with_relation(goal, laws, None, Some(relation))
    }

    pub(super) fn algebra(
        &self,
        goal: &Expr,
        laws: &AlgebraLemmas,
        product: Option<&ProductLemmas>,
    ) -> Result<Expr> {
        self.algebra_with_relation(goal, laws, product, None)
    }

    pub(super) fn algebra_with_relation(
        &self,
        goal: &Expr,
        laws: &AlgebraLemmas,
        product: Option<&ProductLemmas>,
        relation: Option<&RelationLemmas>,
    ) -> Result<Expr> {
        let (ty, a, b) = if let Some(r) = relation {
            let (a, b) = parts(&r.relation, goal).ok_or(Error::Mismatch)?;
            (&r.ty, a, b)
        } else {
            let Id(ty, a, b) = &**goal else {
                return Err(Error::Expected("Id"));
            };
            (ty, a, b)
        };
        let x = self.prepare(a, laws, product, 0)?.0;
        let y = self.prepare(b, laws, product, 0)?.0;
        let proof = match self.normal_forms_meet(ty, &x, &y, laws, product, relation) {
            Err(Error::Mismatch) => {
                let mut seen = vec![];
                let [u, v] = [&x, &y].map(|e| self.joined_unknowns(e, laws, product, &mut seen));
                if (&u, &v) == (&x, &y) { return Err(Error::Mismatch) }
                self.normal_forms_meet(ty, &u, &v, laws, product, relation)?
            }
            found => found?,
        };
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    fn normal_forms_meet(
        &self,
        ty: &Expr,
        x: &Expr,
        y: &Expr,
        laws: &AlgebraLemmas,
        product: Option<&ProductLemmas>,
        relation: Option<&RelationLemmas>,
    ) -> Result<Expr> {
        let mut solver = Normalizer {
            ty,
            laws,
            product,
            relation,
            atoms: HashMap::default(),
            fuel: Fuel::new(FUEL),
        };
        let left = solver.normalize(x)?;
        let right = solver.normalize(y)?;
        if left.rhs != right.rhs {
            return Err(Error::Mismatch);
        }
        Ok(solver.chain(left, solver.reverse(right)?)?.proof)
    }
}

pub(super) struct Normalizer<'a> {
    ty: &'a Expr,
    relation: Option<&'a RelationLemmas>,
    pub(super) laws: &'a AlgebraLemmas,
    product: Option<&'a ProductLemmas>,
    atoms: HashMap<Expr, usize>,
    pub(super) fuel: Fuel,
}

impl Normalizer<'_> {
    pub(super) fn same(&self, x: &Expr) -> Exact {
        let proof = match self.relation {
            Some(r) => r.refl.app(x.clone()),
            None => refl(self.ty.clone(), x.clone()),
        };
        Exact {
            lhs: x.clone(),
            rhs: x.clone(),
            proof,
        }
    }

    pub(super) fn chain(&self, a: Exact, b: Exact) -> Result<Exact> {
        if a.rhs != b.lhs {
            return Err(Error::Mismatch);
        }
        if a.lhs == a.rhs {
            return Ok(b);
        }
        if b.lhs == b.rhs {
            return Ok(a);
        }
        let proof = match self.relation {
            Some(r) => r
                .trans
                .apps([a.lhs.clone(), a.rhs, b.rhs.clone(), a.proof, b.proof]),
            None => trans(
                self.ty.clone(),
                a.lhs.clone(),
                a.rhs,
                b.rhs.clone(),
                a.proof,
                b.proof,
            )?,
        };
        Ok(Exact {
            lhs: a.lhs,
            rhs: b.rhs,
            proof,
        })
    }

    fn reverse(&self, a: Exact) -> Result<Exact> {
        let proof = match self.relation {
            Some(r) => r.sym.apps([a.lhs.clone(), a.rhs.clone(), a.proof]),
            None => sym(self.ty.clone(), a.lhs.clone(), a.rhs.clone(), a.proof)?,
        };
        Ok(Exact {
            lhs: a.rhs,
            rhs: a.lhs,
            proof,
        })
    }

    fn map(&self, f: Expr, lhs: Expr, rhs: Expr, path: Exact) -> Result<Exact> {
        if lhs == rhs {
            return Ok(self.same(&lhs));
        }
        let proof = cong(
            self.ty.clone(),
            self.ty.clone(),
            f,
            path.lhs,
            path.rhs,
            path.proof,
        )?;
        Ok(Exact { lhs, rhs, proof })
    }

    pub(super) fn binary(&self, op: &Expr, a: Exact, b: Exact) -> Result<Exact> {
        let start = apply(op, &a.lhs, &b.lhs);
        let end = apply(op, &a.rhs, &b.rhs);
        if let Some(r) = self.relation {
            let respect = if op == &self.laws.add { &r.add } else { r.mul.as_ref().ok_or(Error::Mismatch)? };
            let proof = respect.apps([a.lhs, a.rhs, b.lhs, b.rhs, a.proof, b.proof]);
            return Ok(Exact {
                lhs: start,
                rhs: end,
                proof,
            });
        }
        let mid = apply(op, &a.rhs, &b.lhs);
        let left = Lam(
            self.ty.clone(),
            apply(&lift(op, 1)?, &Var(0).expr(), &lift(&b.lhs, 1)?),
        )
        .expr();
        let right = op.app(a.rhs.clone());
        self.chain(
            self.map(left, start, mid.clone(), a)?,
            self.map(right, mid, end, b)?,
        )
    }

    pub(super) fn swap(&self, op: &Expr, comm: &Expr, x: &Expr, y: &Expr) -> Exact {
        Exact {
            lhs: apply(op, x, y),
            rhs: apply(op, y, x),
            proof: apply(comm, x, y),
        }
    }

    fn key(&self, e: &Expr) -> Result<Vec<usize>> {
        let mut t = self.laws.negative(e).unwrap_or(e);
        let mut key = vec![];
        if let Some(p) = self.product {
            if t == &p.one {
                return Ok(key);
            }
            while let Some((x, y)) = parts(&p.mul, t) {
                key.push(*self.atoms.get(x).ok_or(Error::Mismatch)?);
                t = y;
            }
        }
        key.push(*self.atoms.get(t).ok_or(Error::Mismatch)?);
        Ok(key)
    }

    // Merge right-associated nonempty lists. For sums, compare unsigned
    // monomials so opposite coefficients meet and cancel one pair at a time.
    pub(super) fn merge(
        &mut self,
        product: Option<&ProductLemmas>,
        x: &Expr,
        y: &Expr,
    ) -> Result<Exact> {
        self.fuel.tick()?;
        let l = self.laws;
        let (op, assoc, comm) = match product {
            Some(p) => (&p.mul, &p.mul_assoc, &p.mul_comm),
            None => (&l.add, &l.add_assoc, &l.add_comm),
        };
        let a = parts(op, x).map_or(x, |(a, _)| a);
        let b = parts(op, y).map_or(y, |(b, _)| b);
        if self.key(a)? > self.key(b)? {
            let rest = self.merge(product, y, x)?;
            return self.chain(self.swap(op, comm, x, y), rest);
        }
        let associate = |u: &Expr, v: &Expr, w: &Expr| Exact {
            lhs: apply(op, &apply(op, u, v), w),
            rhs: apply(op, u, &apply(op, v, w)),
            proof: assoc.apps([u.clone(), v.clone(), w.clone()]),
        };
        if let Some((a, tail)) = parts(op, x) {
            let rest = self.merge(product, tail, y)?;
            let step = self.chain(associate(a, tail, y), self.binary(op, self.same(a), rest)?)?;
            if product.is_some() {
                return Ok(step);
            }
            let (_, tail) = parts(op, &step.rhs).ok_or(Error::Mismatch)?;
            let result = self.sum(a, tail)?;
            return self.chain(step, result);
        }
        if product.is_none()
            && let Some(g) = &l.group
            && (l.negative(x) == Some(b) || l.negative(b) == Some(x))
        {
            let u = l.negative(x).unwrap_or(x);
            let cancel = Exact {
                lhs: apply(op, u, &g.neg.app(u.clone())),
                rhs: l.zero.clone(),
                proof: g.add_neg.app(u.clone()),
            };
            let cancel = if u == x {
                cancel
            } else {
                self.chain(self.swap(op, comm, x, b), cancel)?
            };
            if let Some((_, tail)) = parts(op, y) {
                let step = self.reverse(associate(x, b, tail))?;
                let step = self.chain(step, self.binary(op, cancel, self.same(tail))?)?;
                let result = self.sum(&l.zero, tail)?;
                return self.chain(step, result);
            }
            return Ok(cancel);
        }
        Ok(self.same(&apply(op, x, y)))
    }

    pub(super) fn sum(&mut self, x: &Expr, y: &Expr) -> Result<Exact> {
        let l = self.laws;
        if y == &l.zero {
            return Ok(Exact {
                lhs: apply(&l.add, x, y),
                rhs: x.clone(),
                proof: l.add_zero.app(x.clone()),
            });
        }
        if x == &l.zero {
            let step = self.sum(y, x)?;
            return self.chain(self.swap(&l.add, &l.add_comm, x, y), step);
        }
        self.merge(None, x, y)
    }

    fn negate(&mut self, x: &Expr, g: &GroupLemmas) -> Result<Exact> {
        let l = self.laws;
        let lhs = g.neg.app(x.clone());
        if x == &l.zero {
            let zero_add = self.sum(x, &lhs)?;
            return self.chain(
                self.reverse(zero_add)?,
                Exact {
                    lhs: apply(&l.add, x, &lhs),
                    rhs: x.clone(),
                    proof: g.add_neg.app(x.clone()),
                },
            );
        }
        if let Some(a) = l.negative(x) {
            return Ok(Exact {
                lhs,
                rhs: a.clone(),
                proof: g.neg_neg.app(a.clone()),
            });
        }
        if let Some((a, b)) = parts(&l.add, x) {
            // Negating a normalized sum preserves its unsigned sort order.
            let rhs = apply(&l.add, &g.neg.app(a.clone()), &g.neg.app(b.clone()));
            let step = Exact {
                lhs,
                rhs,
                proof: apply(&g.neg_add, a, b),
            };
            let left = self.negate(a, g)?;
            let right = self.negate(b, g)?;
            return self.chain(step, self.binary(&l.add, left, right)?);
        }
        Ok(self.same(&lhs))
    }

    pub(super) fn negate_path(&mut self, path: Exact, g: &GroupLemmas) -> Result<Exact> {
        let end = self.negate(&path.rhs, g)?;
        let lhs = g.neg.app(path.lhs.clone());
        let rhs = end.lhs.clone();
        let step = if let Some(r) = self.relation {
            Exact {
                lhs,
                rhs,
                proof: r.neg.as_ref().ok_or(Error::Mismatch)?.apps([path.lhs, path.rhs, path.proof]),
            }
        } else {
            self.map(g.neg.clone(), lhs, rhs, path)?
        };
        self.chain(step, end)
    }

    fn normalize(&mut self, e: &Expr) -> Result<Exact> {
        let l = self.laws;
        if let Some((x, y)) = parts(&l.add, e) {
            let a = self.normalize(x)?;
            let b = self.normalize(y)?;
            let end = self.sum(&a.rhs, &b.rhs)?;
            return self.chain(self.binary(&l.add, a, b)?, end);
        }
        if let Some(g) = &l.group {
            if let Some(x) = l.negative(e) {
                let a = self.normalize(x)?;
                return self.negate_path(a, g);
            }
            if let Some((x, y)) = parts(&g.sub, e) {
                let step = Exact {
                    lhs: e.clone(),
                    rhs: apply(&l.add, x, &g.neg.app(y.clone())),
                    proof: apply(&g.sub_eq_add_neg, x, y),
                };
                let a = self.normalize(x)?;
                let b = self.normalize(y)?;
                let b = self.negate_path(b, g)?;
                let end = self.sum(&a.rhs, &b.rhs)?;
                return self.chain(self.chain(step, self.binary(&l.add, a, b)?)?, end);
            }
        }
        if let Some(p) = self.product
            && let Some((x, y)) = parts(&p.mul, e)
        {
            let a = self.normalize(x)?;
            let b = self.normalize(y)?;
            let end = self.product_path(p, &a.rhs, &b.rhs)?;
            return self.chain(self.binary(&p.mul, a, b)?, end);
        }
        let next = self.atoms.len();
        self.atoms.entry(e.clone()).or_insert(next);
        Ok(self.same(e))
    }
}
