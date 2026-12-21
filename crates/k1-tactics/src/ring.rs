use super::*;

/// Monomorphic binary operations and their checked laws, applied in
/// left-to-right variable order. Associativity points to the right,
/// left_distrib expands x*(y+z), and mul_succ proves x*S(y) = x*y+x.
pub struct NatLemmas {
    pub add: u32,
    pub mul: u32,
    pub add_zero: Expr,
    pub zero_add: Expr,
    pub add_succ: Expr,
    pub add_assoc: Expr,
    pub add_comm: Expr,
    pub mul_zero: Expr,
    pub mul_succ: Expr,
    pub mul_assoc: Expr,
    pub mul_comm: Expr,
    pub left_distrib: Expr,
}

fn op(id: u32) -> Expr {
    Const(id, vec![]).expr()
}
fn call(id: u32, x: &Expr, y: &Expr) -> Expr {
    op(id).apps([x.clone(), y.clone()])
}
fn split(id: u32, e: &Expr) -> Option<(&Expr, &Expr)> {
    if let App(f, y) = &**e
        && let App(h, x) = &**f
        && h == &op(id)
    {
        Some((x, y))
    } else {
        None
    }
}
fn one() -> Expr {
    Succ(Zero.expr()).expr()
}

// A path to a normal form. Skip identity paths when composing or
// lifting, so unchanged subtrees contribute no eliminators.
impl Exact {
    fn same(x: &Expr) -> Self {
        Self {
            lhs: x.clone(),
            rhs: x.clone(),
            proof: refl(Nat.expr(), x.clone()),
        }
    }
    fn then(self, next: Self) -> Result<Self> {
        if self.lhs == self.rhs {
            return Ok(next);
        }
        if next.lhs == next.rhs {
            return Ok(Self {
                rhs: next.rhs,
                ..self
            });
        }
        let proof = trans(
            Nat.expr(),
            self.lhs.clone(),
            self.rhs,
            next.rhs.clone(),
            self.proof,
            next.proof,
        )?;
        Ok(Self {
            lhs: self.lhs,
            rhs: next.rhs,
            proof,
        })
    }
    fn reverse(self) -> Result<Self> {
        let proof = sym(Nat.expr(), self.lhs.clone(), self.rhs.clone(), self.proof)?;
        Ok(Self {
            lhs: self.rhs,
            rhs: self.lhs,
            proof,
        })
    }
    fn map(self, f: Expr, lhs: Expr, rhs: Expr) -> Result<Self> {
        if self.lhs == self.rhs {
            return Ok(Self::same(&lhs));
        }
        let proof = cong(Nat.expr(), Nat.expr(), f, self.lhs, self.rhs, self.proof)?;
        Ok(Self { lhs, rhs, proof })
    }
    fn binary(id: u32, a: Self, b: Self) -> Result<Self> {
        let start = call(id, &a.lhs, &b.lhs);
        let mid = call(id, &a.rhs, &b.lhs);
        let end = call(id, &a.rhs, &b.rhs);
        let left = Lam(Nat.expr(), call(id, &Var(0).expr(), &lift(&b.lhs, 1)?)).expr();
        let right = op(id).app(a.rhs.clone());
        a.map(left, start, mid.clone())?
            .then(b.map(right, mid, end)?)
    }
}

struct Ring<'a> {
    laws: &'a NatLemmas,
    fuel: Fuel,
}

impl Ring<'_> {
    fn swap(&self, id: u32, x: &Expr, y: &Expr) -> Exact {
        let l = self.laws;
        let comm = if id == l.add {
            &l.add_comm
        } else {
            &l.mul_comm
        };
        Exact {
            lhs: call(id, x, y),
            rhs: call(id, y, x),
            proof: comm.apps([x.clone(), y.clone()]),
        }
    }

    // Both sums and products are nonempty right-associated lists here.
    // Compare monomials lexicographically by their sorted variable indices.
    fn key(&self, e: &Expr) -> Result<Vec<u32>> {
        let mut key = vec![];
        let mut t = e;
        while let Some((x, y)) = split(self.laws.mul, t) {
            let Var(i) = **x else {
                return Err(Error::Mismatch);
            };
            key.push(i);
            t = y;
        }
        if let Var(i) = **t {
            key.push(i);
        }
        Ok(key)
    }

    fn merge(&mut self, id: u32, x: &Expr, y: &Expr) -> Result<Exact> {
        self.fuel.tick()?;
        let l = self.laws;
        let first = |e: &Expr| split(id, e).map_or_else(|| e.clone(), |(a, _)| a.clone());
        if self.key(&first(x))? > self.key(&first(y))? {
            return self.swap(id, x, y).then(self.merge(id, y, x)?);
        }
        let Some((a, b)) = split(id, x) else {
            return Ok(Exact::same(&call(id, x, y)));
        };
        let assoc = if id == l.add {
            &l.add_assoc
        } else {
            &l.mul_assoc
        };
        let step = Exact {
            lhs: call(id, x, y),
            rhs: call(id, a, &call(id, b, y)),
            proof: assoc.apps([a.clone(), b.clone(), y.clone()]),
        };
        step.then(Exact::binary(id, Exact::same(a), self.merge(id, b, y)?)?)
    }

    fn sum(&mut self, x: &Expr, y: &Expr) -> Result<Exact> {
        let l = self.laws;
        let lhs = call(l.add, x, y);
        if **x == Zero {
            return Ok(Exact {
                lhs,
                rhs: y.clone(),
                proof: l.zero_add.app(y.clone()),
            });
        }
        if **y == Zero {
            return Ok(Exact {
                lhs,
                rhs: x.clone(),
                proof: l.add_zero.app(x.clone()),
            });
        }
        self.merge(l.add, x, y)
    }

    fn product(&mut self, x: &Expr, y: &Expr) -> Result<Exact> {
        self.fuel.tick()?;
        let l = self.laws;
        let lhs = call(l.mul, x, y);
        let zero = Exact {
            lhs: call(l.mul, x, &Zero.expr()),
            rhs: Zero.expr(),
            proof: l.mul_zero.app(x.clone()),
        };
        if **y == Zero {
            return Ok(zero);
        }
        if y == &one() {
            let step = Exact {
                lhs,
                rhs: call(l.add, &zero.lhs, x),
                proof: l.mul_succ.apps([x.clone(), Zero.expr()]),
            };
            return step
                .then(Exact::binary(l.add, zero, Exact::same(x))?)?
                .then(self.sum(&Zero.expr(), x)?);
        }
        if **x == Zero || x == &one() {
            return self.swap(l.mul, x, y).then(self.product(y, x)?);
        }
        if let Some((a, b)) = split(l.add, y) {
            let p = self.product(x, a)?;
            let q = self.product(x, b)?;
            let step = Exact {
                lhs,
                rhs: call(l.add, &p.lhs, &q.lhs),
                proof: l.left_distrib.apps([x.clone(), a.clone(), b.clone()]),
            };
            let sum = self.sum(&p.rhs, &q.rhs)?;
            return step.then(Exact::binary(l.add, p, q)?)?.then(sum);
        }
        if split(l.add, x).is_some() {
            return self.swap(l.mul, x, y).then(self.product(y, x)?);
        }
        self.merge(l.mul, x, y)
    }

    fn successor(&mut self, x: &Expr) -> Result<Exact> {
        let l = self.laws;
        let z = Zero.expr();
        let start = call(l.add, x, &one());
        let mid = Succ(call(l.add, x, &z)).expr();
        let end = Succ(x.clone()).expr();
        let p = Exact {
            lhs: start,
            rhs: mid.clone(),
            proof: l.add_succ.apps([x.clone(), z.clone()]),
        };
        let q = cong(
            Nat.expr(),
            Nat.expr(),
            Lam(Nat.expr(), Succ(Var(0).expr()).expr()).expr(),
            call(l.add, x, &z),
            x.clone(),
            l.add_zero.app(x.clone()),
        )?;
        let step = p
            .then(Exact {
                lhs: mid,
                rhs: end,
                proof: q,
            })?
            .reverse()?;
        let a = self.normalize(x)?;
        let sum = self.sum(&a.rhs, &one())?;
        step.then(Exact::binary(l.add, a, Exact::same(&one()))?)?
            .then(sum)
    }

    fn normalize(&mut self, e: &Expr) -> Result<Exact> {
        let l = self.laws;
        match &**e {
            Zero | NatLit(0) => Ok(Exact::same(&Zero.expr())),
            NatLit(1) => Ok(Exact::same(&one())),
            NatLit(i) => self.successor(&NatLit(i - 1).expr()),
            Succ(x) if **x == Zero => Ok(Exact::same(&one())),
            Succ(x) => self.successor(x),
            Var(_) => Ok(Exact::same(e)),
            _ => {
                for id in [l.add, l.mul] {
                    if let Some((x, y)) = split(id, e) {
                        let a = self.normalize(x)?;
                        let b = self.normalize(y)?;
                        let tail = if id == l.add {
                            self.sum(&a.rhs, &b.rhs)?
                        } else {
                            self.product(&a.rhs, &b.rhs)?
                        };
                        return Exact::binary(id, a, b)?.then(tail);
                    }
                }
                Err(Error::Expected("Nat polynomial"))
            }
        }
    }
}

// Bound expanded size before constructing any paths. Count repeated factors
// as well as coefficients, even in subexpressions multiplied by zero.
// Return (summands, total factors), counting a unit as one factor.
fn size(l: &NatLemmas, e: &Expr, depth: u32) -> Result<(u64, u64)> {
    if depth > 48 {
        return Err(Error::Fuel);
    }
    let sub = |x| size(l, x, depth + 1);
    let (terms, factors) = match &**e {
        Zero | Var(_) => (1, 1),
        NatLit(i) => ((*i).max(1), (*i).max(1)),
        Succ(x) => {
            let (m, a) = sub(x)?;
            (m + 1, a + 1)
        }
        _ => {
            if let Some((x, y)) = split(l.add, e) {
                let (m, a) = sub(x)?;
                let (n, b) = sub(y)?;
                (m + n, a + b)
            } else if let Some((x, y)) = split(l.mul, e) {
                let (m, a) = sub(x)?;
                let (n, b) = sub(y)?;
                (m * n, a * n + b * m)
            } else {
                return Err(Error::Expected("Nat polynomial"));
            }
        }
    };
    if factors > 48 {
        Err(Error::Fuel)
    } else {
        Ok((terms, factors))
    }
}

impl Simp<'_> {
    /// Normalize small Nat polynomials to sorted sums of sorted products.
    /// Coefficients use repeated summands. More than 48 factors per expanded side (including units)
    /// returns Fuel and different normal forms return Mismatch.
    pub fn nat_ring(&self, goal: &Expr, laws: &NatLemmas) -> Result<Expr> {
        let proof = self.nat_ring_candidate(goal, laws)?;
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    // Live submission checks the candidate against the original target in the arena.
    pub(crate) fn nat_ring_candidate(&self, goal: &Expr, laws: &NatLemmas) -> Result<Expr> {
        let Id(t, x, y) = &**goal else {
            return Err(Error::Expected("Id"));
        };
        if **t != Nat || laws.add == laws.mul {
            return Err(Error::Expected("Nat and distinct operations"));
        }
        size(laws, x, 0)?;
        size(laws, y, 0)?;
        self.infer(goal)?;
        let mut ring = Ring {
            laws,
            fuel: Fuel::new(FUEL),
        };
        let a = ring.normalize(x)?;
        let b = ring.normalize(y)?;
        if a.rhs != b.rhs {
            return Err(Error::Mismatch);
        }
        Ok(a.then(b.reverse()?)?.proof)
    }
}

// Generic semiring and ring normalization shares the sorted signed-sum
// representation and equality-path operations of the additive solver.
use super::abel::{Normalizer, apply, parts};

impl Simp<'_> {
    /// Prove an identity using the supplied commutative semiring or ring.
    /// Coefficients are repeated summands, with a limit of 48 expanded factors.
    pub fn ring(&self, goal: &Expr, laws: &AlgebraLemmas) -> Result<Expr> {
        let product = laws.product.as_ref().ok_or(Error::Expected("multiplication laws"))?;
        self.algebra(goal, laws, Some(product))
    }
}

impl Normalizer<'_> {
    pub(super) fn product_path(&mut self, p: &ProductLemmas, x: &Expr, y: &Expr) -> Result<Exact> {
        self.fuel.tick()?;
        let l = self.laws;
        let lhs = apply(&p.mul, x, y);
        if y == &l.zero || y == &p.one {
            let (rhs, law) = if y == &l.zero {
                (&l.zero, &p.mul_zero)
            } else {
                (x, &p.mul_one)
            };
            return Ok(Exact { lhs, rhs: rhs.clone(), proof: law.app(x.clone()) });
        }
        if let Some((a, b)) = parts(&l.add, y) {
            let u = self.product_path(p, x, a)?;
            let v = self.product_path(p, x, b)?;
            let step = Exact {
                lhs,
                rhs: apply(&l.add, &u.lhs, &v.lhs),
                proof: p.left_distrib.apps([x.clone(), a.clone(), b.clone()]),
            };
            let end = self.sum(&u.rhs, &v.rhs)?;
            let mid = self.binary(&l.add, u, v)?;
            return self.chain(self.chain(step, mid)?, end);
        }
        if let Some(g) = &l.group && let Some(a) = l.negative(y) {
            let mul_neg = p.mul_neg.as_ref().ok_or(Error::Expected("mul_neg"))?;
            let u = self.product_path(p, x, a)?;
            let step = Exact {
                lhs, rhs: g.neg.app(u.lhs.clone()), proof: apply(mul_neg, x, a),
            };
            let end = self.negate_path(u, g)?;
            return self.chain(step, end);
        }
        if x == &l.zero || x == &p.one || parts(&l.add, x).is_some() || l.negative(x).is_some() {
            let end = self.product_path(p, y, x)?;
            return self.chain(self.swap(&p.mul, &p.mul_comm, x, y), end);
        }
        self.merge(Some(p), x, y)
    }
}
