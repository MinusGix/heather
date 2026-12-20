//! Checked Nat definitions and induction lemmas. As in k1-omega, addition
//! and multiplication recurse on the left and x < y means S x <= y.
use super::*;
use k1::{Kind, LevelExpr};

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
    pub fn install_with_decls(env: &mut Env) -> Result<(Self, Vec<Decl>)> {
        let order = Self::install(env)?;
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
}
