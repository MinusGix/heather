//! Case split a small telescope of imported Ints, retaining the exact
//! case-defined iLe in the conclusion. Constructor arguments and any
//! same-sign arithmetic exposed by reduction go to the Nat solver.
use super::*;

struct Cases<'a> {
    env: &'a Env,
    laws: &'a NatArithLemmas,
    int: u32,
    le: u32,
    fuel: u64,
    work: k1::Fuel,
}

impl NatArithLemmas {
    /// Prove an imported iLe sequent. The outer binders are zero to six
    /// Ints, followed by iLe hypotheses. The goal is iLe or Empty. The
    /// imported Int block must have OfNat then NegSucc and one recursor.
    /// The entire original telescope is checked, including the IDs supplied
    /// by the module. Stuck mixed-sign operations return Unsupported.
    pub fn prove_i_le(
        &self,
        env: &Env,
        int: u32,
        le: u32,
        ctx: &[Expr],
        goal: &Expr,
        fuel: u64,
    ) -> Result<Decl> {
        self.verify(env)?;
        if ctx.len() > 64 || int.checked_add(3).is_none() {
            return Err(Fuel);
        }
        if !matches!(env.decl(int)?.kind, k1::Kind::Ind)
            || !matches!(env.decl(int + 3)?.kind, k1::Kind::Rec { .. })
        {
            return Err(Unsupported);
        }
        let count = ctx.iter().take_while(|t| **t == c(int)).count();
        if count > 6 {
            return Err(Fuel);
        }
        let ty = bind(ctx, goal.clone(), pi);
        let mut cases = Cases {
            env,
            laws: self,
            int,
            le,
            fuel,
            work: k1::Fuel::new(fuel),
        };
        let body = cases.branch(&ty, 0, count)?;
        let d = Decl::Def {
            univ_params: 0,
            reducible: false,
            ty,
            body,
        };
        env.check_decl(&d, fuel)?;
        Ok(d)
    }
}

impl Cases<'_> {
    fn branch(&mut self, ty: &Expr, prefix: usize, remaining: usize) -> Result<Expr> {
        self.work.tick()?;
        if remaining == 0 {
            return self.leaf(ty, prefix);
        }
        let Pi(_, tail) = &**ty else {
            return Err(Unsupported);
        };
        let int = self.int;
        let mut minor = |ctor| -> Result<Expr> {
            let specialized = self.work.replace(tail, &[c(ctor).app(v(0))], 1, 0)?;
            Ok(lam(
                n(),
                self.branch(&specialized, prefix + 1, remaining - 1)?,
            ))
        };
        let pos = minor(int + 1)?;
        let neg = minor(int + 2)?;
        let rec = Const(self.int + 3, vec![LevelExpr::zero()]).expr();
        let elim = rec.apps([lam(c(self.int), tail.clone()), pos, neg]);
        Ok(lam(c(self.int), self.work.shift(&elim, 1, 0)?.app(v(0))))
    }

    fn classify(&self, ctx: &[Expr], t: &Expr) -> Result<Expr> {
        if *t == bot() {
            return Ok(bot());
        }
        let Some((id, x, y)) = split(t) else {
            return Err(Unsupported);
        };
        if id != self.le {
            return Err(Unsupported);
        }
        let parts = |e: &Expr| -> Result<(bool, Expr)> {
            let wh = self.env.whnf_in(0, ctx, e, self.fuel)?;
            let (h, args) = wh.spine();
            let (Const(i, _), [a]) = (&**h, args.as_slice()) else {
                return Err(Unsupported);
            };
            if *i != self.int + 1 && *i != self.int + 2 {
                return Err(Unsupported);
            }
            Ok((*i == self.int + 2, a.clone()))
        };
        let ((a, x), (b, y)) = (parts(x)?, parts(y)?);
        Ok(match (a, b) {
            (false, false) => c(self.laws.le).apps([x, y]),
            (true, true) => c(self.laws.le).apps([y, x]),
            (true, false) => Unit(LevelExpr::zero()).expr(),
            (false, true) => bot(),
        })
    }

    fn leaf(&self, ty: &Expr, prefix: usize) -> Result<Expr> {
        let mut original = vec![n(); prefix];
        let mut nat = original.clone();
        let mut tail = ty;
        while let Pi(a, b) = &**tail {
            let h = self.classify(&original, a)?;
            if h == bot() {
                // The binder is impossible, even if later goals are stuck.
                let motive = lam(bot(), k1::Fuel::new(self.fuel).shift(b, 1, 0)?);
                let p = lam(a.clone(), ElimEmpty(motive, v(0)).expr());
                return Ok(bind(&original[prefix..], p, lam));
            }
            // Preserve indices with a dummy Nat for each trivial premise.
            nat.push(if matches!(*h, Unit(_)) { n() } else { h });
            original.push(a.clone());
            tail = b;
        }
        let target = self.classify(&original, tail)?;
        let p = if matches!(*target, Unit(_)) {
            Triv(LevelExpr::zero()).expr()
        } else {
            let Decl::Def { body, .. } = self.laws.prove(&nat, &target, self.fuel)? else {
                return Err(Unsupported);
            };
            body.apps(nat.iter().enumerate().map(|(i, h)| {
                if i >= prefix && *h == n() {
                    z()
                } else {
                    v((nat.len() - 1 - i) as u32)
                }
            }))
        };
        Ok(bind(&original[prefix..], p, lam))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn case_order_replay() {
        let mut env = k1::Draft::default();
        let (l, mut ds) = NatArithLemmas::install_with_decls(&mut env).unwrap();
        let int = env.len() as u32;
        let (o, d) = int::IntOrder::install(&mut env, &l).unwrap();
        ds.push(d);
        let sort = Sort(LevelExpr::zero()).expr();
        let rec = Const(int + 3, vec![LevelExpr::constant(1)])
            .expr()
            .app(lam(o.int(), sort.clone()));
        let cases = |x, a, b| rec.apps([lam(n(), a), lam(n(), b), x]);
        let pos = cases(v(1), c(l.le).apps([v(1), v(0)]), bot());
        let neg = cases(
            v(1),
            Unit(LevelExpr::zero()).expr(),
            c(l.le).apps([v(0), v(1)]),
        );
        let ints = [o.int(), o.int()];
        let d = Decl::Def {
            univ_params: 0,
            reducible: true,
            ty: bind(&ints, sort, pi),
            body: bind(&ints, cases(v(1), pos, neg), lam),
        };
        let f = 10_000_000;
        let id = env.add(&d, f).unwrap().start;
        ds.push(d);
        let le = |x, y| c(id).apps([x, y]);
        let minus = o.neg_succ(NatLit(4).expr());
        let plus = o.of_nat(NatLit(3).expr());
        let impossible = le(plus.clone(), minus.clone());
        assert!(l.prove_i_le(&env, int, id, &[], &impossible, f).is_err());
        for (ctx, g) in [
            (vec![], le(minus, plus)),
            (vec![o.int()], le(v(0), v(0))),
            (vec![impossible], bot()),
            (
                vec![o.int(), o.int(), o.int(), le(v(2), v(1)), le(v(2), v(1))],
                le(v(4), v(2)),
            ),
        ] {
            ds.push(l.prove_i_le(&env, int, id, &ctx, &g, f).unwrap());
        }
        k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
    }
}
