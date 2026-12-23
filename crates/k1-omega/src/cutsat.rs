//! Replay arithmetic cuts as a sequence of checked implications. All
//! expressions use the original context. No producer-supplied coefficient,
//! rounding result or divisibility witness is trusted.
use super::*;

#[derive(Clone, Debug)]
pub enum Cut {
    /// Linear equality, disequality or bound, including rounded cuts.
    Derive(Expr),
    /// Verify both dividend = divisor * quotient + remainder and
    /// remainder < divisor. All terms are natural numbers.
    DivMod {
        dividend: Expr,
        divisor: u64,
        quotient: Expr,
        remainder: Expr,
    },
}

impl NatArithLemmas {
    /// Reconstruct each cut with the linear solver, then discharge its
    /// hypothesis by application. Fuel bounds each reconstruction and
    /// the final kernel check. The result is closed over ctx.
    pub fn cutsat(
        &self,
        env: &Env,
        ctx: &[Expr],
        cuts: &[Cut],
        goal: &Expr,
        fuel: u64,
    ) -> Result<Decl> {
        self.verify(env)?;
        if cuts.len() > 32 || ctx.len() > 128 {
            return Err(Fuel);
        }
        let mut f = k1::Fuel::new(fuel);
        let mut tele = ctx.to_vec();
        let mut steps = vec![];
        let mut derive = |claim: &Expr| -> Result<()> {
            let ty = f.shift(claim, steps.len(), 0)?;
            let Decl::Def { body, .. } = self.prove(&tele, &ty, fuel)? else {
                return Err(Unsupported);
            };
            let p = body.apps((0..tele.len() as u32).rev().map(v));
            steps.push((ty.clone(), p));
            tele.push(ty);
            Ok(())
        };
        for cut in cuts {
            match cut {
                Cut::Derive(t) => derive(t)?,
                Cut::DivMod {
                    dividend,
                    divisor,
                    quotient,
                    remainder,
                } => {
                    if *divisor == 0 {
                        return Err(Unsupported);
                    }
                    let d = literal((*divisor).into())?;
                    let product = c(self.mul).apps([d.clone(), quotient.clone()]);
                    derive(&eq(
                        dividend.clone(),
                        c(self.add).apps([product, remainder.clone()]),
                    ))?;
                    derive(&c(self.lt).apps([remainder.clone(), d]))?;
                }
            }
        }
        let target = f.shift(goal, steps.len(), 0)?;
        let Decl::Def { body, .. } = self.prove(&tele, &target, fuel)? else {
            return Err(Unsupported);
        };
        let mut proof = body.apps((0..tele.len() as u32).rev().map(v));
        for (ty, p) in steps.into_iter().rev() {
            proof = lam(ty, proof).app(p);
        }
        let d = Decl::Def {
            univ_params: 0,
            reducible: false,
            ty: bind(ctx, goal.clone(), pi),
            body: bind(ctx, proof, lam),
        };
        env.check_decl(&d, fuel)?;
        Ok(d)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const F: u64 = 10_000_000;
    #[test]
    fn cuts_replay() {
        let mut env = k1::Draft::default();
        let (l, mut ds) = NatArithLemmas::install_with_decls(&mut env).unwrap();
        let twice = |x| c(l.mul).apps([NatLit(2).expr(), x]);
        let le = |x, y| c(l.le).apps([x, y]);
        let div = |r| Cut::DivMod {
            dividend: s(twice(v(0))),
            divisor: 2,
            quotient: v(0),
            remainder: r,
        };
        let g = le(v(0), s(twice(v(0))));
        assert!(l.cutsat(&env, &[n()], &[div(z())], &g, F).is_err());
        let d = l.cutsat(&env, &[n()], &[div(s(z()))], &g, F).unwrap();
        ds.push(d);
        let ctx = [n(), le(twice(v(0)), NatLit(5).expr())];
        let bound = |k| le(v(1), NatLit(k).expr());
        assert!(
            l.cutsat(&env, &ctx, &[Cut::Derive(bound(1))], &bound(3), F)
                .is_err()
        );
        ds.push(
            l.cutsat(&env, &ctx, &[Cut::Derive(bound(2))], &bound(3), F)
                .unwrap(),
        );
        let parity = [n(), eq(twice(v(0)), NatLit(3).expr())];
        ds.push(l.cutsat(&env, &parity, &[], &bot(), F).unwrap());
        k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
    }
}
