use super::*;

impl<H: Host> Run<'_, H> {
    pub(super) fn cdcl(&mut self, args: &[Expr]) -> Result<Expr> {
        let [cs, vars, fuel, tail @ ..] = args else {
            return Err("expected clauses, variable count and search fuel".into());
        };
        let search = self
            .sym("cd_search")?
            .apps([cs.clone(), vars.clone(), fuel.clone()]);
        let result = self.whnf(&search)?;
        let (head, fields) = result.spine();
        match (fields.as_slice(), tail) {
            ([_, _, state], []) if *head == self.sym("CDModel")? => {
                let model = self.sym("cd_valuation")?.app(state.clone());
                self.checked_decision(self.sym("all_true")?.apps([cs.clone(), model]))
            }
            ([_, _, log], [valuation]) if *head == self.sym("CDUnsat")? => {
                let nil = self.sym("Nil")?.app(self.sym("Step")?);
                let steps = self.sym("cd_steps")?.apps([log.clone(), nil]);
                self.refute("cd_refuted", cs, &steps, valuation)
            }
            _ => Err("CDCL failed or unexpected result".into()),
        }
    }

    pub(super) fn refute(
        &mut self,
        lemma: &str,
        cs: &Expr,
        steps: &Expr,
        v: &Expr,
    ) -> Result<Expr> {
        let db = self.sym("formula_of")?.app(cs.clone());
        let ok = self.decide(self.sym("check")?.apps([db, steps.clone()]))?;
        Ok(self
            .sym(lemma)?
            .apps([cs.clone(), steps.clone(), ok, v.clone()]))
    }

    // Keep the actual checker call in the proof even if the expected
    // type is definitionally simpler.
    fn checked_decision(&mut self, check: Expr) -> Result<Expr> {
        let ok = self.decide(check.clone())?;
        let ty = Id(self.sym("Bool")?, check, self.bool_ctors()?.0).expr();
        Ok(Lam(ty, Var(0).expr()).expr().app(ok))
    }

    pub(super) fn cutsat(&mut self, goal: &Expr, args: &[Expr]) -> Result<Expr> {
        if let Some(cert) = self.host.cutsat_certificate(goal, args, self.fuel) {
            let cert = cert.map_err(kernel)?;
            let k1::Decl::Def { body, univ_params: 0, .. } = &cert else {
                return Err("expected monomorphic arithmetic proof".into());
            };
            let (env, levels, ctx) = self.host.context();
            env.check_decl(&cert, self.fuel).map_err(kernel)?;
            let proof = body.apps((0..ctx.len() as u32).rev().map(|i| Var(i).expr()));
            Simp::in_context(env, levels, ctx)
                .check(goal.clone(), proof.clone()).map_err(kernel)?;
            return Ok(proof);
        }
        match args {
            [c] => {
                let check = self.sym("cs_constant_check")?.app(c.clone());
                let ok = self.decide(check)?;
                Ok(self.sym("cs_nonzero")?.apps([c.clone(), ok]))
            }
            [db, proof] => {
                let check = self.sym("check_proof")?.apps([db.clone(), proof.clone()]);
                self.checked_decision(check)
            }
            [_, _, _, _, _, predicate] => {
                let call = self.sym("cs_diagnose_sat")?.apps(args[..5].iter().cloned());
                self.checked_decision(predicate.app(call))
            }
            _ => {
                Err("expected database and certificate or diagnosis arguments and predicate".into())
            }
        }
    }
}
