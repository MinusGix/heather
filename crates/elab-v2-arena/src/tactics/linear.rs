//! Resolve all order and addition laws at the goal carrier. The relation
//! itself may be a projection with a partially applied dictionary.
use super::*;
use heather_k1_tactics::OrderLemmas;

impl Elab<'_, '_> {
    pub(super) fn generic_linarith(&mut self, expected: Local) -> Result<Option<E>> {
        let goal = self.kernel_term(expected)?;
        let rat_order = constant(&goal).is_some_and(|id| {
            ["rLe", "rLt"]
                .iter()
                .any(|name| self.module.known(name) == Some(id))
        });
        if !rat_order && !self.has_algebra() {
            return Ok(None);
        }
        let levels = self.a.levels.tactic_params();
        let ctx = self.domains()?;
        if rat_order {
            let simp = Simp::in_context(&self.state().env, levels, &ctx);
            return Ok(Some(
                simp.with_names(&goal, |s, g| s.rat_linarith(g, |name| self.module.known(name)))?,
            ));
        }
        let carrier = match &*goal {
            Id(ty, ..) => ty.clone(),
            App(f, _) if let App(_, x) = &**f => {
                let mut ty = self
                    .state()
                    .env
                    .infer(levels, &bind(&ctx, x.clone(), true), GAS)?;
                for _ in &ctx {
                    let Pi(_, rest) = &*ty else {
                        return Err(err("expected Pi"));
                    };
                    ty = rest.clone();
                }
                ty
            }
            _ => return Ok(None),
        };
        if matches!(*carrier, Nat) {
            return Ok(None);
        }
        let local = self
            .a
            .proof(self.module, &carrier, &mut Default::default(), 0)?;
        let Some(dict) =
            self.algebra_dictionary(local, &["OrderedCommRing", "OrderedAddCommGroup"])?
        else {
            return Ok(None);
        };
        let algebra = self.algebra_laws(dict, false)?;
        let mut law = |field| self.algebra_law(dict, field);
        let laws = OrderLemmas {
            carrier,
            algebra,
            le: law("le")?,
            lt: law("lt")?,
            le_refl: law("leRefl")?,
            le_trans: law("leTrans")?,
            le_add: law("leAdd")?,
            le_add_left: law("leAddL")?,
            le_cancel: law("leCancel")?,
            lt_le: law("ltLe")?,
            lt_add: law("ltAdd")?,
            lt_add_left: law("ltAddL")?,
            lt_cancel: law("ltCancel")?,
            lt_of_lt_le: law("ltOfLtLe")?,
            lt_of_le_lt: law("ltOfLeLt")?,
            le_antisymm: law("leAntisymm")?,
        };
        let simp = Simp::in_context(&self.state().env, levels, &ctx);
        match simp.with_names(&goal, |s, g| s.linarith(g, &laws)) {
            Ok(proof) => Ok(Some(proof)),
            // The native Int solver also handles constructor arithmetic.
            Err(_)
                if constant(&laws.carrier)
                    .is_some_and(|i| self.module.known("Int") == Some(i)) =>
            {
                Ok(None)
            }
            Err(e) => Err(err(format!("linarith failed: {e:?}"))),
        }
    }
}
