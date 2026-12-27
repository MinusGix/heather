//! `linarith` for the fractions of `std::num::rat`, whose order is `Rat::Le` and
//! `Rat::Lt`. That file can't use `Rat::field`, which is made from what it proves.
use super::*;

impl Elab<'_, '_> {
    pub(super) fn rat_linarith(&mut self, expected: Local) -> Result<Option<E>> {
        let goal = self.kernel_term(expected)?;
        if !constant(&goal).is_some_and(|id| ["Rat::Le", "Rat::Lt"].iter().any(|name| self.module.known(name) == Some(id))) {
            return Ok(None)
        }
        let ctx = self.domains()?;
        let simp = Simp::in_context(&self.state().env, self.a.levels.tactic_params(), &ctx);
        Ok(Some(simp.with_names(&goal, |s, g| s.rat_linarith(g, |name| self.module.known(name)))?))
    }
}
