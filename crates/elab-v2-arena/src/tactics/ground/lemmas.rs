//! What one branch showed, for the other branches.
//!
//! Independent tests multiply: without this, a contradiction between two of
//! them is found again under every outcome of those split in between.
use super::*;

/// How many lemmas to keep.
const KEPT: usize = 2048;

/// What a value was split into: the value, the constructor, the place among
/// what that binds, and its type.
pub(super) type Case = (Local, usize, usize, Local);

/// A proof with the assumptions of branches that it mentions.
pub(super) struct Lemma {
    goal: Local,
    needs: Vec<Local>,
    proof: Local,
}

impl Ground<'_, '_, '_> {
    /// The variable for an assumption. Branches that assume the same share it,
    /// so that they can share what follows. `ty` is the type of the value that
    /// was split on, and None for the premise of a goal.
    pub(super) fn assume(&mut self, case: Case, ty: Option<Local>) -> Result<Local> {
        if let Some(&x) = self.assumed.get(&case) && !self.scope.contains(&x) { return Ok(x) }
        let x = self.variable(case.3)?;
        self.assumed.insert(case, x);
        if let Some(ty) = ty { self.cases.insert(x, (case.0, ty)); }
        Ok(x)
    }

    pub(super) fn remember(&mut self, goal: Local, proof: Local) -> Result<()> {
        if self.lemmas.len() >= KEPT { return Ok(()) }
        // A contradiction shows every goal.
        let (goal, proof) = match self.el.a.get(proof) {
            N::ElimEmpty(_, bad) => (self.el.a.put(N::Empty(0))?, bad),
            _ => (goal, proof),
        };
        let Some(needs) = self.needs(proof)? else { return Ok(()) };
        if self.lemmas.iter().any(|l| l.goal == goal && l.needs.iter().all(|x| needs.contains(x))) { return Ok(()) }
        self.lemmas.push(Lemma { goal, needs, proof });
        Ok(())
    }

    /// The assumptions that a term mentions. None if one doesn't hold here.
    fn needs(&mut self, x: Local) -> Result<Option<Vec<Local>>> {
        let mut needs = vec![];
        let (mut todo, mut seen) = (vec![x], HashSet::default());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            let node = self.el.a.get(x);
            if let N::Meta(_) = node && !self.context.contains(&x) && !self.holes.contains(&x) {
                if !self.scope.contains(&x) { return Ok(None) }
                needs.push(x);
            }
            todo.extend(node.children());
        }
        Ok(Some(needs))
    }

    /// A proof of the goal from what is assumed here, if a branch had one.
    pub(super) fn recall(&mut self, goal: Local) -> Result<Option<Local>> {
        let empty = self.el.a.put(N::Empty(0))?;
        self.el.a.levels.charge(self.lemmas.len())?;
        let found = self.lemmas.iter().find(|l| (l.goal == goal || l.goal == empty) && l.needs.iter().all(|x| self.scope.contains(x)));
        let Some(&Lemma { goal: shown, proof, .. }) = found else { return Ok(None) };
        if shown == goal { Ok(Some(proof)) } else { self.absurd(goal, proof).map(Some) }
    }

    /// A value to split on because one of its cases is known to be impossible.
    pub(super) fn nearly(&mut self, s: &State) -> Result<Option<Wait>> {
        let empty = self.el.a.put(N::Empty(0))?;
        self.el.a.levels.charge(self.lemmas.len())?;
        let mut found = vec![];
        for l in &self.lemmas {
            if l.goal != s.goal && l.goal != empty { continue }
            let mut missing = l.needs.iter().filter(|x| !self.scope.contains(x)).map(|x| self.cases.get(x));
            let Some(Some(&(term, ty))) = missing.next() else { continue };
            if missing.any(|c| c.is_none_or(|c| c.0 != term)) || s.index.contains_key(&term) || self.truth.contains(&term) { continue }
            if !found.contains(&(term, ty)) && !self.cases_of(term) { found.push((term, ty)); }
        }
        for (term, ty) in found {
            // A proof can be about an assumption of the branch that it is from.
            if self.needs(term)?.is_some() && self.needs(ty)?.is_some() { return Ok(Some(Wait { term, ty, rank: (false, 0, 0, 0) })) }
        }
        Ok(None)
    }

    /// Whether this branch already assumes something about a value.
    fn cases_of(&self, term: Local) -> bool { self.scope.iter().any(|x| self.cases.get(x).is_some_and(|c| c.0 == term)) }
}
