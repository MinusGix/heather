//! What an arm knows: `bit = true` in `if c { … }`, and `x = C` in the arm `C`
//! of `match x { … }`. The goal of the arm has this in it already. A fact that
//! arrives later doesn't, as `h(first): a < place(s, b)` where the goal says
//! `a < b + 1`. So if two types don't fit in an arm, both take the steps that
//! the arm allows, and are compared again.
use super::{condition::Change, *};

/// A type after one step: the motive `λ v e => …` that makes `from` of the
/// value and `Refl()`, and what came of it from the arm's equation `proof`.
pub(super) struct Step { motive: E, proof: E, from: E }

/// Enough for calls within calls. A function that goes on for as long as the
/// same condition holds would never end.
const ROUNDS: usize = 8;

impl Elab<'_, '_> {
    /// A type after all steps that the arms around this place allow.
    pub(super) fn arm_steps(&mut self, t: E, d: usize) -> Result<(E, Vec<Step>)> {
        let mut steps = vec![];
        if self.arms.is_empty() { return Ok((t, steps)) }
        let t = self.a.zonk(t)?;
        let mut now = self.a.beta(t)?;
        for _ in 0..ROUNDS {
            let before = steps.len();
            for i in 0..self.arms.len() {
                let mut at = self.arms[i].0;
                for &(old, new) in &self.moved { if old == at { at = new } }
                if let Some((next, step)) = self.arm_step(now, at, d)? { steps.push(step); now = next; }
            }
            if steps.len() == before { break }
        }
        Ok((now, steps))
    }

    /// Where the context has equations that nobody named. An arm knows them, but
    /// as facts of their own they would only be in the way.
    pub(super) fn unnamed_equations(&self) -> Vec<usize> {
        let mut found: Vec<_> = self.arms.iter().filter(|x| x.1).map(|x| x.0).collect();
        for &(old, new) in &self.moved { if found.contains(&old) { found.push(new) } }
        found
    }

    fn arm_step(&mut self, t: E, at: usize, d: usize) -> Result<Option<(E, Step)>> {
        let Some(&(_, says)) = self.ctx.get(at) else { return Ok(None) };
        let by = (self.ctx.len() - at) as u32;
        let says = self.a.shift(says, by)?;
        let says = self.a.zonk(says)?;
        let Id(ty, value, now) = self.a.get(says) else { return Ok(None) };
        if matches!(self.a.get(now), Var(_)) || self.a.alike(value, now)? { return Ok(None) }
        let written = self.written_out(t, value, d)?;
        // Under the value and the equation.
        let x = self.with_variable(written, (value, ty), d)?;
        let (x, v, e) = (self.a.shift(x, 1)?, self.a.put(Var(1))?, self.a.put(Var(0))?);
        let own = self.a.shift(value, 2)?;
        let of = self.a.shift(ty, 2)?;
        let x = self.replaced(x, own, Some(Change { ty: of, new: v, same: e }), &mut |el, elim, same| el.on_new(elim, v, same), d)?;
        if !self.a.depends_on(x, 0, d)? && !self.a.depends_on(x, 1, d)? { return Ok(None) }
        let [ty1, value1] = [self.a.shift(ty, 1)?, self.a.shift(value, 1)?];
        let last = self.a.put(Var(0))?;
        let says = self.a.put(Id(ty1, value1, last))?;
        let motive = self.a.put(Lam(says, x))?;
        let motive = self.a.put(Lam(ty, motive))?;
        let proof = self.a.put(Var(by - 1))?;
        let next = self.a.apply(motive, &[now, proof])?;
        let next = self.a.beta(next)?;
        let next = self.a.arms_taken(self.module, next, d)?;
        Ok(Some((next, Step { motive, proof, from: t })))
    }

    /// A proof of the type after the steps, from one of the type before.
    pub(super) fn step_on(&mut self, mut x: E, steps: &[Step]) -> Result<E> {
        for s in steps { x = self.a.put(J(s.motive, x, s.proof))?; }
        Ok(x)
    }

    /// The other way round.
    pub(super) fn step_back(&mut self, mut x: E, steps: &[Step]) -> Result<E> {
        for s in steps.iter().rev() {
            let (Lam(ty, inner), v) = (self.a.get(s.motive), self.a.put(Var(0))?) else { return Err("expected a motive".into()) };
            let Lam(says, stepped) = self.a.get(inner) else { return Err("expected a motive".into()) };
            let from = self.a.shift(s.from, 3)?;
            let motive = self.a.put(Pi(stepped, from))?;
            let motive = self.a.put(Lam(says, motive))?;
            let motive = self.a.put(Lam(ty, motive))?;
            let same = self.a.put(Lam(s.from, v))?;
            let back = self.a.put(J(motive, same, s.proof))?;
            x = self.a.put(App(back, x))?;
        }
        Ok(x)
    }

    /// `x: from` as a proof of `to`, if the two fit after the steps.
    #[cold]
    pub(super) fn fitted(&mut self, x: E, from: E, to: E, d: usize) -> Result<Option<E>> {
        if self.arms.is_empty() { return Ok(None) }
        let found = self.tried(|el| {
            let ((a, there), (b, back)) = (el.arm_steps(from, d)?, el.arm_steps(to, d)?);
            ensure(!there.is_empty() || !back.is_empty(), "type mismatch")?;
            el.equate(a, b)?;
            let x = el.step_on(x, &there)?;
            el.step_back(x, &back)
        })?;
        Ok(found.ok())
    }

    /// Prove a goal by `prove`, and if that fails, once more after the steps of
    /// the arms for the goal and for the `facts` that have some.
    pub(super) fn in_arms(&mut self, goal: E, facts: impl FnOnce(&mut Self) -> Result<Vec<(E, E)>>,
        mut prove: impl FnMut(&mut Self, E) -> Result<E>, d: usize) -> Result<E>
    {
        if self.arms.is_empty() { return prove(self, goal) }
        let failed = match self.tried(|el| prove(el, goal))? { Ok(x) => return Ok(x), Err(e) => e };
        let (next, steps) = self.arm_steps(goal, d)?;
        let mut new = vec![];
        for (x, ty) in facts(self)? {
            let (ty, steps) = self.arm_steps(ty, d)?;
            if !steps.is_empty() { new.push((self.step_on(x, &steps)?, ty)) }
        }
        if steps.is_empty() && new.is_empty() { return Err(failed) }
        let next = self.a.shift(next, new.len() as u32)?;
        match self.tried(|el| el.assuming(&new, None, |el| prove(el, next)))? {
            Ok(x) => self.step_back(x, &steps),
            Err(_) => Err(failed),
        }
    }
}
