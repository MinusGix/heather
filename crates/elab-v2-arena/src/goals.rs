//! What a call leaves out and nothing in scope proves. `f(x, .. := by ring)`
//! has a proof for each of these, and `apply f(x); p` is for a call that leaves
//! one. Any of them can be given by the name that `f` has for it, as in
//! `f(x, hy := by ring)`.
use super::*;
use scope::Unfilled;

/// A proof that a call leaves out.
struct Goal {
    name: Option<String>,
    left: Unfilled,
}

impl Elab<'_, '_> {
    #[cold]
    pub(super) fn goals(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let [call, body] = args else { return Err("apply".into()) };
        let outer = std::mem::take(&mut self.unfilled);
        let result = self.with_goals(call.kind.value, (body.kind.value, body.kind.name.is_some()), goal, d);
        let left = std::mem::replace(&mut self.unfilled, outer);
        self.unfilled.extend(left);
        result
    }

    /// The body proves each of the goals that are left, or if not, the only one.
    fn with_goals(&mut self, call: Index, (body, each): (Index, bool), goal: E, d: usize) -> Result<E> {
        let x = self.while_waiting(false, |el| el.check(call, goal, d))?;
        let mut open = vec![];
        for left in std::mem::take(&mut self.unfilled) { open.push((self.argument_at(x, &left), left)); }
        open.sort_by_key(|g| g.0.unwrap_or(usize::MAX));
        self.unfilled = open.into_iter().map(|g| g.1).collect();
        // The same search as without a body, but what it can't decide is left.
        for group in self.groups()? { self.fill(&group, true)?; }
        let mut goals = vec![];
        for left in std::mem::take(&mut self.unfilled) {
            let found = self.a.whnf(self.module, left.hole, 0)?;
            if !self.a.open_head(found) { continue }
            if !self.is_statement(&left)? { self.unfilled.push(left); continue }
            let name = self.argument_at(x, &left).and_then(|at| self.label(self.a.head_args(x).0, at));
            goals.push(Goal { name, left });
        }
        if goals.is_empty() {
            let what = self.head_text(call);
            let text = if each { format!("nothing is left to prove after `{what}`. Leave out `.. :=`") }
                else { format!("nothing is left to prove after `{what}`. Leave out `apply`, and what follows it") };
            return Err(tactics::err(text).at(self.ast[if each { body } else { call }].span))
        }
        if !each && let [_, _, ..] = goals[..] { return Err(self.goals_left(call, &goals)?) }
        let count = goals.len();
        let mut failed = vec![];
        for g in goals {
            match self.goal_by(&g, body, d) {
                Err(e) if count > 1 && !e.is_resource_error() && !e.wants_more() => {
                    let ty = self.format_local(g.left.ty, self.ctx.len());
                    failed.push((format!("{}: {ty}", g.name.as_deref().unwrap_or("_")), e))
                }
                done => done?,
            }
        }
        Error::each("`.. :=`", failed, count, "goals").map_or(Ok(x), Err)
    }

    /// Which argument of a call a hole is.
    fn argument_at(&self, call: E, left: &Unfilled) -> Option<usize> { self.a.head_args(call).1.iter().position(|&a| a == left.hole) }

    /// Prove one goal with this.
    fn goal_by(&mut self, g: &Goal, body: Index, d: usize) -> Result<()> {
        ensure(g.left.ctx.len() == self.ctx.len(), "a goal under a binder")?;
        let ty = self.a.zonk(g.left.ty)?;
        let ty = self.a.beta(ty)?;
        let proof = self.while_waiting(false, |el| el.check(body, ty, d))?;
        self.equate(g.left.hole, proof).map_err(|e| e.at(self.ast[body].span))
    }

    /// What the function calls its argument at this position.
    pub(super) fn label(&self, head: solve::Node, at: usize) -> Option<String> {
        let Global(id, _) = head else { return None };
        let name = if let Some(&(family, _)) = self.module.observations.get(&id) {
            let f = &self.module.families[&family];
            let field = (id - family - 2) as usize;
            f.called.iter().find(|c| c.0 == field)?.1.get(at.checked_sub(f.params.len() + 1)?)?.as_str()
        } else if let Some(family) = self.module.built_by(id) {
            self.module.families[&family].part(id, at)?
        } else {
            self.module.modes.get(&id)?.get(at)?.label()?
        };
        (!name.is_empty() && name != "_" && !name.starts_with('$')).then(|| name.to_owned())
    }

    fn goals_left(&mut self, call: Index, open: &[Goal]) -> Result<Box<Error>> {
        let what = self.head_text(call);
        let names: Vec<_> = open.iter().map(|g| g.name.as_deref().unwrap_or("_")).collect();
        let given: Vec<_> = names.iter().map(|n| if *n == "_" { "…".to_owned() } else { format!("{n} := …") }).collect();
        let mut text = format!("`{what}` leaves {} goals, and `apply` is for one. Write the others as arguments: `{what}({})`", open.len(), given.join(", "));
        for (g, name) in open.iter().zip(names) {
            let ty = self.a.zonk(g.left.ty)?;
            text += &format!("\n  {name}: {}", self.format_local(ty, self.ctx.len()));
        }
        Ok(tactics::err(text).at(self.ast[call].span))
    }
}
