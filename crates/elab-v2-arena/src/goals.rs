//! Goals: what a call leaves out and nothing in scope proves. `apply f(x); p`
//! is for a call that leaves one, and `apply f(x); ?h := p; ?g := q;` proves
//! several by the names that `f` has for them. Where `?h` is written in a term
//! itself, the parser has put the proof there already.
use super::*;
use scope::Unfilled;

/// A proof that a call leaves out.
struct Goal {
    name: Option<String>,
    left: Unfilled,
}

impl Elab<'_, '_> {
    /// The arguments are the call, and then either the rest of the block or a
    /// proof for each goal with its name.
    #[cold]
    pub(super) fn goals(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let [call, proofs @ ..] = args else { return Err("apply".into()) };
        let outer = std::mem::take(&mut self.unfilled);
        let result = self.with_goals(call.kind.value, proofs, goal, d);
        let left = std::mem::replace(&mut self.unfilled, outer);
        self.unfilled.extend(left);
        result
    }

    fn with_goals(&mut self, call: Index, proofs: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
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
            return Err(tactics::err(format!("nothing is left to prove after `{what}`. Leave out `apply`, and what follows it")).at(self.ast[call].span))
        }
        if let [body] = proofs && body.kind.name.is_none() {
            let [goal] = &goals[..] else { return Err(self.goals_left(call, &goals)?) };
            self.goal_by(goal, body.kind.value, d)?;
            return Ok(x)
        }
        for proof in proofs {
            let name = self.ast[proof.kind.name.unwrap().kind];
            let Some(at) = goals.iter().position(|g| g.name.as_deref() == Some(name)) else {
                let names: Vec<_> = goals.iter().map(|g| format!("`?{}`", g.name.as_deref().unwrap_or("_"))).collect();
                let rest = if names.is_empty() { "nothing else".to_owned() } else { names.join(" and ") };
                return Err(tactics::err(format!("`{}` leaves no goal `?{name}`. It leaves {rest}", self.head_text(call))).at(proof.span))
            };
            let goal = goals.remove(at);
            self.goal_by(&goal, proof.kind.value, d)?;
        }
        if goals.is_empty() { Ok(x) } else { Err(self.goals_left(call, &goals)?) }
    }

    /// Where the proof of `?name` was put, so not a pair of parentheses. That
    /// proof comes later in the text.
    pub(super) fn is_named_goal(&self, i: Index, inside: Index) -> bool { self.ast[inside].span.start >= self.ast[i].span.end }

    /// Only a proof can come later. A value is given where it is used.
    pub(super) fn only_a_proof(&mut self, i: Index, ty: E) -> Result<()> {
        let ty = self.a.zonk(ty)?;
        if self.says_something(ty)? && (self.proving || !self.holds_data(ty, &mut vec![], 0)?) { return Ok(()) }
        let ty = self.format_local(ty, self.ctx.len());
        Err(tactics::err(format!("only a proof can come later, and this is a `{ty}`. Write the value here")).at(self.ast[i].span))
    }

    /// Which argument of a call a hole is.
    fn argument_at(&self, call: E, left: &Unfilled) -> Option<usize> { self.a.head_args(call).1.iter().position(|&a| a == left.hole) }

    /// Prove one goal with this.
    fn goal_by(&mut self, g: &Goal, body: Index, d: usize) -> Result<()> {
        ensure(g.left.ctx.len() == self.ctx.len(), "a goal under a binder")?;
        // An instance can say what the goal is, or fill a hole in it.
        if !self.pending.is_empty() { self.resolve_known()?; }
        let ty = self.a.stated(self.module, g.left.ty, d)?;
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
            f.called.iter().find(|c| c.0 == field)?.1.get(at.checked_sub(f.params.len() + 1)?)?.name.as_str()
        } else if let Some(family) = self.module.built_by(id) {
            self.module.families[&family].part(id, at)?
        } else {
            self.module.modes.get(&id)?.get(at)?.label()?
        };
        (!name.is_empty() && name != "_" && !name.starts_with('$')).then(|| name.to_owned())
    }

    /// The tactic that finds this argument where a call leaves it out.
    pub(super) fn argument_tactic(&self, head: solve::Node, at: usize) -> Option<&str> {
        let Global(id, _) = head else { return None };
        if let Some(&(family, _)) = self.module.observations.get(&id) {
            let f = &self.module.families[&family];
            let field = (id - family - 2) as usize;
            return f.called.iter().find(|c| c.0 == field)?.1.get(at.checked_sub(f.params.len() + 1)?)?.tactic.as_deref()
        }
        let name = self.module.modes.get(&id)?.get(at)?.label()?;
        self.module.defaults.get(&id)?.iter().find(|x| x.name == name)?.tactic.as_deref()
    }

    /// The goals that have no proof, with what is in scope for them.
    fn goals_left(&mut self, call: Index, open: &[Goal]) -> Result<Box<Error>> {
        let what = self.head_text(call);
        let name = open.iter().find_map(|g| g.name.as_deref()).unwrap_or("name");
        let mut text = match open.len() {
            1 => format!("`{what}` leaves a goal. Prove it below, with `?{name} := …;`"),
            n => format!("`{what}` leaves {n} goals. Prove each of them below by its name, as in `?{name} := …;`"),
        };
        let mut all = String::new();
        for g in open {
            let ty = self.a.stated(self.module, g.left.ty, 0)?;
            let ty = self.format_local(ty, self.ctx.len());
            text += &format!("\n  ?{}: {ty}", g.name.as_deref().unwrap_or("_"));
            all += &ty;
            all.push('\n');
        }
        if open.iter().any(|g| g.name.is_none()) { text += &format!("\nOne without a name is an argument that `{what}` takes: write its proof there"); }
        let ctx = self.format_context(&all);
        if !ctx.is_empty() { text += &format!("\ncontext:\n{ctx}"); }
        Ok(tactics::err(text).at(self.ast[call].span))
    }
}
