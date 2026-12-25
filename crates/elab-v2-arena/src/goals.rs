//! Goals: what a call leaves out and nothing in scope proves. `apply f(x); p`
//! is for a call that leaves one, and `apply f(x); ?h := p; ?g := q;` proves
//! several by the names that `f` has for them. A value is left too if neither
//! the goal nor a proof says what it is, so `apply Some; n + 1` is `Some(n + 1)`. Where `?h` is written in a term
//! itself, the parser has put the proof there already.
use super::*;
use scope::Unfilled;

/// A proof or a value that a call leaves out.
struct Goal {
    name: Option<String>,
    left: Unfilled,
    proof: bool,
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

    /// The types of what stands below an `apply`, as far as the call says them.
    pub(super) fn types_below(&mut self, apply: Index, names: &[s::StmtId], goal: E, d: usize) -> Result<()> {
        let X::Call(_, args) = &self.ast[apply].kind else { unreachable!() };
        let [call, proofs @ ..] = &args[..] else { return Ok(()) };
        let outer = std::mem::take(&mut self.unfilled);
        let types = self.peeked(|el| {
            let (_, goals) = el.open_goals(call.kind.value, &mut proofs.to_vec(), false, goal, d)?;
            let mut types = vec![];
            for (&id, proof) in names.iter().zip(proofs) {
                let wanted = proof.kind.name.map(|n| el.ast[n.kind]);
                let Some(g) = goals.iter().find(|g| wanted.is_none() || g.name.as_deref() == wanted) else { continue };
                let ty = el.a.zonk(g.left.ty)?;
                let ty = el.a.beta(ty)?;
                if el.a.unsolved(ty)? == 0 { types.push((id, (ty, el.ctx.len()))) }
            }
            Ok(types)
        });
        self.unfilled = outer;
        self.below.extend(types?);
        Ok(())
    }

    fn with_goals(&mut self, call: Index, proofs: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let mut proofs = proofs.to_vec();
        let (x, mut goals) = self.open_goals(call, &mut proofs, true, goal, d)?;
        if goals.is_empty() && proofs.is_empty() { return Ok(x) }
        if goals.is_empty() {
            let what = self.head_text(call);
            return Err(tactics::err(format!("nothing is left to prove after `{what}`. Leave out `apply`, and what follows it")).at(self.ast[call].span))
        }
        if let [body] = &proofs[..] && body.kind.name.is_none() {
            let [goal] = &goals[..] else { return Err(self.goals_left(call, &goals)?) };
            self.goal_by(goal, body.kind.value, d)?;
            return Ok(x)
        }
        for proof in &proofs {
            let name = self.ast[proof.kind.name.unwrap().kind];
            let Some(at) = goals.iter().position(|g| g.name.as_deref() == Some(name)) else {
                let names: Vec<_> = goals.iter().map(|g| format!("`?{}`", g.name.as_deref().unwrap_or("_"))).collect();
                if let Some(value) = self.already(x, name)? {
                    return Err(tactics::err(format!("the goal, or what is in scope, says already that `{name}` is `{value}` here. Leave out `?{name}`")).at(proof.span))
                }
                let rest = if names.is_empty() { "nothing else".to_owned() } else { names.join(" and ") };
                return Err(tactics::err(format!("`{}` leaves no goal `?{name}`. It leaves {rest}", self.head_text(call))).at(proof.span))
            };
            let goal = goals.remove(at);
            self.goal_by(&goal, proof.kind.value, d)?;
        }
        let mut open = vec![];
        for goal in goals {
            let found = self.a.whnf(self.module, goal.left.hole, 0)?;
            if self.a.open_head(found) { open.push(goal) }
        }
        if open.is_empty() { Ok(x) } else { Err(self.goals_left(call, &open)?) }
    }

    /// What `apply` leaves of this call: proofs that aren't found, and values that
    /// nothing says. The values that have a name below come first, since a proof can
    /// be about them. To `give` one takes it off `proofs`.
    fn open_goals(&mut self, call: Index, proofs: &mut Vec<s::Node<s::Arg>>, give: bool, goal: E, d: usize) -> Result<(E, Vec<Goal>)> {
        let x = self.while_waiting(false, |el| el.call_for(call, goal, d))?;
        let mut open = vec![];
        for left in std::mem::take(&mut self.unfilled) { open.push((self.argument_at(x, &left), left)); }
        open.sort_by_key(|g| g.0.unwrap_or(usize::MAX));
        self.unfilled = open.into_iter().map(|g| g.1).collect();
        // What has a proof below is not looked for.
        let named: Vec<_> = proofs.iter().filter_map(|p| Some(self.ast[p.kind.name?.kind])).collect();
        let mut later = vec![];
        for left in std::mem::take(&mut self.unfilled) {
            let name = self.argument_at(x, &left).and_then(|at| self.label(self.a.head_args(x).0, at));
            let Some(name) = name.filter(|n| named.contains(&&**n)) else { self.unfilled.push(left); continue };
            let found = self.a.whnf(self.module, left.hole, 0)?;
            if !give || !self.a.open_head(found) || self.is_statement(&left)? { later.push(left); continue }
            let i = proofs.iter().position(|p| p.kind.name.is_some_and(|n| self.ast[n.kind] == name)).unwrap();
            let value = proofs.remove(i).kind.value;
            self.goal_by(&Goal { name: Some(name), left, proof: false }, value, d)?;
        }
        // The same search as without a body, but what it can't decide is left.
        let rest = self.a.hold_back();
        let found = self.groups().and_then(|groups| groups.iter().try_for_each(|group| match self.fill(group, true) {
            Err(e) if e.wants_more() || !e.is_resource_error() => Err(e),
            _ => Ok(()),
        }));
        self.a.give_back(rest);
        found?;
        self.unfilled.extend(later);
        let mut goals = vec![];
        for left in std::mem::take(&mut self.unfilled) {
            let found = self.a.whnf(self.module, left.hole, 0)?;
            if !self.a.open_head(found) { continue }
            let (at, proof) = (self.argument_at(x, &left), self.is_statement(&left)?);
            let name = at.and_then(|at| self.label(self.a.head_args(x).0, at));
            if !proof && !at.is_some_and(|at| self.is_given(x, at)) { self.unfilled.push(left); continue }
            goals.push(Goal { name, left, proof });
        }
        let named = proofs.iter().any(|p| p.kind.name.is_some());
        // One proof below can say what the values are.
        if !named && goals.iter().any(|g| g.proof) { for g in goals.extract_if(.., |g| !g.proof) { self.unfilled.push(g.left) } }
        Ok((x, goals))
    }

    /// What was found for the argument that the function calls `name`.
    #[cold]
    fn already(&mut self, call: E, name: &str) -> Result<Option<String>> {
        let (head, args) = self.a.head_args(call);
        for (at, &x) in args.iter().enumerate() {
            if self.label(head, at).is_none_or(|n| n != name) { continue }
            let x = self.a.zonk(x)?;
            return Ok((!self.a.open_head(x)).then(|| self.format_local(x, self.ctx.len())))
        }
        Ok(None)
    }

    /// Whether a call writes this argument, and doesn't find it by itself.
    fn is_given(&self, call: E, at: usize) -> bool {
        let Global(id, _) = self.a.head_args(call).0 else { return true };
        self.module.modes.get(&id).and_then(|ps| ps.get(at)).is_none_or(|p| p.mode == s::Mode::Explicit)
    }

    /// The call that `apply` begins with, as a proof of the goal.
    fn call_for(&mut self, call: Index, goal: E, d: usize) -> Result<E> {
        match self.tried(|el| el.theorem_for(call, goal, d))? {
            Err(e) if e.message == "type mismatch" => Ok(self.part_of_call(call, goal, d)?.ok_or(e)?),
            found => found,
        }
    }

    /// A call of a function or a constructor, without its last arguments. How
    /// many are missing is what the goal says: a function can return one.
    fn part_of_call(&mut self, call: Index, goal: E, d: usize) -> Result<Option<E>> {
        for most in 1.. {
            let mut more = false;
            let found = self.tried(|el| {
                let base = (el.late.len(), el.guesses.len());
                let found = el.infer_open(call, d + 1).and_then(|found| {
                    let before = el.a.head_args(found.0).1.len();
                    let (x, ty) = el.fill_rest(call, found, most)?;
                    more = el.a.head_args(x).1.len() == before + most;
                    ensure(more, "type mismatch")?;
                    el.fits_goal(call, (x, ty), goal, d, false)
                });
                el.close(base, found, d)
            })?;
            match found {
                Ok(x) => return Ok(Some(x)),
                Err(e) if e.wants_more() || e.is_resource_error() => return Err(e),
                Err(_) if !more => break,
                Err(_) => {}
            }
        }
        Ok(None)
    }

    fn theorem_for(&mut self, call: Index, goal: E, d: usize) -> Result<E> {
        if self.ends_in_its_own(call)? {
            // Where the call says what `Q` is, this is a call like any other.
            return match self.tried(|el| el.call_alone(call, goal, d))? {
                Err(e) if e.message == "type mismatch" => self.tried(|el| el.check(call, goal, d))?.map_err(|_| e),
                found => found,
            }
        }
        match self.tried(|el| el.check(call, goal, d))? {
            // Without its last arguments, a theorem is a function, and that is
            // what an implication asks for. If it isn't this one, they are goals.
            Err(e) if e.message == "type mismatch" && matches!(self.a.whnf(self.module, goal, d).map(|t| self.a.get(t)), Ok(Pi(..))) =>
                self.tried(|el| el.call_alone(call, goal, d))?.map_err(|_| e),
            found => found,
        }
    }

    /// Whether this theorem ends in `Q(t)` for a `Q` that it takes, as an
    /// induction does.
    fn ends_in_its_own(&mut self, call: Index) -> Result<bool> {
        let mut h = call;
        while let X::Call(f, _) | X::Generic(f, ..) | X::Universes(f, _) | X::Unary(s::Unary::Explicit, f) | X::Group(f) = &self.ast[h].kind { h = *f; }
        let X::Path(path) = &self.ast[h].kind else { return Ok(false) };
        if self.local(path[0].kind).is_some() || self.lets.iter().any(|l| l.0 == Some(path[0].kind)) || self.is_own(path) { return Ok(false) }
        let name = path.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
        let Some(id) = self.module.lookup(&name) else { return Ok(false) };
        self.peeked(|el| {
            let (_, mut ty) = el.global(id, None)?;
            let mut own = 0;
            while let Pi(_, rest) = el.a.get(ty) { (ty, own) = (rest, own + 1); }
            Ok(matches!(el.a.get(ty), App(..)) && matches!(el.a.head_of(ty), Var(i) if i < own))
        })
    }

    /// Read a call without its goal. What it leaves out up to the result that
    /// it declares is open then.
    fn call_alone(&mut self, call: Index, goal: E, d: usize) -> Result<E> {
        let base = (self.late.len(), self.guesses.len());
        let found = self.infer_open(call, d + 1).and_then(|found| {
            let (x, ty) = self.fill_rest(call, found, usize::MAX)?;
            let ty = self.a.beta(ty)?;
            let (head, args) = self.a.head_args(ty);
            if let Meta(m) = head && let own = self.a.hole_scope(m) && args.len() > own {
                let q = self.a.put(head)?;
                let q = self.a.apply(q, &args[..own])?;
                self.claim_about(call, q, &args[own..], goal, d)?;
                return Ok(x)
            }
            self.fits_goal(call, (x, ty), goal, d, false)
        });
        self.close(base, found, d).map_err(|e| e.at(self.ast[call].span))
    }

    /// `Q` for `Q(t, …) = goal`: the goal, for any other values in their place.
    fn claim_about(&mut self, call: Index, q: E, values: &[E], goal: E, d: usize) -> Result<()> {
        if !self.pending.is_empty() { self.resolve_known()?; }
        let goal = self.a.zonk(goal)?;
        let goal = self.a.beta(goal)?;
        let mut ty = self.neutral_type(q, d + 1)?;
        let (mut domains, mut own) = (vec![], vec![]);
        for &t in values {
            let now = self.a.whnf(self.module, ty, d)?;
            let Pi(dom, rest) = self.a.get(now) else { return Err("expected function".into()) };
            let t = self.place_in_goal(call, t, dom, goal, d)?;
            // A type in the goal can need that this is `t`, and nothing else.
            if values.len() == 1 && !matches!(self.a.get(t), Var(_)) && let Some(part) = self.about_old(dom, t, goal)? {
                let [name, t] = [self.head_text(call), self.format_local(t, self.ctx.len())];
                return Err(tactics::err(format!("`{name}` proves something for any value in the place of `{t}`, and `{part}` in the goal is only right for this one")))
            }
            domains.push(dom);
            own.push(t);
            ty = self.a.sub(rest, t)?;
        }
        // The last one first, since it can have the others in it.
        let (n, mut body) = (own.len() as u32, goal);
        for (i, &t) in own.iter().rev().enumerate() {
            let t = self.a.shift(t, i as u32)?;
            body = self.a.abstracted(body, t)?;
        }
        // Now the first is the innermost variable, and should be the outermost.
        for _ in 0..n { body = self.a.put(Lam(E::NAT, body))?; }
        body = self.a.shift(body, n)?;
        let variables = (0..n).map(|i| self.a.put(Var(i))).collect::<Result<Vec<_>>>()?;
        body = self.a.apply(body, &variables)?;
        body = self.a.beta(body)?;
        let mut ty = self.neutral_type(q, d + 1)?;
        let mut binders = vec![];
        for _ in 0..n {
            let now = self.a.whnf(self.module, ty, d)?;
            let Pi(dom, rest) = self.a.get(now) else { return Err("expected function".into()) };
            binders.push(dom);
            ty = rest;
        }
        for dom in binders.into_iter().rev() { body = self.a.put(Lam(dom, body))?; }
        self.equate(q, body)
    }

    /// Find `t` in the goal, and fill what is open in it. If several places fit,
    /// it is the one that has no other inside: of two loops, the first to run.
    fn place_in_goal(&mut self, call: Index, t: E, ty: E, goal: E, d: usize) -> Result<E> {
        let t = self.a.zonk(t)?;
        if matches!(self.a.get(t), Var(_)) || self.a.unsolved(t)? == 0 && self.a.has_part(t, goal)? { return Ok(t) }
        let fits = self.places_for(t, ty, goal)?;
        let [found] = fits[..] else { return Err(self.no_one_place(call, t, ty, goal, &fits, d)?) };
        self.equate(t, found)?;
        self.a.zonk(found)
    }

    fn places_for(&mut self, t: E, ty: E, goal: E) -> Result<Vec<E>> {
        let open = self.a.open_head(t);
        let mut places = vec![];
        self.a.places(goal, &mut places)?;
        let mut fits: Vec<E> = vec![];
        for x in places {
            if open {
                // Nothing is known of it, so it is a variable of this type.
                let Var(i) = self.a.get(x) else { continue };
                let own = self.a.shift(self.ctx[self.ctx.len() - 1 - i as usize].1, i + 1)?;
                if self.peeked(|el| Ok(el.equate(ty, own).is_err()))? { continue }
            } else {
                // The parts one after the other, from the types on. The two loops
                // of a program aren't unfolded then only to see that they differ.
                let (own, parts) = (self.a.head_args(t).1, self.a.head_args(x).1);
                if !self.same_relation(x, t) || parts.len() != own.len() { continue }
                if self.peeked(|el| Ok(own.iter().zip(&parts).any(|(&a, &b)| el.equate(a, b).is_err())))? { continue }
            }
            let mut known = false;
            for &y in &fits { known |= self.a.alike(x, y)?; }
            if !known { fits.push(x); }
        }
        let mut inner = vec![];
        for &x in &fits {
            let mut last = true;
            for &y in &fits { last &= x == y || !self.a.has_part(y, x)?; }
            if last { inner.push(x); }
        }
        Ok(inner)
    }

    /// The goal says nothing about `t`, or in several ways.
    #[cold]
    fn no_one_place(&mut self, call: Index, t: E, ty: E, goal: E, fits: &[E], d: usize) -> Result<Box<Error>> {
        let (name, depth) = (self.head_text(call), self.ctx.len());
        let about = if self.a.open_head(t) { format!("a `{}`", self.format_local(ty, depth)) } else { format!("`{}`", self.with_blanks(t)?) };
        if !fits.is_empty() {
            let fits: Vec<_> = fits.iter().map(|&x| format!("\n  {}", self.format_local(x, depth))).collect();
            return Ok(tactics::err(format!("`{name}` proves something about {about}, and the goal has several. Say which one it is, with the argument that tells it:{}", fits.concat())))
        }
        let mut text = format!("`{name}` proves something about {about}, and the goal says nothing about that\n  {}", self.format_local(goal, depth));
        text += &self.inside_of(goal, &mut |el, next| el.places_for(t, ty, next).is_ok_and(|fits| !fits.is_empty()), d)?;
        Ok(tactics::err(text))
    }

    /// For a message: which function in the goal has something inside.
    #[cold]
    pub(super) fn inside_of(&mut self, goal: E, has: &mut dyn FnMut(&mut Self, E) -> bool, d: usize) -> Result<String> {
        let (mut places, mut seen) = (vec![], vec![]);
        self.a.places(goal, &mut places)?;
        for x in places {
            let Global(id, _) = self.a.head_of(x) else { continue };
            if seen.contains(&id) || self.own_equation(id).is_none() && !matches!(self.module.definitions.get(id as usize), Some(Some(_))) { continue }
            seen.push(id);
            let Ok(Some(next)) = self.with_body(id, goal, d) else { continue };
            if has(self, next) { return Ok(format!("\nIt is inside of `{0}`, which `rw({0});` opens", self.module.display_name(id).unwrap_or_default())) }
        }
        Ok(String::new())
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
        let mut text = match (open.len(), open.iter().any(|g| g.proof)) {
            (1, true) => format!("`{what}` leaves a goal. Prove it below, with `?{name} := …;`"),
            (n, true) => format!("`{what}` leaves {n} goals. Prove each of them below by its name, as in `?{name} := …;`"),
            (1, false) => format!("`{what}` takes one more value. Give it below, with `?{name} := …;`"),
            (n, false) => format!("`{what}` takes {n} more values. Give each of them below by its name, as in `?{name} := …;`"),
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
