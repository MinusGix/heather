//! Calls to the functions that are being defined by a measure.
use super::super::*;
use super::{By, NOT_SMALLER, group::Group};

/// A previously proved decrease. The trailing locals unused by both the
/// goal and proof may differ between two arms. Keep the whole prefix
/// through the last local used, including all its dependencies.
pub(crate) struct Decrease {
    prefix: Box<[E]>,
    depth: usize,
    goal: E,
    proof: E,
}

/// The function being defined by a measure, or together with others, while its
/// body is elaborated.
#[derive(Clone, Copy)]
pub(in crate) struct Measured<'a> {
    pub header: &'a s::Header,
    /// Any measure, in the scope of the parameters.
    pub measure: Option<E>,
    /// The order of the measure, if it is no number.
    pub by: Option<By>,
    /// The functions that are defined together with it, itself included.
    pub group: Option<&'a Group<'a>>,
}

impl<'a> Measured<'a> {
    /// The header of one of the functions being defined.
    pub fn header_of(&self, which: usize) -> &'a s::Header { self.group.map_or(self.header, |g| g.members[which].header) }

    /// How many arguments the callback takes before the proof.
    pub fn arity(&self) -> usize { if self.group.is_some() { 1 } else { self.header.params.len() } }
}

impl<'a> Elab<'a, '_> {
    /// Whether this local stands for the function being defined.
    pub(in crate) fn is_callback(&self, sym: SymId, level: usize) -> bool {
        self.measured.is_some_and(|m| m.header.name.kind == sym) && self.facts.contains(&level)
    }

    /// The callback, by its index, and its type.
    fn callback(&mut self) -> Result<(E, E)> {
        let (len, own) = (self.ctx.len(), self.measured.ok_or("expected a measure")?.header.name.kind);
        let level = (0..len).rev().find(|&l| self.ctx[l].0 == Some(own) && self.is_callback(own, l)).ok_or("the function being defined is hidden here")?;
        let index = (len - 1 - level) as u32;
        Ok((self.a.put(Var(index))?, self.a.shift(self.ctx[level].1, index + 1)?))
    }

    /// Which of the functions that are being defined by a measure a path means.
    pub(in crate) fn called(&self, path: &[s::Name]) -> Option<usize> {
        let (m, name) = (self.measured?, path.last()?.kind);
        if m.group.is_none() && name != m.header.name.kind { return None }
        // Any other local with this name hides it.
        if path.len() == 1 && (self.lets.iter().any(|l| l.0 == Some(name))
            || self.ctx.iter().enumerate().any(|(level, c)| c.0 == Some(name) && !self.is_callback(name, level))) { return None }
        match m.group {
            None => (path.len() == 1 && self.local(name).is_some() || path.len() > 1 && self.is_own(path)).then_some(0),
            Some(group) => {
                let path = self.spelled(path);
                group.members.iter().position(|g| g.header.name.kind == name && self.module.will_mean(&path, &g.name))
            }
        }
    }

    /// The function being defined that has this full name.
    pub(in crate) fn being_defined(&self, name: &str) -> Option<usize> {
        if let Some(group) = self.measured.and_then(|m| m.group) { return group.members.iter().position(|g| g.name == name) }
        self.naming.filter(|n| self.module.qualified(self.ast[n.0]) == name).map(|_| 0)
    }

    pub(in crate) fn spelled(&self, path: &[s::Name]) -> String {
        path.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::")
    }

    /// Call a function that is being defined, and prove that the measure goes
    /// down. The callback takes every parameter, and then that proof.
    pub(in crate) fn measured_call(&mut self, which: usize, args: &[s::Node<s::Arg>],
        types: &[s::Node<s::Arg>], explicit: bool, span: Span, d: usize) -> Result<(E, E)>
    {
        let m = self.measured.ok_or("expected a measure")?;
        let header = m.header_of(which);
        let name = self.ast[header.name.kind];
        let callback = self.callback()?;
        let (mut x, mut ty) = callback;
        if let Some(group) = m.group { ty = group.members[which].ty }
        let (types, args) = if explicit { (args, &[][..]) } else { (types, args) };
        let (inputs, trailing) = self.recursive_inputs(header, args)?;
        let mut values = Vec::with_capacity(header.params.len());
        for (i, (p, input)) in header.params.iter().zip(inputs).enumerate() {
            if m.group.is_none() { ty = self.a.whnf(self.module, ty, d)?; }
            let Pi(dom, cod) = self.a.get(ty) else { return Err("expected function".into()) };
            let given = types.get(i).map(|t| t.kind.value).or(input);
            let arg = match given {
                Some(arg) => self.argument(arg, (dom, cod.into()), d)?,
                None if p.kind.mode == Mode::Inst => self.defer(dom)?,
                None if p.kind.mode.calling() == Mode::Implicit => self.implicit(dom)?,
                None => return Err(tactics::err(format!("recursive call to `{name}` is missing the argument `{}`",
                    self.ast[p.kind.name.kind])).at(span)),
            };
            values.push(arg);
            ty = self.a.sub(cod, arg)?;
        }
        let failed = |mut e: Box<Error>| {
            if !e.is_resource_error() && !e.wants_more() { e.message = format!("{NOT_SMALLER} for `{name}`: {}", e.message); }
            e.at(span)
        };
        if let Some(group) = m.group {
            x = self.call_member(group, which, (callback, &values), &failed, d)?;
        } else {
            x = self.a.apply(x, &values)?;
            ty = self.a.whnf(self.module, ty, d)?;
            let Pi(goal, cod) = self.a.get(ty) else { return Err("expected function".into()) };
            let goal = self.a.zonk(goal)?;
            let proof = self.call_decreases(goal, m.by, d).map_err(failed)?;
            x = self.a.put(App(x, proof))?;
            ty = self.a.sub(cod, proof)?;
        }
        let trailing: Vec<_> = trailing.into_iter().map(|value| s::Node { span: self.ast[value].span, kind: s::Arg { name: None, value } }).collect();
        self.positional((x, ty), &trailing, &[], None, d)
    }

    fn call_decreases(&mut self, goal: E, by: Option<By>, d: usize) -> Result<E> {
        let about = self.a.about[goal.index()];
        if by.is_some() || about.holes || self.module.explaining { return self.goes_down(goal, by, d) }
        let depth = self.ctx.len();
        if let Some(old) = self.a.decreases.last()
            && depth >= old.depth
            && old.prefix.iter().copied().eq(self.ctx[..old.prefix.len()].iter().map(|&(_, ty)| ty))
        {
            let (prior, proof, shift) = (old.goal, old.proof, (depth - old.depth) as u32);
            let shifted = self.a.shift(prior, shift)?;
            if self.a.same(goal, shifted)? { return self.a.shift(proof, shift) }
        }
        let proof = self.goes_down(goal, by, d)?;
        let used = self.a.about[proof.index()];
        let skip = (used.free | about.free).trailing_zeros().min(63) as usize;
        if !used.holes && skip != 0 {
            let prefix = self.ctx[..depth.saturating_sub(skip)].iter().map(|&(_, ty)| ty).collect();
            self.a.decreases.push(Decrease { prefix, depth, goal, proof });
        }
        Ok(proof)
    }
}

#[test]
fn an_undone_decrease_cannot_refer_to_a_new_term_at_the_same_index() -> Result<()> {
    let mut a = solve::Arena::default();
    a.reset();
    let mark = a.mark();
    let proof = a.put(Var(1))?;
    a.decreases.push(Decrease { prefix: Box::default(), depth: 2, goal: E::NAT, proof });
    a.rollback(mark);
    assert_eq!(a.put(Zero)?, proof);
    assert!(a.decreases.is_empty());
    Ok(())
}
