//! Calls to the function that is being defined by a measure.
use super::super::*;
use super::NOT_SMALLER;

/// The function being defined by a measure, while its body is elaborated.
#[derive(Clone, Copy)]
pub(in crate) struct Measured<'a> {
    pub header: &'a s::Header,
    /// The measure, in the scope of the parameters.
    pub measure: E,
}

impl Elab<'_, '_> {
    /// Whether this local stands for the function being defined.
    pub(in crate) fn is_callback(&self, sym: SymId, level: usize) -> bool {
        self.measured.is_some_and(|m| m.header.name.kind == sym) && self.facts.contains(&level)
    }

    /// Whether the function being defined has this name, and nothing hides it.
    pub(in crate) fn is_callback_name(&self, sym: SymId) -> bool {
        self.local(sym).is_some_and(|(i, _)| self.is_callback(sym, self.ctx.len() - 1 - i))
    }

    /// Call the function that is being defined, and prove that the measure
    /// goes down. The callback takes every parameter, and then that proof.
    pub(in crate) fn measured_call(&mut self, (mut x, mut ty): (E, E), args: &[s::Node<s::Arg>],
        types: &[s::Node<s::Arg>], explicit: bool, span: Span, d: usize) -> Result<(E, E)>
    {
        let header = self.measured.unwrap().header;
        let name = self.ast[header.name.kind];
        let (types, args) = if explicit { (args, &[][..]) } else { (types, args) };
        let (inputs, trailing) = self.recursive_inputs(header, args)?;
        for (i, (p, input)) in header.params.iter().zip(inputs).enumerate() {
            ty = self.a.whnf(self.module, ty, d)?;
            let Pi(dom, cod) = self.a.get(ty) else { return Err("expected function".into()) };
            let given = types.get(i).map(|t| t.kind.value).or(input);
            let arg = match given {
                Some(arg) => self.argument(arg, (dom, cod.into()), d)?,
                None if p.kind.mode == Mode::Inst => self.defer(dom)?,
                None if p.kind.mode.calling() == Mode::Implicit => self.implicit(dom)?,
                None => return Err(tactics::err(format!("recursive call to `{name}` is missing the argument `{}`",
                    self.ast[p.kind.name.kind])).at(span)),
            };
            x = self.a.put(App(x, arg))?;
            ty = self.a.sub(cod, arg)?;
        }
        ty = self.a.whnf(self.module, ty, d)?;
        let Pi(goal, cod) = self.a.get(ty) else { return Err("expected function".into()) };
        let goal = self.a.zonk(goal)?;
        let proof = self.decrease(goal, d).map_err(|mut e| {
            if !e.is_resource_error() && !e.wants_more() { e.message = format!("{NOT_SMALLER} for `{name}`: {}", e.message); }
            e.at(span)
        })?;
        x = self.a.put(App(x, proof))?;
        ty = self.a.sub(cod, proof)?;
        let trailing: Vec<_> = trailing.into_iter().map(|value| s::Node { span: self.ast[value].span, kind: s::Arg { name: None, value } }).collect();
        self.positional(x, ty, &trailing, &[], d)
    }
}
