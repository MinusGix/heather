//! Defaults live in the module as checked, closed functions of the prefix.
//! This keeps names and de Bruijn indices independent of the caller's AST.
//! For `h: 0 < n := by omega` there is just the name of the tactic, which runs
//! at each call that leaves `h` out.
use super::*;

/// The default of a parameter where it is declared.
#[derive(Clone)]
pub(super) enum Given {
    Value(E),
    Tactic(std::rc::Rc<str>),
}

/// The tactic of a default such as `by omega`.
pub fn default_tactic<'a>(ast: &s::Ast<'a>, value: Index) -> Option<&'a str> {
    let X::By(mut i) = ast[value].kind else { return None };
    if let X::Block(ss, Some(tail)) = &ast[i].kind && ss.is_empty() { i = *tail }
    if let X::Call(h, args) = &ast[i].kind && args.is_empty() { i = *h }
    let X::Path(p) = &ast[i].kind else { return None };
    if let [name] = p.as_slice() { Some(ast[name.kind]) } else { None }
}

#[derive(Clone)]
pub(super) struct DefaultArg {
    pub name: String,
    pub value: Option<k1_arena::ExprId>,
    pub tactic: Option<String>,
}
impl DefaultArg {
    pub fn none(name: &str) -> Self { Self { name: name.into(), value: None, tactic: None } }
}

impl Arena {
    /// What a default is after these arguments, without the function around it
    /// that has checked its type.
    pub(super) fn default_after(&mut self, default: E, before: &[E]) -> Result<E> {
        let value = self.apply(default, before)?;
        self.beta(value)
    }
}

impl Elab<'_, '_> {
    // Force K1 to check even conversions deferred by Refl().
    pub(super) fn close_default(&mut self, ty: E, value: E) -> Result<E> {
        let var = self.a.put(Var(0))?;
        let id = self.a.put(Lam(ty, var))?;
        let mut closed = self.a.put(App(id, value))?;
        for &(_, dom) in self.ctx.iter().rev() {
            closed = self.a.put(Lam(dom, closed))?;
        }
        Ok(closed)
    }

    pub(super) fn header(&mut self, h: &s::Header, mutable: bool) -> Result<Vec<(usize, Given)>> {
        if !mutable && let Some(p) = h.params.iter().find(|p| p.kind.mode == Mode::Mut) {
            return Err(Box::<Error>::from("mut parameters are only supported on fn declarations").at(p.kind.name.span));
        }
        if self.ast.defaults.is_empty() {
            self.parameters(&h.params, 0, mutable)?;
            return Ok(vec![]);
        }
        let mut values = vec![];
        for (i, p) in h.params.iter().enumerate() {
            ensure(!self.ctx.iter().any(|x| x.0 == Some(p.kind.name.kind)), "bad parameter")?;
            if let Ok(j) = self.ast.defaults.binary_search_by_key(&p.kind.ty.0, |x| x.0.0) {
                if self.marked(p.kind.ty).is_some() {
                    return Err(tactics::err("a `&mut` parameter has no default, since the caller lends it a place").at(p.span))
                }
                let ty = self.ty(p.kind.ty, 1)?.0;
                let value = self.ast.defaults[j].1;
                values.push((i, if matches!(self.ast[value].kind, X::By(_)) {
                    Given::Tactic(self.runs_at_calls(value)?)
                } else {
                    let value = self.check(value, ty, 1)?;
                    Given::Value(self.close_default(ty, value)?)
                }));
                ensure(i < 63 && matches!(p.kind.mode, Mode::Explicit | Mode::Mut), "bad default")?;
                self.ctx.push((Some(p.kind.name.kind), ty));
                if self.module.record_info {
                    self.bind_ctx_span(self.ctx.len() - 1, p.kind.name.kind, p.kind.name.span);
                }
                self.declare_sign_of(p.kind.name)?;
            } else {
                self.parameters(std::slice::from_ref(p), 0, mutable)?;
            }
        }
        Ok(values)
    }

    pub(super) fn runs_at_calls(&self, value: Index) -> Result<std::rc::Rc<str>> {
        let name = default_tactic(self.ast, value).filter(|name| !matches!(*name, "defer" | "apply"))
            .ok_or_else(|| tactics::err("this tactic runs at each call that leaves the argument out, so it can't mention anything from here. Write its name alone, as in `by omega`").at(self.ast[value].span))?;
        let m = self.module;
        if !tactics::is_tactic(name) && !m.producers.contains_key(name) && !m.registrations.tactics.contains_key(name) {
            return Err(tactics::err(format!("unknown tactic `{name}`")).at(self.ast[value].span))
        }
        // Whoever calls this can rely on the arithmetic then.
        ensure(m.operations().is_some(), omega::MISSING_ARITHMETIC)?;
        Ok(name.into())
    }
}

impl Module {
    pub(super) fn export_defaults(
        &mut self,
        ast: &s::Ast<'_>,
        h: &s::Header,
        a: &mut Arena,
        values: Vec<(usize, Given)>,
        memo: &mut Vec<Option<k1_arena::ExprId>>,
        univ_params: u16,
    ) -> Result<Vec<DefaultArg>> {
        if values.is_empty() {
            return Ok(vec![]);
        }
        let mut params = h
            .params
            .iter()
            .map(|p| DefaultArg::none(ast[p.kind.name.kind]))
            .collect::<Vec<_>>();
        for (i, value) in values {
            let value = match value {
                Given::Value(value) => value,
                Given::Tactic(name) => { params[i].tactic = Some(name.to_string()); continue }
            };
            let value = a.zonk(value)?;
            let root = a.export(self, value, memo, 0)?;
            ensure(
                self.db.get_mut().def_eq(univ_params, root, root, GAS).map_err(|e| Error::kernel(e, "K1 rejected default"))?,
                "invalid default",
            )?;
            params[i].value = Some(root);
        }
        Ok(params)
    }
}
