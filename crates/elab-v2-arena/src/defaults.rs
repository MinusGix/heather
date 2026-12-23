//! Defaults live in the module as checked, closed functions of the prefix.
//! This keeps names and de Bruijn indices independent of the caller's AST.
use super::*;

#[derive(Clone)]
pub(super) struct DefaultArg {
    pub name: String,
    pub value: Option<k1_arena::ExprId>,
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

    pub(super) fn header(&mut self, h: &s::Header, mutable: bool) -> Result<Vec<(usize, E)>> {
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
                let value = self.check(self.ast.defaults[j].1, ty, 1)?;
                values.push((i, self.close_default(ty, value)?));
                ensure(i < 63 && matches!(p.kind.mode, Mode::Explicit | Mode::Mut), "bad default")?;
                self.ctx.push((Some(p.kind.name.kind), ty));
            } else {
                self.parameters(std::slice::from_ref(p), 0, mutable)?;
            }
        }
        Ok(values)
    }
}

impl Module {
    pub(super) fn export_defaults(
        &mut self,
        ast: &s::Ast<'_>,
        h: &s::Header,
        a: &mut Arena,
        values: Vec<(usize, E)>,
        memo: &mut Vec<Option<k1_arena::ExprId>>,
        univ_params: u16,
    ) -> Result<Vec<DefaultArg>> {
        if values.is_empty() {
            return Ok(vec![]);
        }
        let mut params = h
            .params
            .iter()
            .map(|p| DefaultArg { name: ast[p.kind.name.kind].into(), value: None })
            .collect::<Vec<_>>();
        for (i, value) in values {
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
