//! Expand only resolved class bounds. The rest of elaboration (including
//! recursive calls and publication) sees the ordinary dictionary telescope.
use super::*;
use std::borrow::Cow;

fn header(item: &Item) -> Option<&s::Header> {
    match item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
        | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => Some(h),
        _ => None,
    }
}

fn push(ast: &mut s::Ast<'_>, span: Span, kind: X) -> Index {
    let id = s::ExprId(ast.exprs.len() as u32);
    ast.exprs.push(s::Node { span, kind });
    id
}

/// What an expansion added to the syntax. A file can have many declarations
/// with bounds, so they all share one tree and each one cleans up after itself.
pub(super) struct Expansion {
    exprs: usize,
    symbols: usize,
    params: Vec<(s::DeclId, Vec<s::Node<s::Param>>)>,
}

impl Expansion {
    pub fn undo(self, ast: &mut Cow<'_, s::Ast<'_>>) {
        if self.params.is_empty() { return }
        let ast = ast.to_mut();
        ast.exprs.truncate(self.exprs);
        ast.symbols.truncate(self.symbols);
        for (id, params) in self.params { *params_mut(ast, id) = params; }
    }
}

fn params_mut<'a>(ast: &'a mut s::Ast<'_>, id: s::DeclId) -> &'a mut Vec<s::Node<s::Param>> {
    match &mut ast.decls[id.0 as usize].kind.item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
        | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => &mut h.params,
        _ => unreachable!(),
    }
}

impl Module {
    fn bounds(&self, ast: &s::Ast<'_>, ty: Index) -> Option<Vec<(u32, Index)>> {
        let mut todo = vec![ty];
        let mut bounds = Vec::new();
        while let Some(i) = todo.pop() {
            let (head, arity) = match &ast[i].kind {
                X::Binary(Binary::Add, a, b) => { todo.extend([*b, *a]); continue }
                X::Group(a) => { todo.push(*a); continue }
                X::Generic(f, args, _) | X::Call(f, args) => (*f, args.len() + 1),
                X::Path(_) => (i, 1),
                _ => return None,
            };
            let X::Path(path) = &ast[head].kind else { return None };
            let name = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
            let id = self.call_head(&name, arity, 0)?;
            if !self.families.get(&id)?.class { return None }
            bounds.push((id, i));
        }
        Some(bounds)
    }

    /// The classes that this one needs, as in `class Order<A: Setoid>`. The list
    /// already has what those need in turn.
    fn needs(&self, class: u32) -> Vec<u32> {
        let count = self.modes.get(&class).map_or(0, |ps| ps.iter().filter(|p| p.mode == Mode::Inst).count());
        if count == 0 { return vec![] }
        let db = self.db.borrow();
        let mut out = vec![];
        let mut ty = db.decl_type(class).ok();
        while let Some(node) = ty.and_then(|t| db.view(t)).filter(|n| n.tag == k1_arena::Tag::Pi) {
            let mut parts = node.children();
            let (mut head, rest) = (parts.next(), parts.next());
            // A need is a class of the first parameter.
            while let Some(node) = head.and_then(|t| db.view(t)) && node.tag == k1_arena::Tag::App { head = node.children().next(); }
            if let Some(id) = head.and_then(|t| db.view(t)).filter(|n| n.tag == k1_arena::Tag::Const).map(|n| n.operands[0]) && self.families.get(&id).is_some_and(|f| f.class) { out.push(id); }
            ty = rest;
        }
        out
    }

    /// Whether a class is this one, or extends it.
    fn gives(&self, class: u32, wanted: u32) -> bool {
        let mut todo = vec![class];
        while let Some(id) = todo.pop() {
            if id == wanted { return true }
            todo.extend(self.families.get(&id).into_iter().flat_map(|f| &f.parents));
        }
        false
    }

    /// The bounds in an order where each one comes after what it needs. A need
    /// that no bound gives is a bound too, so `K: Order` has an `≈`.
    fn with_needs(&self, mut bounds: Vec<(u32, Option<Index>)>) -> Vec<(u32, Option<Index>)> {
        let mut out: Vec<(u32, Option<Index>)> = vec![];
        while !bounds.is_empty() {
            let missing = |id: u32| self.needs(id).into_iter().find(|&n| !out.iter().any(|b| self.gives(b.0, n)));
            if let Some(i) = bounds.iter().position(|b| missing(b.0).is_none()) {
                let next = bounds.remove(i);
                out.push(next);
                continue
            }
            // Something else may still give it. If not, or if they need each
            // other, it comes from nowhere else.
            let need = bounds.iter().filter_map(|b| missing(b.0)).find(|&n| !bounds.iter().any(|b| self.gives(b.0, n)));
            match need {
                Some(n) => bounds.insert(0, (n, None)),
                None => out.push(bounds.remove(0)),
            }
        }
        out
    }

    /// Expand the bounds of a declaration. The syntax is copied only if it is
    /// borrowed.
    pub(super) fn expand_bounds(&self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId) -> Expansion {
        let mut done = Expansion { exprs: ast.exprs.len(), symbols: ast.symbols.len(), params: vec![] };
        let members = if let Item::Mutual(ids) = &ast[root].kind.item { ids.clone() } else { vec![root] };
        for id in members { self.expand_header(ast, id, &mut done); }
        done
    }

    fn expand_header(&self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId, done: &mut Expansion) {
        let Some(h) = header(&ast[root].kind.item) else { return };
        let n = h.params.partition_point(|p| p.kind.generic);
        let resolved: Vec<_> = h.params[..n].iter().enumerate().filter_map(|(i, p)| {
            if p.kind.mode != Mode::Annotated { return None }
            Some((i, p.kind.name, self.bounds(ast, p.kind.ty)?))
        }).collect();
        if resolved.is_empty() { return }
        let mut params = h.params.clone();
        let ast = ast.to_mut();
        let mut dictionaries = Vec::new();
        for (i, name, bounds) in resolved {
            params[i].kind.mode = Mode::Implicit;
            params[i].kind.ty = push(ast, name.span, X::InferredSort);
            let value = push(ast, name.span, X::Path(vec![name]));
            for (class, bound) in self.with_needs(bounds.into_iter().map(|(id, i)| (id, Some(i))).collect()) {
                let span = bound.map_or(name.span, |i| ast[i].span);
                let (head, mut args) = if let Some(i) = bound {
                    match &ast[i].kind {
                        X::Generic(f, args, _) | X::Call(f, args) => (*f, args.clone()),
                        _ => (i, Vec::new()),
                    }
                } else { (push(ast, span, X::Known(class)), Vec::new()) };
                args.insert(0, s::Node { span: name.span, kind: s::Arg { name: None, value } });
                let ty = push(ast, span, X::Generic(head, args, false));
                let kind = SymId(ast.symbols.len() as u32);
                ast.symbols.push("$bound");
                dictionaries.push(s::Node { span, kind: s::Param {
                    generic: false, braced: false, mode: Mode::Inst, name: s::Node { span, kind }, ty,
                } });
            }
        }
        params.splice(n..n, dictionaries);
        let written = std::mem::replace(params_mut(ast, root), params);
        done.params.push((root, written));
    }
}

impl Elab<'_, '_> {
    pub(super) fn bound_receiver(&mut self, carrier: E, field: &str) -> Result<Option<(E, E)>> {
        let mut found = None;
        let member = |id: u32, f: &nominal::Family| f.projections.iter().any(|p| p == field)
            || self.module.method(Some(id), &format!("{}::{field}", f.owner)).is_some();
        for &i in &self.locals {
            let lift = (self.ctx.len() - i) as u32;
            let ty = self.a.shift(self.ctx[i].1, lift)?;
            let (Global(id, _), args) = self.a.head_args(ty) else { continue };
            let Some(f) = self.module.families.get(&id) else { continue };
            if !f.class || !matches!(args.first(), Some(a) if self.a.get(*a) == self.a.get(carrier)) { continue }
            let x = self.a.put(Var(lift - 1))?;
            let pair = if member(id, f) { (x, ty) }
                else if let Some(pair) = self.a.inherited(self.module, x, ty, member)? { pair }
                else { continue };
            if found.replace(pair).is_some() {
                return Err(tactics::err(format!("ambiguous dictionary projection `{field}`")));
            }
        }
        Ok(found)
    }
}
