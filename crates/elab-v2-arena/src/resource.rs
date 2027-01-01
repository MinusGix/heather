//! Surface Option B resource signature metadata (`&mut steady`, `merge(p)`, `unpin`,
//! `forward`, `split(p)`, `pin(t)`) and structural linearity propagation for `linear`
//! `struct` and `inductive` types.
use super::*;
use k1_arena::{ExprId as KE, Tag as KTag};

/// Elaborated Option B parameter resource mode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResourceParamMode {
    /// `&mut steady T` — address-stable mutable borrow permitted while pinned.
    Steady,
    /// `merge(parent) T` — consumes a child handle back into `parent`.
    Merge(String),
    /// `unpin T` — consumes a pin guard and releases its pin.
    Unpin,
    /// `forward T` — consumes a linear resource to return it unchanged (`-> forward(x) T`).
    Forward,
}

/// Elaborated Option B return resource mode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResourceReturnMode {
    /// `-> split(parent) T` — splits a child resource dependent on `parent`.
    Split(String),
    /// `-> pin(target) T` — produces a pin guard pinning `target`.
    Pin(String),
    /// `-> forward(param) T` — returns the obligation forwarded from `param`.
    Forward(String),
}

/// Option B resource annotations declared on a `fn` or `extern fn`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ResourceSig {
    /// Parallel to the declaration's parameter list (`header.params`).
    pub params: Vec<Option<ResourceParamMode>>,
    /// Optional return annotation (`split(p)`, `pin(t)`, `forward(p)`).
    pub ret: Option<ResourceReturnMode>,
}

impl ResourceSig {
    /// Extract Option B resource annotations from a declaration's AST header.
    /// Returns `None` when no resource annotations were written (the common case).
    pub fn of(ast: &s::Ast<'_>, decl: s::DeclId, params: &[s::Node<s::Param>]) -> Option<Self> {
        let mut any = false;
        let pmodes: Vec<_> = params
            .iter()
            .map(|p| {
                let res = ast.param_resource(p.kind.ty)?;
                any = true;
                Some(match res {
                    s::ResourceParam::Steady => ResourceParamMode::Steady,
                    s::ResourceParam::Merge(parent) => ResourceParamMode::Merge(ast[parent.kind].to_owned()),
                    s::ResourceParam::Unpin => ResourceParamMode::Unpin,
                    s::ResourceParam::Forward => ResourceParamMode::Forward,
                })
            })
            .collect();
        let ret = ast.return_resource(decl).map(|r| {
            any = true;
            match r {
                s::ResourceReturn::Split(parent) => ResourceReturnMode::Split(ast[parent.kind].to_owned()),
                s::ResourceReturn::Pin(target) => ResourceReturnMode::Pin(ast[target.kind].to_owned()),
                s::ResourceReturn::Forward(param) => ResourceReturnMode::Forward(ast[param.kind].to_owned()),
            }
        });
        any.then_some(Self { params: pmodes, ret })
    }

    /// Stable byte representation for module interface hashing (`k1-modules`).
    pub fn facts(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend((self.params.len() as u32).to_le_bytes());
        for m in &self.params {
            match m {
                None => out.push(0),
                Some(ResourceParamMode::Steady) => out.push(1),
                Some(ResourceParamMode::Merge(p)) => {
                    out.push(2);
                    out.extend((p.len() as u32).to_le_bytes());
                    out.extend(p.as_bytes());
                }
                Some(ResourceParamMode::Unpin) => out.push(3),
                Some(ResourceParamMode::Forward) => out.push(4),
            }
        }
        match &self.ret {
            None => out.push(0),
            Some(ResourceReturnMode::Split(p)) => {
                out.push(1);
                out.extend((p.len() as u32).to_le_bytes());
                out.extend(p.as_bytes());
            }
            Some(ResourceReturnMode::Pin(t)) => {
                out.push(2);
                out.extend((t.len() as u32).to_le_bytes());
                out.extend(t.as_bytes());
            }
            Some(ResourceReturnMode::Forward(p)) => {
                out.push(3);
                out.extend((p.len() as u32).to_le_bytes());
                out.extend(p.as_bytes());
            }
        }
        out
    }

    /// Validate syntactic/structural well-formedness of Option B signature annotations.
    pub fn validate(ast: &s::Ast<'_>, decl: s::DeclId, h: &s::Header) -> Result<()> {
        let find_param = |target: &str| {
            h.params
                .iter()
                .enumerate()
                .find(|(_, p)| !p.kind.generic && ast[p.kind.name.kind] == target)
        };
        let is_ref_mut = |ty: s::ExprId| {
            ast.syntax.iter().any(|s| matches!(s, s::Surface::BorrowMut(e) if *e == ty))
        };
        for (i, p) in h.params.iter().enumerate() {
            let Some(res) = ast.param_resource(p.kind.ty) else { continue };
            let span = ast[p.kind.ty].span;
            match res {
                s::ResourceParam::Steady => {
                    if !is_ref_mut(p.kind.ty) {
                        return Err(tactics::err("`steady` is only allowed on an `&mut` borrow parameter").at(span));
                    }
                }
                s::ResourceParam::Merge(parent) => {
                    if p.kind.generic || p.kind.mode.calling() != Mode::Explicit || is_ref_mut(p.kind.ty) {
                        return Err(tactics::err("`merge(...)` must be on an explicit by-value parameter").at(span));
                    }
                    let pname = ast[parent.kind];
                    let Some((pi, _)) = find_param(pname) else {
                        return Err(tactics::err(format!("`merge({pname})` names `{pname}`, which is not a parameter of this function")).at(parent.span));
                    };
                    if pi == i {
                        return Err(tactics::err(format!("`merge({pname})` cannot merge a parameter into itself")).at(parent.span));
                    }
                }
                s::ResourceParam::Unpin => {
                    if p.kind.generic || p.kind.mode.calling() != Mode::Explicit || is_ref_mut(p.kind.ty) {
                        return Err(tactics::err("`unpin` must be on an explicit by-value parameter").at(span));
                    }
                }
                s::ResourceParam::Forward => {
                    if p.kind.generic || p.kind.mode.calling() != Mode::Explicit || is_ref_mut(p.kind.ty) {
                        return Err(tactics::err("`forward` must be on an explicit by-value parameter").at(span));
                    }
                }
            }
        }
        if let Some(ret) = ast.return_resource(decl) {
            match ret {
                s::ResourceReturn::Split(parent) => {
                    let pname = ast[parent.kind];
                    if find_param(pname).is_none() {
                        return Err(tactics::err(format!("`split({pname})` names `{pname}`, which is not a parameter of this function")).at(parent.span));
                    }
                }
                s::ResourceReturn::Pin(target) => {
                    let tname = ast[target.kind];
                    if find_param(tname).is_none() {
                        return Err(tactics::err(format!("`pin({tname})` names `{tname}`, which is not a parameter of this function")).at(target.span));
                    }
                }
                s::ResourceReturn::Forward(param) => {
                    let pname = ast[param.kind];
                    let Some((_, p)) = find_param(pname) else {
                        return Err(tactics::err(format!("`forward({pname})` names `{pname}`, which is not a parameter of this function")).at(param.span));
                    };
                    if ast.param_resource(p.kind.ty) != Some(s::ResourceParam::Forward) {
                        return Err(tactics::err(format!("`forward({pname})` requires parameter `{pname}` to be marked `forward`")).at(param.span));
                    }
                }
            }
        }
        Ok(())
    }
}

impl Module {
    /// Look up a declaration's global ID by its module-local name.
    pub fn decl_id(&self, name: &str) -> Option<u32> {
        self.names.get(name)
    }

    /// Option B resource signature declared on `id`, if any.
    pub fn resource_sig(&self, id: u32) -> Option<&ResourceSig> {
        self.resource_sigs.get(&id)
    }

    /// Borrowing (`&mut`) metadata declared on `id`, if any.
    pub fn lends(&self, id: u32) -> Option<&Lends> {
        self.lends.get(&id)
    }

    /// Parameter `(Mode, Option<name>)` metadata stored for `id`, if any.
    pub fn param_info(&self, id: u32) -> Option<Vec<(Mode, Option<String>)>> {
        self.modes.get(&id).map(|ps| {
            ps.iter()
                .map(|p| (p.mode, p.label().map(str::to_owned)))
                .collect()
        })
    }

    /// Whether `id` was explicitly registered as a trusted resource leaf primitive
    /// via `register resource_primitive <fn>;`.
    pub fn is_resource_primitive(&self, id: u32) -> bool {
        self.registrations.resource_primitive.contains(&id)
    }

    /// All declaration IDs registered as trusted resource leaf primitives.
    pub fn resource_primitives(&self) -> &[u32] {
        &self.registrations.resource_primitive
    }

    /// Whether this module (or its imports) declares any `linear` family or Option B `ResourceSig`.
    pub fn has_any_resources(&self) -> bool {
        !self.resource_sigs.is_empty() || self.families.values().any(|f| f.linear)
    }

    /// Whether nominal family `id` was explicitly declared `linear`.
    pub fn is_linear_family(&self, id: u32) -> bool {
        self.families.get(&id).is_some_and(|f| f.linear)
    }

    /// Full canonical names (`module::path::Name`) of every `linear` nominal family in scope.
    pub fn linear_family_names(&self) -> std::collections::BTreeSet<String> {
        self.families
            .iter()
            .filter(|(_, f)| f.linear)
            .map(|(&id, _)| self.global_name(id))
            .collect()
    }

    /// Structural linearity check on a checked kernel type expression `ty`:
    /// returns `true` iff `ty` is a `linear` nominal type or a non-`prop` product/sum/container
    /// containing a linear value in at least one non-`prop` field/constructor payload.
    pub fn has_linear_type(&self, ty: KE) -> bool {
        let db = self.db.borrow();
        let mut visited = heather_k1::hash::HashSet::default();
        self.linear_type_inner(&db, ty, &[], &mut visited, 0, false)
    }

    /// Like [`Self::has_linear_type`], but treats unbound type variables (generic type
    /// parameters such as `<F>`) as potentially linear so polymorphic Option B signatures
    /// validate cleanly while concrete non-linear types (`Nat`, `u64`, `Bool`, ...) are rejected.
    pub fn could_be_linear(&self, ty: KE) -> bool {
        let db = self.db.borrow();
        let mut visited = heather_k1::hash::HashSet::default();
        self.linear_type_inner(&db, ty, &[], &mut visited, 0, true)
    }

    /// Validate that Option B parameter/return annotations (`merge`, `unpin`, `forward`,
    /// `split`, `pin`) refer to linear (or generic) types rather than plain copyable scalars.
    pub(crate) fn validate_resource_types(
        &self,
        ast: &s::Ast<'_>,
        decl: s::DeclId,
        h: &s::Header,
        doms: &[KE],
        raw_ret: KE,
        lends: Option<&Lends>,
    ) -> Result<()> {
        for (i, p) in h.params.iter().enumerate() {
            let Some(res) = ast.param_resource(p.kind.ty) else { continue };
            let Some(&dom) = doms.get(i) else { continue };
            let span = ast[p.kind.ty].span;
            match res {
                s::ResourceParam::Steady => {}
                s::ResourceParam::Merge(parent) => {
                    if !self.could_be_linear(dom) {
                        let pname = ast[parent.kind];
                        return Err(tactics::err(format!(
                            "`merge({pname})` expects a linear parameter type"
                        )).at(span));
                    }
                }
                s::ResourceParam::Unpin => {
                    if !self.could_be_linear(dom) {
                        return Err(tactics::err("`unpin` expects a linear pin-guard parameter type").at(span));
                    }
                }
                s::ResourceParam::Forward => {
                    if !self.could_be_linear(dom) {
                        return Err(tactics::err("`forward` expects a linear parameter type").at(span));
                    }
                }
            }
        }
        if let Some(ret_mode) = ast.return_resource(decl) {
            let answer_ty = match lends {
                Some(l) if !l.answers() => None,
                Some(_) => {
                    let db = self.db.borrow();
                    let mut head = raw_ret;
                    let mut rev_args = Vec::new();
                    while let Some(hn) = db.view(head) && hn.tag == KTag::App {
                        let mut ch = hn.children();
                        let (f, arg) = (ch.next().unwrap(), ch.next().unwrap());
                        rev_args.push(arg);
                        head = f;
                    }
                    rev_args.reverse();
                    rev_args.first().copied().or(Some(raw_ret))
                }
                None => Some(raw_ret),
            };
            let ok = answer_ty.is_some_and(|t| self.could_be_linear(t));
            if !ok {
                let (what, span) = match ret_mode {
                    s::ResourceReturn::Split(p) => (format!("`split({})`", ast[p.kind]), p.span),
                    s::ResourceReturn::Pin(t) => (format!("`pin({})`", ast[t.kind]), t.span),
                    s::ResourceReturn::Forward(p) => (format!("`forward({})`", ast[p.kind]), p.span),
                };
                return Err(tactics::err(format!("{what} expects a linear return type")).at(span));
            }
        }
        Ok(())
    }

    /// Validate Option B parameter/return types from an already-exported declaration ID.
    pub(crate) fn validate_resource_decl(
        &self,
        ast: &s::Ast<'_>,
        decl: s::DeclId,
        h: &s::Header,
        fn_id: u32,
        lends: Option<&Lends>,
    ) -> Result<()> {
        let full_ty = self.db.borrow().decl_type(fn_id).map_err(|_| "missing declaration type")?;
        let mut doms = Vec::with_capacity(h.params.len());
        let mut cur = full_ty;
        {
            let db = self.db.borrow();
            for _ in 0..h.params.len() {
                let Some(n) = db.view(cur) else { break };
                if n.tag != KTag::Pi {
                    break;
                }
                let mut ch = n.children();
                doms.push(ch.next().unwrap());
                cur = ch.next().unwrap();
            }
        }
        self.validate_resource_types(ast, decl, h, &doms, cur, lends)
    }

    fn linear_type_inner(
        &self,
        db: &k1_arena::Arena,
        ty: KE,
        env: &[Option<KE>],
        visited: &mut heather_k1::hash::HashSet<u32>,
        depth: usize,
        allow_vars: bool,
    ) -> bool {
        if depth > 64 {
            return false;
        }
        let Some(node) = db.view(ty) else {
            return false;
        };
        match node.tag {
            KTag::Var => {
                let idx = node.operands[0] as usize;
                if let Some(slot) = env.get(env.len().wrapping_sub(1 + idx)) {
                    return match slot {
                        Some(bound) => self.linear_type_inner(db, *bound, &[], visited, depth + 1, allow_vars),
                        None => allow_vars,
                    };
                }
                allow_vars
            }
            KTag::Sigma => {
                let mut ch = node.children();
                let (a, b) = (ch.next().unwrap(), ch.next().unwrap());
                if self.linear_type_inner(db, a, env, visited, depth + 1, allow_vars) {
                    return true;
                }
                let mut inner = env.to_vec();
                inner.push(None);
                self.linear_type_inner(db, b, &inner, visited, depth + 1, allow_vars)
            }
            KTag::App | KTag::Const => {
                let mut head = ty;
                let mut rev_args = Vec::new();
                while let Some(hn) = db.view(head) && hn.tag == KTag::App {
                    let mut ch = hn.children();
                    let (f, arg) = (ch.next().unwrap(), ch.next().unwrap());
                    rev_args.push(arg);
                    head = f;
                }
                let Some(hn) = db.view(head) else { return false };
                if hn.tag != KTag::Const {
                    return false;
                }
                let id = hn.operands[0];
                let Some(fam) = self.families.get(&id) else {
                    // Transparent type alias (`fn Alias -> LinearT`): unfold once if defined.
                    if let Some(Some(body)) = self.definitions.get(id as usize) {
                        if !visited.insert(id) {
                            return false;
                        }
                        let mut expr = *body;
                        let mut sub = Vec::new();
                        rev_args.reverse();
                        for arg in rev_args {
                            if let Some(en) = db.view(expr) && en.tag == KTag::Lam {
                                let mut ch = en.children();
                                let _dom = ch.next().unwrap();
                                sub.push(Some(arg));
                                expr = ch.next().unwrap();
                            } else {
                                break;
                            }
                        }
                        let res = self.linear_type_inner(db, expr, &sub, visited, depth + 1, allow_vars);
                        visited.remove(&id);
                        return res;
                    }
                    return false;
                };
                if fam.prop {
                    return false;
                }
                if fam.linear {
                    return true;
                }
                if !visited.insert(id) {
                    return false;
                }
                rev_args.reverse();
                let nparams = fam.params.len();
                let mut is_lin = false;
                for ctor_id in fam.constructors() {
                    let Ok(mut cty) = db.decl_type(ctor_id) else { continue };
                    let mut ctor_env = Vec::with_capacity(nparams);
                    for pi in 0..nparams {
                        let Some(cn) = db.view(cty) else { break };
                        if cn.tag != KTag::Pi {
                            break;
                        }
                        let mut ch = cn.children();
                        let _dom = ch.next().unwrap();
                        ctor_env.push(rev_args.get(pi).copied());
                        cty = ch.next().unwrap();
                    }
                    let mut field_idx = 0usize;
                    while let Some(cn) = db.view(cty) && cn.tag == KTag::Pi {
                        let mut ch = cn.children();
                        let (dom, cod) = (ch.next().unwrap(), ch.next().unwrap());
                        let is_prop_field = fam.eta && fam.prop_fields.contains(&field_idx);
                        if !is_prop_field && self.linear_type_inner(db, dom, &ctor_env, visited, depth + 1, allow_vars) {
                            is_lin = true;
                            break;
                        }
                        ctor_env.push(None);
                        cty = cod;
                        field_idx += 1;
                    }
                    if is_lin {
                        break;
                    }
                }
                visited.remove(&id);
                is_lin
            }
            _ => false,
        }
    }
}
