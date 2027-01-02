//! Check-time surface linear resource & Option B checker.
//!
//! Runs immediately after elaboration of every non-`theorem`, non-`spec`,
//! non-`resource_primitive` `fn` whenever the module (or its imports) has any
//! `linear` nominal type or Option B resource annotation (`&mut steady`,
//! `split`, `merge`, `pin`, `unpin`, `forward`).
//!
//! Enforces the same PCM resource discipline as `Native::Resource::Bridge`
//! (exact linear conservation across normal exits, `return`, `?`, `break`,
//! `continue`, `defer`, `if`, `match`, and loops; parent-child `split`/`merge`
//! matching; multi-pin steadiness; no silent discard of linear values;
//! composite struct pack/unpack; and linear container `List<L>`/`RoomVec<L>`
//! absorb/extract) directly on source ASTs with source variable names and
//! multi-span diagnostics (`Error::with_note`).
use super::*;
use heather_k1::hash::HashSet;
use k1_arena::Tag as KTag;
use s::{Pattern, Span, Stmt};

/// Resolved elaboration facts captured during body checking (only allocated when
/// the module uses `linear` types or Option B annotations).
#[derive(Default)]
pub(crate) struct ResourceFacts {
    /// Resolved callee head (`h` in `X::Call(h, args)` or bare `X::Project`/`X::Path`).
    pub(crate) call_heads: Vec<(Index, CallTarget)>,
    /// Elaborated arena type of checked/inferred expressions.
    pub(crate) expr_tys: Vec<(Index, E)>,
    /// Elaborated arena type of local binders (`let`, `for`, `match` pattern vars), keyed by binder span.
    pub(crate) binder_tys: Vec<(Span, E)>,
}

/// Resolution of a call head recorded by `Elab`.
#[derive(Clone, Copy, Debug)]
pub(crate) enum CallTarget {
    /// Resolved global declaration ID (function, method, constructor, class op).
    /// `receiver_slot` is `Some(written_param_idx)` for dot-method calls `recv.m(...)`.
    Global { id: u32, receiver_slot: Option<usize> },
    /// Direct self-recursive call to the function currently being defined.
    SelfCall { receiver_slot: Option<usize> },
    /// Call to the current (or mutual) measured function.
    Measured { receiver_slot: Option<usize> },
}

impl ResourceFacts {
    pub(crate) fn mark(&self) -> (usize, usize, usize) {
        (self.call_heads.len(), self.expr_tys.len(), self.binder_tys.len())
    }

    pub(crate) fn truncate(&mut self, mark: (usize, usize, usize)) {
        self.call_heads.truncate(mark.0);
        self.expr_tys.truncate(mark.1);
        self.binder_tys.truncate(mark.2);
    }
}

impl Elab<'_, '_> {
    pub(crate) fn record_call_head(&mut self, expr: Index, target: CallTarget) {
        if let Some(f) = &mut self.resource_facts {
            f.call_heads.push((expr, target));
        }
    }

    pub(crate) fn record_expr_ty(&mut self, expr: Index, ty: E) {
        if let Some(f) = &mut self.resource_facts {
            f.expr_tys.push((expr, ty));
        }
    }

    pub(crate) fn record_binder_ty(&mut self, span: Span, ty: E) {
        if let Some(f) = &mut self.resource_facts && span.start < span.end {
            f.binder_tys.push((span, ty));
        }
    }
}

/// Entry point called right after `el.all_filled()` / `el.link_universes()` on
/// a non-theorem, non-spec, non-anonymous function body.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_fn(
    ast: &s::Ast<'_>,
    module: &Module,
    a: &mut Arena,
    root: s::DeclId,
    h: &s::Header,
    body: Index,
    param_tys: &[E],
    ret_ty: E,
    lends: Option<&Lends>,
    resource_sig: Option<&ResourceSig>,
    facts: &ResourceFacts,
) -> Result<()> {
    if ast.modifier(root) == Some("spec") {
        return Ok(());
    }
    let fn_name = module.qualified(ast[h.name.kind]).into_owned();
    if is_declared_primitive(ast, module, &fn_name) {
        return Ok(());
    }

    let mut call_map: HashMap<Index, CallTarget> = HashMap::default();
    for &(idx, tgt) in &facts.call_heads {
        call_map.insert(idx, tgt);
    }
    let mut expr_ty_map: HashMap<Index, E> = HashMap::default();
    for &(idx, ty) in &facts.expr_tys {
        expr_ty_map.insert(idx, ty);
    }
    let mut binder_ty_map: HashMap<(u32, u32), E> = HashMap::default();
    for &(sp, ty) in &facts.binder_tys {
        binder_ty_map.insert((sp.start, sp.end), ty);
    }

    let mut checker = Checker {
        ast,
        module,
        a,
        header: h,
        fn_name: &fn_name,
        lends,
        resource_sig,
        call_map,
        expr_ty_map,
        binder_ty_map,
        metas: Vec::new(),
        fn_ret_shape: TypeShape::Plain,
        fn_ret_mode: None,
        param_slots: Vec::new(),
        in_lambda: false,
        in_defer: false,
        defer_stack: Vec::new(),
        loop_frames: Vec::new(),
    };

    checker.init_and_check(body, param_tys, ret_ty)
}

/// Check whether `fn_name` (relative to the current module, e.g. `"SplitDisk::open_read"`)
/// is declared `register resource_primitive ...` anywhere in `ast` (including later in the
/// same file) or already registered on `module`.
fn is_declared_primitive(ast: &s::Ast<'_>, module: &Module, fn_name: &str) -> bool {
    if let Some(id) = module.decl_id(fn_name) && module.is_resource_primitive(id) {
        return true;
    }
    // `k1-modules` elaborates one root at a time by swapping `ast.roots`, while `ast.decls`
    // retains the entire file AST. Scan `ast.decls` and record enclosing namespace prefixes.
    let mut ns_of: HashMap<s::DeclId, String> = HashMap::default();
    fn map_ns(ast: &s::Ast<'_>, id: s::DeclId, prefix: &str, out: &mut HashMap<s::DeclId, String>) {
        match &ast[id].kind.item {
            Item::Namespace(n, inner) => {
                let next = format!("{prefix}{}::", ast[n.kind]);
                for &child in inner {
                    out.insert(child, next.clone());
                    map_ns(ast, child, &next, out);
                }
            }
            Item::Mutual(inner) => {
                for &child in inner {
                    if !prefix.is_empty() {
                        out.insert(child, prefix.to_owned());
                    }
                    map_ns(ast, child, prefix, out);
                }
            }
            _ => {}
        }
    }
    for (idx, decl) in ast.decls.iter().enumerate() {
        let id = s::DeclId(idx as u32);
        if matches!(decl.kind.item, Item::Namespace(..)) && !ns_of.contains_key(&id) {
            map_ns(ast, id, "", &mut ns_of);
        }
    }
    for (idx, decl) in ast.decls.iter().enumerate() {
        if let Item::Register(table, path) = &decl.kind.item
            && ast[table.kind] == "resource_primitive"
        {
            let joined: String = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
            if joined == fn_name {
                return true;
            }
            if let Some(ns) = ns_of.get(&s::DeclId(idx as u32))
                && format!("{ns}{joined}") == fn_name
            {
                return true;
            }
        }
    }
    false
}

// ## Type classification

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SumKind {
    Option,
    Result,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TypeShape {
    Plain,
    Linear {
        label: String,
        family_id: Option<u32>,
        is_container: bool,
        is_leaf_linear: bool,
    },
    OptionLinear {
        inner: Box<TypeShape>,
        label: String,
    },
    ResultLinear {
        inner: Box<TypeShape>,
        label: String,
    },
}

impl TypeShape {
    fn is_plain(&self) -> bool {
        matches!(self, Self::Plain)
    }

    fn label(&self) -> &str {
        match self {
            Self::Plain => "",
            Self::Linear { label, .. }
            | Self::OptionLinear { label, .. }
            | Self::ResultLinear { label, .. } => label,
        }
    }
}

// ## Resource origins, obligations, and abstract state

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SlotId(usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Origin {
    /// A parameter or local variable of the current function.
    Slot(SlotId),
    /// Opaque obligation forwarded from a `forward` parameter.
    Forwarded(usize),
    /// Opaque pin held by an `unpin` parameter.
    OpaquePin(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Ob {
    label: String,
    family_id: Option<u32>,
    deps: Vec<Origin>,
    pins: Vec<Origin>,
    acquired: Span,
    is_container: bool,
    container_empty: bool,
    /// Per-field obligations preserved across local composite struct/tuple pack/unpack.
    fields: Option<Vec<(Option<String>, Ob)>>,
}

impl Ob {
    fn normalize(&mut self) {
        self.deps.sort();
        self.deps.dedup();
        self.pins.sort();
        self.pins.dedup();
    }

    fn same_obligations(&self, other: &Self) -> bool {
        self.deps == other.deps
            && self.pins == other.pins
            && self.is_container == other.is_container
            && self.container_empty == other.container_empty
    }

    fn is_empty_container(&self) -> bool {
        self.is_container && self.container_empty
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum VarState {
    Plain,
    /// `&mut` borrowed parameter (either a plain owner like `&mut StandardDisk` or
    /// a borrowed linear handle like `&mut ReadFile`).
    Borrowed { steady: bool },
    /// Live linear obligation that must be consumed, merged, unpinned, or returned.
    Live(Ob),
    /// `Option<Linear>` or `Result<Linear, Plain>` waiting to be matched or `?`-unwrapped.
    WrappedSum { kind: SumKind, inner: Ob },
    /// Already consumed / closed / moved.
    Consumed { at: Span },
}

impl VarState {
    fn same_for_join(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Plain, Self::Plain) => true,
            (Self::Borrowed { steady: a }, Self::Borrowed { steady: b }) => a == b,
            (Self::Consumed { .. }, Self::Consumed { .. }) => true,
            (Self::Live(a), Self::Live(b)) => a.same_obligations(b),
            (
                Self::WrappedSum { kind: ka, inner: a },
                Self::WrappedSum { kind: kb, inner: b },
            ) => ka == kb && a.same_obligations(b),
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
struct SlotMeta {
    name: String,
    decl_span: Span,
    is_local: bool,
    is_linear_borrow: bool,
    steady_param: bool,
    /// Depth of the lexical scope block (or lambda boundary) where this slot lives.
    lambda_depth: usize,
}

#[derive(Clone, Debug)]
struct State {
    slots: Vec<VarState>,
    /// Lexical scopes mapping source name -> SlotId (innermost last).
    scopes: Vec<Vec<(String, SlotId)>>,
    /// True once this control-flow path has returned/broken/continued.
    diverged: bool,
}

impl State {
    fn lookup(&self, name: &str) -> Option<SlotId> {
        for scope in self.scopes.iter().rev() {
            for (n, id) in scope.iter().rev() {
                if n == name {
                    return Some(*id);
                }
            }
        }
        None
    }

    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind_in_scope(&mut self, name: String, slot: SlotId) {
        if let Some(top) = self.scopes.last_mut() {
            top.push((name, slot));
        }
    }

    fn slot(&self, id: SlotId) -> &VarState {
        &self.slots[id.0]
    }

    fn slot_mut(&mut self, id: SlotId) -> &mut VarState {
        &mut self.slots[id.0]
    }

    /// Find any live slot whose `pins` contains `target`.
    fn find_pin(&self, target: Origin) -> Option<(SlotId, Span)> {
        for (i, st) in self.slots.iter().enumerate() {
            match st {
                VarState::Live(ob) if !ob.is_empty_container() && ob.pins.contains(&target) => {
                    return Some((SlotId(i), ob.acquired));
                }
                VarState::WrappedSum { inner, .. } if inner.pins.contains(&target) => {
                    return Some((SlotId(i), inner.acquired));
                }
                _ => {}
            }
        }
        None
    }

    /// Find any live slot whose `deps` contains `target`.
    fn find_dep(&self, target: Origin) -> Option<(SlotId, Span)> {
        for (i, st) in self.slots.iter().enumerate() {
            match st {
                VarState::Live(ob) if !ob.is_empty_container() && ob.deps.contains(&target) => {
                    return Some((SlotId(i), ob.acquired));
                }
                VarState::WrappedSum { inner, .. } if inner.deps.contains(&target) => {
                    return Some((SlotId(i), inner.acquired));
                }
                _ => {}
            }
        }
        None
    }
}

/// Abstract result of evaluating an expression.
#[derive(Clone, Debug)]
enum ExprVal {
    Plain,
    /// Freshly produced or moved linear value.
    Live(Ob),
    /// `Option<Linear>` or `Result<Linear, Plain>` value (either `Some`/`Ok` or unknown branch).
    WrappedSum { kind: SumKind, inner: Ob },
    /// Specifically `None` or `Err(...)` for a `Option<Linear>`/`Result<Linear, E>` type —
    /// holds NO live linear payload!
    EmptySum,
}

#[derive(Clone, Debug)]
struct LoopFrame {
    defer_base: usize,
    slot_base: usize,
    entry_slots: Vec<VarState>,
    consuming_linear_iter: Option<(String, Span)>,
}

/// Expected return obligation for the function being checked.
#[derive(Clone, Debug)]
enum FnRetMode {
    Plain,
    Split(SlotId),
    Pin(SlotId),
    Forward(usize),
}

struct Checker<'a, 'b> {
    ast: &'a s::Ast<'a>,
    module: &'b Module,
    a: &'b mut Arena,
    header: &'a s::Header,
    fn_name: &'a str,
    lends: Option<&'a Lends>,
    resource_sig: Option<&'a ResourceSig>,
    call_map: HashMap<Index, CallTarget>,
    expr_ty_map: HashMap<Index, E>,
    binder_ty_map: HashMap<(u32, u32), E>,
    metas: Vec<SlotMeta>,
    fn_ret_shape: TypeShape,
    fn_ret_mode: Option<FnRetMode>,
    /// SlotId for each parameter in `header.params` (`None` for generic/implicit/inst params).
    param_slots: Vec<Option<SlotId>>,
    in_lambda: bool,
    in_defer: bool,
    defer_stack: Vec<s::StmtId>,
    loop_frames: Vec<LoopFrame>,
}

impl<'a, 'b> Checker<'a, 'b> {
    fn init_and_check(&mut self, body: Index, param_tys: &[E], ret_ty: E) -> Result<()> {
        let mut st = State {
            slots: Vec::new(),
            scopes: vec![Vec::new()],
            diverged: false,
        };

        // Pre-allocate slots for all parameters so `merge(p)` / `split(p)` / `pin(p)` can resolve them.
        let mut param_shapes = Vec::with_capacity(self.header.params.len());
        let mut param_is_mut_borrow = Vec::with_capacity(self.header.params.len());
        for (i, p) in self.header.params.iter().enumerate() {
            let is_explicit = !p.kind.generic && matches!(p.kind.mode, Mode::Explicit | Mode::Mut);
            let is_borrow = lend::marked(self.ast, p.kind.ty).is_some();
            param_is_mut_borrow.push(is_borrow);
            let pty = param_tys.get(i).copied();
            let shape = match pty {
                Some(t) if is_explicit => self.classify_type(t),
                _ => TypeShape::Plain,
            };
            param_shapes.push(shape);
            if is_explicit {
                let name = self.ast[p.kind.name.kind].to_owned();
                let steady = self
                    .resource_sig
                    .and_then(|s| s.params.get(i))
                    .is_some_and(|m| matches!(m, Some(ResourceParamMode::Steady)));
                let slot = self.alloc_slot(
                    &mut st,
                    SlotMeta {
                        name: name.clone(),
                        decl_span: p.kind.name.span,
                        is_local: false,
                        is_linear_borrow: is_borrow && !param_shapes[i].is_plain(),
                        steady_param: steady,
                        lambda_depth: 0,
                    },
                    VarState::Plain,
                );
                st.bind_in_scope(name, slot);
                self.param_slots.push(Some(slot));
            } else {
                self.param_slots.push(None);
            }
        }

        // Populate initial VarState for each parameter according to its type and Option B mode.
        for (i, p) in self.header.params.iter().enumerate() {
            let Some(slot) = self.param_slots[i] else { continue };
            let is_borrow = param_is_mut_borrow[i];
            let mode = self.resource_sig.and_then(|s| s.params.get(i)).and_then(|m| m.as_ref());
            let shape = &param_shapes[i];
            let span = p.kind.name.span;
            let init = match mode {
                Some(ResourceParamMode::Steady) => VarState::Borrowed { steady: true },
                Some(ResourceParamMode::Merge(parent_name)) => {
                    let parent_slot = self.find_param_slot(parent_name);
                    let mut ob = self.ob_from_shape(shape, span);
                    if let Some(ps) = parent_slot {
                        ob.deps.push(Origin::Slot(ps));
                    }
                    ob.normalize();
                    self.var_state_for_shape(shape, ob)
                }
                Some(ResourceParamMode::Unpin) => {
                    let mut ob = self.ob_from_shape(shape, span);
                    ob.pins.push(Origin::OpaquePin(i));
                    ob.normalize();
                    self.var_state_for_shape(shape, ob)
                }
                Some(ResourceParamMode::Forward) => {
                    let mut ob = self.ob_from_shape(shape, span);
                    ob.deps.push(Origin::Forwarded(i));
                    ob.normalize();
                    self.var_state_for_shape(shape, ob)
                }
                None if is_borrow => VarState::Borrowed { steady: false },
                None => {
                    let ob = self.ob_from_shape(shape, span);
                    self.var_state_for_shape(shape, ob)
                }
            };
            *st.slot_mut(slot) = init;
        }

        // Extract the user-visible answer type (unwrapping `&mut` lending tuple if present).
        self.fn_ret_shape = if self.lends.is_some_and(|l| !l.answers()) {
            TypeShape::Plain
        } else {
            let answer_ty = self.unwrap_lending_return(ret_ty);
            self.classify_type(answer_ty)
        };
        self.fn_ret_mode = match self.resource_sig.and_then(|s| s.ret.as_ref()) {
            None => Some(FnRetMode::Plain),
            Some(ResourceReturnMode::Split(p)) => self.find_param_slot(p).map(FnRetMode::Split),
            Some(ResourceReturnMode::Pin(t)) => self.find_param_slot(t).map(FnRetMode::Pin),
            Some(ResourceReturnMode::Forward(p)) => self.find_param_index(p).map(FnRetMode::Forward),
        };

        // Fast skip: if no parameter is linear/OptionB, return is plain, no linear calls appear,
        // still walk the body (it's tiny and catches locals acquiring linear handles!).
        let val = self.check_expr(body, &mut st)?;
        if !st.diverged {
            let body_span = self.ast[body].span;
            self.check_fn_exit(val, body_span, &mut st)?;
        }
        Ok(())
    }

    fn alloc_slot(&mut self, st: &mut State, meta: SlotMeta, init: VarState) -> SlotId {
        let id = SlotId(self.metas.len());
        self.metas.push(meta);
        if st.slots.len() < id.0 {
            st.slots.resize(id.0, VarState::Plain);
        }
        st.slots.push(init);
        id
    }

    fn find_param_slot(&self, name: &str) -> Option<SlotId> {
        self.header
            .params
            .iter()
            .enumerate()
            .find_map(|(i, p)| (self.ast[p.kind.name.kind] == name).then(|| self.param_slots[i]).flatten())
    }

    fn find_param_index(&self, name: &str) -> Option<usize> {
        self.header
            .params
            .iter()
            .position(|p| !p.kind.generic && self.ast[p.kind.name.kind] == name)
    }

    fn origin_name(&self, origin: Origin) -> String {
        match origin {
            Origin::Slot(id) => self.metas[id.0].name.clone(),
            Origin::Forwarded(i) => self
                .header
                .params
                .get(i)
                .map(|p| self.ast[p.kind.name.kind].to_owned())
                .unwrap_or_else(|| format!("param#{i}")),
            Origin::OpaquePin(i) => format!(
                "pin({})",
                self.header
                    .params
                    .get(i)
                    .map(|p| self.ast[p.kind.name.kind])
                    .unwrap_or("?")
            ),
        }
    }

    fn unwrap_lending_return(&mut self, ret_ty: E) -> E {
        let Some(lends) = self.lends else { return ret_ty };
        if !lends.answers() {
            return ret_ty;
        }
        let Ok(z) = self.a.zonk(ret_ty) else { return ret_ty };
        let Ok(w) = self.a.whnf(self.module, z, 0) else { return z };
        let (head, args) = self.a.head_args(w);
        if let Global(id, _) = head {
            let gname = self.module.global_name(id);
            if (gname.ends_with("::Pair") || gname == "Pair")
                && let Some(&first) = args.first()
            {
                return first;
            }
        }
        if let Sigma(first, _) = self.a.get(w) {
            return first;
        }
        ret_ty
    }

    fn ob_from_shape(&self, shape: &TypeShape, span: Span) -> Ob {
        match shape {
            TypeShape::Plain => Ob {
                label: String::new(),
                family_id: None,
                deps: Vec::new(),
                pins: Vec::new(),
                acquired: span,
                is_container: false,
                container_empty: false,
                fields: None,
            },
            TypeShape::Linear { label, family_id, is_container, .. } => Ob {
                label: label.clone(),
                family_id: *family_id,
                deps: Vec::new(),
                pins: Vec::new(),
                acquired: span,
                is_container: *is_container,
                container_empty: false,
                fields: None,
            },
            TypeShape::OptionLinear { inner, .. } | TypeShape::ResultLinear { inner, .. } => {
                self.ob_from_shape(inner, span)
            }
        }
    }

    fn var_state_for_shape(&self, shape: &TypeShape, ob: Ob) -> VarState {
        match shape {
            TypeShape::Plain => VarState::Plain,
            TypeShape::Linear { .. } => VarState::Live(ob),
            TypeShape::OptionLinear { .. } => VarState::WrappedSum { kind: SumKind::Option, inner: ob },
            TypeShape::ResultLinear { .. } => VarState::WrappedSum { kind: SumKind::Result, inner: ob },
        }
    }

    fn expr_val_for_shape(&self, shape: &TypeShape, ob: Ob) -> ExprVal {
        match shape {
            TypeShape::Plain => ExprVal::Plain,
            TypeShape::Linear { .. } => ExprVal::Live(ob),
            TypeShape::OptionLinear { .. } => ExprVal::WrappedSum { kind: SumKind::Option, inner: ob },
            TypeShape::ResultLinear { .. } => ExprVal::WrappedSum { kind: SumKind::Result, inner: ob },
        }
    }

    // ## Type classifier on `solve::Arena`

    fn classify_type(&mut self, ty: E) -> TypeShape {
        let mut visited = HashSet::default();
        self.classify_type_inner(ty, &mut visited, 0)
    }

    fn classify_type_inner(&mut self, mut ty: E, visited: &mut HashSet<u32>, depth: usize) -> TypeShape {
        if depth > 24 {
            return TypeShape::Plain;
        }
        if let Ok(z) = self.a.zonk(ty) {
            ty = z;
        }
        if let Ok(w) = self.a.whnf(self.module, ty, 0) {
            ty = w;
        }
        // Unwrap `Pair::Named(names, T)` or similar transparent wrappers.
        for _ in 0..8 {
            let (head, args) = self.a.head_args(ty);
            if let Global(id, _) = head {
                if self.module.families.contains_key(&id) {
                    break;
                }
                let gname = self.module.global_name(id);
                if gname.ends_with("::Named") && args.len() == 2 {
                    ty = args[1];
                    continue;
                }
                if let Ok(next) = self.a.unfold(self.module, ty) && next != ty {
                    ty = next;
                    continue;
                }
            }
            break;
        }
        match self.a.get(ty) {
            Sigma(a, b) => {
                let sa = self.classify_type_inner(a, visited, depth + 1);
                let sb = self.classify_type_inner(b, visited, depth + 1);
                if !sa.is_plain() || !sb.is_plain() {
                    TypeShape::Linear {
                        label: "Pair".into(),
                        family_id: None,
                        is_container: false,
                        is_leaf_linear: false,
                    }
                } else {
                    TypeShape::Plain
                }
            }
            _ => {
                let (head, args) = self.a.head_args(ty);
                let Global(id, _) = head else { return TypeShape::Plain };
                let Some(fam) = self.module.families.get(&id) else {
                    return TypeShape::Plain;
                };
                if fam.prop {
                    return TypeShape::Plain;
                }
                let gname = self.module.global_name(id);
                let short = short_name(&gname);
                if fam.linear {
                    let has_lin_field = self.family_has_linear_field(id, &args, visited, depth + 1);
                    return TypeShape::Linear {
                        label: short.to_owned(),
                        family_id: Some(id),
                        is_container: false,
                        is_leaf_linear: !has_lin_field,
                    };
                }
                // Recognize `Option<L>`, `Result<L, E>`, `List<L>`, `RoomVec<L>`, `Pair<A, B>`.
                if (gname == "std::core::option::Option" || short == "Option") && args.len() == 1 {
                    let inner = self.classify_type_inner(args[0], visited, depth + 1);
                    if !inner.is_plain() {
                        let label = format!("Option<{}>", inner.label());
                        return TypeShape::OptionLinear { inner: Box::new(inner), label };
                    }
                    return TypeShape::Plain;
                }
                if (gname == "std::core::result::Result" || short == "Result") && args.len() == 2 {
                    let ok_s = self.classify_type_inner(args[0], visited, depth + 1);
                    let err_s = self.classify_type_inner(args[1], visited, depth + 1);
                    if !ok_s.is_plain() && err_s.is_plain() {
                        let label = format!("Result<{}, _>", ok_s.label());
                        return TypeShape::ResultLinear { inner: Box::new(ok_s), label };
                    }
                    if !ok_s.is_plain() || !err_s.is_plain() {
                        return TypeShape::Linear {
                            label: "Result".into(),
                            family_id: Some(id),
                            is_container: false,
                            is_leaf_linear: false,
                        };
                    }
                    return TypeShape::Plain;
                }
                if (gname == "std::data::list::core::List"
                    || gname == "std::memory::vec::room::RoomVec"
                    || short == "List"
                    || short == "RoomVec")
                    && !args.is_empty()
                {
                    let inner = self.classify_type_inner(args[0], visited, depth + 1);
                    if !inner.is_plain() {
                        return TypeShape::Linear {
                            label: format!("{short}<{}>", inner.label()),
                            family_id: Some(id),
                            is_container: true,
                            is_leaf_linear: false,
                        };
                    }
                    return TypeShape::Plain;
                }
                if (gname == "std::core::pair::Pair" || short == "Pair") && args.len() == 2 {
                    let sa = self.classify_type_inner(args[0], visited, depth + 1);
                    let sb = self.classify_type_inner(args[1], visited, depth + 1);
                    if !sa.is_plain() || !sb.is_plain() {
                        return TypeShape::Linear {
                            label: "Pair".into(),
                            family_id: Some(id),
                            is_container: false,
                            is_leaf_linear: false,
                        };
                    }
                    return TypeShape::Plain;
                }
                // Any other nominal struct/inductive: linear iff it contains a non-prop linear field.
                if !visited.insert(id) {
                    return TypeShape::Plain;
                }
                let has_lin = self.family_has_linear_field(id, &args, visited, depth + 1);
                visited.remove(&id);
                if has_lin {
                    TypeShape::Linear {
                        label: short.to_owned(),
                        family_id: Some(id),
                        is_container: false,
                        is_leaf_linear: false,
                    }
                } else {
                    TypeShape::Plain
                }
            }
        }
    }

    fn family_has_linear_field(
        &mut self,
        fam_id: u32,
        type_args: &[E],
        visited: &mut HashSet<u32>,
        depth: usize,
    ) -> bool {
        if depth > 24 {
            return false;
        }
        let Some(fam) = self.module.families.get(&fam_id) else {
            return false;
        };
        let nparams = fam.params.len();
        let eta = fam.eta;
        let prop_fields = fam.prop_fields.clone();
        let ctors: Vec<u32> = fam.constructors().collect();
        let arg_shapes: Vec<TypeShape> = type_args
            .iter()
            .map(|&a| self.classify_type_inner(a, visited, depth + 1))
            .collect();

        let db = self.module.db.borrow();
        for ctor_id in ctors {
            let Ok(mut cty) = db.decl_type(ctor_id) else { continue };
            let mut param_lin = Vec::with_capacity(nparams);
            for pi in 0..nparams {
                let Some(cn) = db.view(cty) else { break };
                if cn.tag != KTag::Pi {
                    break;
                }
                let mut ch = cn.children();
                let _dom = ch.next().unwrap();
                param_lin.push(arg_shapes.get(pi).is_some_and(|s| !s.is_plain()));
                cty = ch.next().unwrap();
            }
            let mut field_idx = 0usize;
            while let Some(cn) = db.view(cty) && cn.tag == KTag::Pi {
                let mut ch = cn.children();
                let (dom, cod) = (ch.next().unwrap(), ch.next().unwrap());
                let is_prop_field = eta && prop_fields.contains(&field_idx);
                if !is_prop_field && self.kexpr_is_linear(&db, dom, &param_lin, visited, depth + 1) {
                    return true;
                }
                param_lin.push(false);
                cty = cod;
                field_idx += 1;
            }
        }
        false
    }

    fn kexpr_is_linear(
        &self,
        db: &k1_arena::Arena,
        ty: k1_arena::ExprId,
        env_lin: &[bool],
        visited: &mut HashSet<u32>,
        depth: usize,
    ) -> bool {
        if depth > 24 {
            return false;
        }
        let Some(node) = db.view(ty) else { return false };
        match node.tag {
            KTag::Var => {
                let idx = node.operands[0] as usize;
                env_lin
                    .get(env_lin.len().wrapping_sub(1 + idx))
                    .copied()
                    .unwrap_or(false)
            }
            KTag::Sigma => {
                let mut ch = node.children();
                let (a, b) = (ch.next().unwrap(), ch.next().unwrap());
                if self.kexpr_is_linear(db, a, env_lin, visited, depth + 1) {
                    return true;
                }
                let mut inner = env_lin.to_vec();
                inner.push(false);
                self.kexpr_is_linear(db, b, &inner, visited, depth + 1)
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
                let Some(fam) = self.module.families.get(&id) else {
                    return false;
                };
                if fam.prop {
                    return false;
                }
                if fam.linear {
                    return true;
                }
                rev_args.reverse();
                // Check if any type argument is linear and used in a non-prop field.
                if !visited.insert(id) {
                    return false;
                }
                let arg_lin: Vec<bool> = rev_args
                    .iter()
                    .map(|&a| self.kexpr_is_linear(db, a, env_lin, visited, depth + 1))
                    .collect();
                let mut found = false;
                for ctor_id in fam.constructors() {
                    let Ok(mut cty) = db.decl_type(ctor_id) else { continue };
                    let mut cenv = Vec::with_capacity(fam.params.len());
                    for pi in 0..fam.params.len() {
                        let Some(cn) = db.view(cty) else { break };
                        if cn.tag != KTag::Pi {
                            break;
                        }
                        cenv.push(arg_lin.get(pi).copied().unwrap_or(false));
                        cty = cn.children().nth(1).unwrap();
                    }
                    let mut fi = 0usize;
                    while let Some(cn) = db.view(cty) && cn.tag == KTag::Pi {
                        let mut ch = cn.children();
                        let (dom, cod) = (ch.next().unwrap(), ch.next().unwrap());
                        let is_prop_field = fam.eta && fam.prop_fields.contains(&fi);
                        if !is_prop_field && self.kexpr_is_linear(db, dom, &cenv, visited, depth + 1) {
                            found = true;
                            break;
                        }
                        cenv.push(false);
                        cty = cod;
                        fi += 1;
                    }
                    if found {
                        break;
                    }
                }
                visited.remove(&id);
                found
            }
            _ => false,
        }
    }

    fn expr_shape(&mut self, i: Index) -> TypeShape {
        match self.expr_ty_map.get(&i).copied() {
            Some(ty) => self.classify_type(ty),
            None => TypeShape::Plain,
        }
    }

    /// Surface return shape of a call expression, unwrapping `&mut` lending tuples (`Lends`)
    /// so calls like `files.push(&mut disk, f)` (returning `Unit`) classify as `Plain` and
    /// `files.pop()` classifies as `Option<ReadFile>` instead of `Pair<Option<ReadFile>, ...>`.
    fn call_ret_shape(&mut self, call_expr: Index, lends: Option<&Lends>) -> TypeShape {
        let Some(ty) = self.expr_ty_map.get(&call_expr).copied() else {
            return TypeShape::Plain;
        };
        let Some(l) = lends else {
            return self.classify_type(ty);
        };
        if !l.answers() {
            return TypeShape::Plain;
        }
        let Ok(z) = self.a.zonk(ty) else { return self.classify_type(ty) };
        let Ok(w) = self.a.whnf(self.module, z, 0) else { return self.classify_type(z) };
        let (head, args) = self.a.head_args(w);
        if let Global(id, _) = head {
            let gname = self.module.global_name(id);
            if (gname.ends_with("::Pair") || gname == "Pair")
                && let Some(&first) = args.first()
            {
                return self.classify_type(first);
            }
        }
        if let Sigma(first, _) = self.a.get(w) {
            return self.classify_type(first);
        }
        self.classify_type(w)
    }

    fn binder_shape(&mut self, span: Span) -> TypeShape {
        match self.binder_ty_map.get(&(span.start, span.end)).copied() {
            Some(ty) => self.classify_type(ty),
            None => TypeShape::Plain,
        }
    }

    // ## Checking blocks & statements

    fn check_block(&mut self, ss: &[s::StmtId], tail: Option<Index>, block_span: Span, st: &mut State) -> Result<ExprVal> {
        let defer_base = self.defer_stack.len();
        let slot_base = self.metas.len();
        st.push_scope();

        let res = (|| -> Result<ExprVal> {
            for &sid in ss {
                if st.diverged {
                    break;
                }
                self.check_stmt(sid, st)?;
            }
            if st.diverged {
                return Ok(ExprVal::Plain);
            }
            let val = match tail {
                Some(t) => self.check_expr(t, st)?,
                None => ExprVal::Plain,
            };
            if !st.diverged {
                self.run_defers_from(defer_base, st)?;
                if !st.diverged {
                    let exit_span = Span {
                        start: block_span.end.saturating_sub(1),
                        end: block_span.end,
                    };
                    self.check_scope_leaks(slot_base, exit_span, "leaving this block", st)?;
                }
            }
            Ok(val)
        })();

        self.defer_stack.truncate(defer_base);
        st.pop_scope();
        res
    }

    fn check_stmt(&mut self, sid: s::StmtId, st: &mut State) -> Result<()> {
        let stmt_span = self.ast[sid].span;
        match self.ast[sid].kind {
            Stmt::Bind { binding, name, value, .. } => {
                if binding == s::Binding::Have {
                    // `have` binds a proof/proposition; never a runtime linear resource.
                    return Ok(());
                }
                let val = self.check_expr(value, st)?;
                if st.diverged {
                    return Ok(());
                }
                let vname = self.ast[name.kind];
                if vname == "_" {
                    self.refuse_discard(&val, name.span, self.ast[value].span)?;
                    return Ok(());
                }
                let bshape = self.binder_shape(name.span);
                let var_st = self.expr_val_to_var_state(val, &bshape, name.span);
                let slot = self.alloc_slot(
                    st,
                    SlotMeta {
                        name: vname.to_owned(),
                        decl_span: name.span,
                        is_local: true,
                        is_linear_borrow: false,
                        steady_param: false,
                        lambda_depth: usize::from(self.in_lambda),
                    },
                    var_st,
                );
                st.bind_in_scope(vname.to_owned(), slot);
                Ok(())
            }
            Stmt::Assign(lhs, rhs) => {
                // Evaluate RHS first so `files := [f, ..files]` consumes `files` before overwriting it!
                let rhs_val = self.check_expr(rhs, st)?;
                if st.diverged {
                    return Ok(());
                }
                let rhs_span = self.ast[rhs].span;
                self.check_assign(lhs, rhs_val, stmt_span, rhs_span, st)
            }
            Stmt::Return(expr) => {
                let val = match expr {
                    Some(e) => self.check_expr(e, st)?,
                    None => ExprVal::Plain,
                };
                if !st.diverged {
                    let mut exit_st = st.clone();
                    self.run_defers_from(0, &mut exit_st)?;
                    let sp = expr.map_or(stmt_span, |e| self.ast[e].span);
                    self.check_fn_exit(val, sp, &mut exit_st)?;
                    st.diverged = true;
                }
                Ok(())
            }
            Stmt::Defer(inner) => {
                self.defer_stack.push(inner);
                Ok(())
            }
            Stmt::Eval(i) => {
                if let Some(way) = is_loop_jump(self.ast, i) {
                    return self.check_loop_jump(way, self.ast[i].span, st);
                }
                let val = self.check_expr(i, st)?;
                if !st.diverged {
                    self.refuse_discard(&val, self.ast[i].span, self.ast[i].span)?;
                }
                Ok(())
            }
            Stmt::While(cond, body) => {
                let cval = self.check_expr(cond, st)?;
                self.refuse_discard(&cval, self.ast[cond].span, self.ast[cond].span)?;
                if st.diverged {
                    return Ok(());
                }
                self.check_loop_body(None, None, body, stmt_span, st)
            }
            Stmt::For { iter, capture, body } => {
                if let Some(src) = lend::marked(self.ast, iter) {
                    // `for x in &mut src` borrows `src` mutably (non-steady).
                    self.check_mut_place(src, false, self.ast[iter].span, st)?;
                    let bshape = self.binder_shape(capture.span);
                    let ob = self.ob_from_shape(&bshape, capture.span);
                    let cap_st = self.var_state_for_shape(&bshape, ob);
                    return self.check_loop_body(Some((capture, cap_st)), None, body, stmt_span, st);
                }
                let iter_val = self.check_expr(iter, st)?;
                if st.diverged {
                    return Ok(());
                }
                match iter_val {
                    ExprVal::Live(ob) if ob.is_empty_container() => {
                        // Iterating over a statically-empty linear collection executes 0 iterations!
                        Ok(())
                    }
                    ExprVal::Live(ob) if ob.is_container => {
                        let bshape = self.binder_shape(capture.span);
                        let elem_ob = Ob {
                            label: if !bshape.is_plain() {
                                bshape.label().to_owned()
                            } else {
                                ob.label.clone()
                            },
                            family_id: match bshape {
                                TypeShape::Linear { family_id, .. } => family_id,
                                _ => None,
                            },
                            deps: ob.deps,
                            pins: ob.pins,
                            acquired: capture.span,
                            is_container: false,
                            container_empty: false,
                            fields: None,
                        };
                        let iter_label = self.place_root_name(iter).unwrap_or_else(|| ob.label.clone());
                        self.check_loop_body(
                            Some((capture, VarState::Live(elem_ob))),
                            Some((iter_label, self.ast[iter].span)),
                            body,
                            stmt_span,
                            st,
                        )
                    }
                    other => {
                        self.refuse_discard(&other, self.ast[iter].span, self.ast[iter].span)?;
                        let bshape = self.binder_shape(capture.span);
                        let cap_st = if bshape.is_plain() {
                            VarState::Plain
                        } else {
                            let ob = self.ob_from_shape(&bshape, capture.span);
                            self.var_state_for_shape(&bshape, ob)
                        };
                        self.check_loop_body(Some((capture, cap_st)), None, body, stmt_span, st)
                    }
                }
            }
        }
    }

    fn check_loop_body(
        &mut self,
        capture: Option<(s::Name, VarState)>,
        consuming_linear_iter: Option<(String, Span)>,
        body: Index,
        loop_span: Span,
        st: &mut State,
    ) -> Result<()> {
        // Up to 2 iterations to widen `Container(Empty)` -> `Container(NonEmpty(D))`.
        for pass in 0..2 {
            let entry_slots = st.slots.clone();
            let slot_base = self.metas.len();
            let defer_base = self.defer_stack.len();
            let mut iter_st = st.clone();
            iter_st.push_scope();
            if let Some((cap, cap_state)) = &capture {
                let cname = self.ast[cap.kind];
                if cname != "_" {
                    let slot = self.alloc_slot(
                        &mut iter_st,
                        SlotMeta {
                            name: cname.to_owned(),
                            decl_span: cap.span,
                            is_local: true,
                            is_linear_borrow: false,
                            steady_param: false,
                            lambda_depth: usize::from(self.in_lambda),
                        },
                        cap_state.clone(),
                    );
                    iter_st.bind_in_scope(cname.to_owned(), slot);
                }
            }
            self.loop_frames.push(LoopFrame {
                defer_base,
                slot_base,
                entry_slots: entry_slots.clone(),
                consuming_linear_iter: consuming_linear_iter.clone(),
            });
            let body_res = self.check_expr(body, &mut iter_st);
            self.loop_frames.pop();
            self.defer_stack.truncate(defer_base);
            let body_val = body_res?;
            if !iter_st.diverged {
                self.refuse_discard(&body_val, self.ast[body].span, self.ast[body].span)?;
                self.check_scope_leaks(slot_base, self.ast[body].span, "at the end of a loop iteration", &iter_st)?;
            }
            iter_st.pop_scope();

            // Check outer slots against `entry_slots`, allowing 1-step container widening on pass 0.
            let mut widened = false;
            if !iter_st.diverged {
                for (i, before) in entry_slots.iter().enumerate() {
                    let after = &iter_st.slots[i];
                    if before.same_for_join(after) {
                        continue;
                    }
                    if pass == 0
                        && let VarState::Live(ob_b) = before
                        && let VarState::Live(ob_a) = after
                        && ob_b.is_empty_container()
                        && ob_a.is_container
                        && !ob_a.container_empty
                    {
                        st.slots[i] = after.clone();
                        widened = true;
                        continue;
                    }
                    let meta = &self.metas[i];
                    let mut err = tactics::err(format!(
                        "linear resource `{}` changes state across loop iterations ({} before loop, {} after iteration)\n  help: keep `{}` in the same linear state at the start and end of every iteration",
                        meta.name,
                        describe_state(before),
                        describe_state(after),
                        meta.name,
                    ))
                    .at(loop_span);
                    err = err.with_note(meta.decl_span, format!("`{}` was declared here", meta.name));
                    return Err(err);
                }
            }
            if !widened {
                break;
            }
        }
        Ok(())
    }

    fn check_loop_jump(&mut self, way: &str, span: Span, st: &mut State) -> Result<()> {
        let Some(frame) = self.loop_frames.last().cloned() else {
            st.diverged = true;
            return Ok(());
        };
        if way == "break" && let Some((iter_name, iter_span)) = &frame.consuming_linear_iter {
            return Err(tactics::err(format!(
                "cannot `break` early out of a `for` loop consuming linear collection `{iter_name}` without leaking remaining elements"
            ))
            .at(span)
            .with_note(*iter_span, format!("`{iter_name}` is consumed by this loop")));
        }
        let mut jump_st = st.clone();
        self.run_defers_from(frame.defer_base, &mut jump_st)?;
        self.check_scope_leaks(frame.slot_base, span, &format!("before `{way}`"), &jump_st)?;
        for (i, before) in frame.entry_slots.iter().enumerate() {
            let after = &jump_st.slots[i];
            if !before.same_for_join(after) {
                // Allow container widening (Empty -> NonEmpty) on `break` / `continue` too.
                if let (VarState::Live(ob_b), VarState::Live(ob_a)) = (before, after)
                    && ob_b.is_empty_container()
                    && ob_a.is_container
                    && !ob_a.container_empty
                {
                    continue;
                }
                let meta = &self.metas[i];
                return Err(tactics::err(format!(
                    "linear resource `{}` disagrees with loop-entry state at `{way}` ({} at loop entry, {} here)",
                    meta.name,
                    describe_state(before),
                    describe_state(after),
                ))
                .at(span)
                .with_note(meta.decl_span, format!("`{}` was declared here", meta.name)));
            }
        }
        st.diverged = true;
        Ok(())
    }

    fn run_defers_from(&mut self, from: usize, st: &mut State) -> Result<()> {
        if self.defer_stack.len() <= from {
            return Ok(());
        }
        let to_run: Vec<s::StmtId> = self.defer_stack[from..].iter().rev().copied().collect();
        let saved_defers = std::mem::take(&mut self.defer_stack);
        let prev_in_defer = std::mem::replace(&mut self.in_defer, true);
        let res = (|| -> Result<()> {
            for sid in to_run {
                if st.diverged {
                    break;
                }
                self.check_stmt(sid, st)?;
            }
            Ok(())
        })();
        self.in_defer = prev_in_defer;
        self.defer_stack = saved_defers;
        res
    }

    // ## Checking expressions

    fn check_expr(&mut self, i: Index, st: &mut State) -> Result<ExprVal> {
        let span = self.ast[i].span;
        match &self.ast[i].kind {
            X::Group(inner) => self.check_expr(*inner, st),
            X::Block(ss, tail) => self.check_block(ss, *tail, span, st),
            X::Try(inner) => self.check_try(*inner, span, st),
            X::If { cond, yes, no, .. } => {
                let cval = self.check_expr(*cond, st)?;
                self.refuse_discard(&cval, self.ast[*cond].span, self.ast[*cond].span)?;
                if st.diverged {
                    return Ok(ExprVal::Plain);
                }
                let mut st_yes = st.clone();
                let mut st_no = st.clone();
                let val_yes = self.check_expr(*yes, &mut st_yes)?;
                let val_no = self.check_expr(*no, &mut st_no)?;
                self.join_branches(
                    span,
                    (self.ast[*yes].span, val_yes, st_yes),
                    (self.ast[*no].span, val_no, st_no),
                    st,
                )
            }
            X::Match(scrutinee, _, _, arms) => self.check_match(i, *scrutinee, arms, span, st),
            X::Call(h, args) => {
                if let Some(inner) = lend::marked(self.ast, i) {
                    // Bare `&mut x` expression outside a recognized call arg.
                    self.check_mut_place(inner, false, span, st)?;
                    return Ok(ExprVal::Plain);
                }
                self.check_call(i, *h, args, span, st)
            }
            X::Path(p) => self.check_path(i, p, span, st),
            X::Project(obj, field) => self.check_project(i, *obj, *field, span, st),
            X::Tuple(xs) => self.check_tuple(i, xs, span, st),
            X::Lambda(ps, body) => self.check_lambda(ps, *body, st),
            X::Unary(_, inner) => {
                let v = self.check_expr(*inner, st)?;
                self.refuse_discard(&v, self.ast[*inner].span, self.ast[*inner].span)?;
                Ok(ExprVal::Plain)
            }
            X::Binary(_, a, b) => {
                let va = self.check_expr(*a, st)?;
                self.refuse_discard(&va, self.ast[*a].span, self.ast[*a].span)?;
                if st.diverged {
                    return Ok(ExprVal::Plain);
                }
                let vb = self.check_expr(*b, st)?;
                self.refuse_discard(&vb, self.ast[*b].span, self.ast[*b].span)?;
                Ok(ExprVal::Plain)
            }
            X::Format(parts, _) => {
                for &(_, expr) in parts {
                    let v = self.check_expr(expr, st)?;
                    self.refuse_discard(&v, self.ast[expr].span, self.ast[expr].span)?;
                }
                Ok(ExprVal::Plain)
            }
            X::Generic(inner, _, _) | X::Universes(inner, _) => {
                if self.call_map.contains_key(&i) {
                    self.check_call(i, i, &[], span, st)
                } else {
                    self.check_expr(*inner, st)
                }
            }
            X::Corec { init, fields, .. } => {
                let v = self.check_expr(*init, st)?;
                self.refuse_discard(&v, self.ast[*init].span, self.ast[*init].span)?;
                for f in fields {
                    let fv = self.check_expr(f.kind.value, st)?;
                    self.refuse_discard(&fv, self.ast[f.kind.value].span, self.ast[f.kind.value].span)?;
                }
                Ok(ExprVal::Plain)
            }
            X::Nat(_) | X::Str(_) | X::Hole(_) | X::InferredSort | X::Sort(_)
            | X::Ranged(_) | X::Within(_) | X::Known(_) | X::By(_) => Ok(ExprVal::Plain),
        }
    }

    fn check_try(&mut self, inner: Index, try_span: Span, st: &mut State) -> Result<ExprVal> {
        let val = self.check_expr(inner, st)?;
        if st.diverged {
            return Ok(ExprVal::Plain);
        }
        // Check the early-exit (`Err` / `None`) path: must not leak any currently live linear var!
        if let Some((iter_name, iter_span)) = self
            .loop_frames
            .iter()
            .rev()
            .find_map(|f| f.consuming_linear_iter.clone())
        {
            return Err(tactics::err(format!(
                "cannot return early via `?` inside a `for` loop consuming linear collection `{iter_name}` without leaking remaining elements"
            ))
            .at(try_span)
            .with_note(iter_span, format!("`{iter_name}` is consumed by this loop")));
        }
        let mut early_st = st.clone();
        self.run_defers_from(0, &mut early_st)?;
        self.check_all_clean_on_exit(try_span, "when returning early via `?`", &early_st)?;

        // Continue on the `Ok` / `Some` path, unwrapping any linear payload!
        Ok(match val {
            ExprVal::WrappedSum { inner: ob, .. } => ExprVal::Live(ob),
            ExprVal::EmptySum => {
                // Statically known `Err`/`None` — always exits early!
                st.diverged = true;
                ExprVal::Plain
            }
            ExprVal::Plain => {
                // If `inner` didn't have a tracked `WrappedSum`, check the `?` expression's own type.
                let shape = self.expr_shape(inner);
                match shape {
                    TypeShape::OptionLinear { inner: sh, .. }
                    | TypeShape::ResultLinear { inner: sh, .. } => {
                        ExprVal::Live(self.ob_from_shape(&sh, try_span))
                    }
                    _ => ExprVal::Plain,
                }
            }
            ExprVal::Live(ob) => ExprVal::Live(ob),
        })
    }

    fn check_path(&mut self, expr: Index, p: &[s::Name], span: Span, st: &mut State) -> Result<ExprVal> {
        if let [name] = p {
            let vname = self.ast[name.kind];
            if let Some(slot) = st.lookup(vname) {
                return self.use_slot_by_value(slot, span, st);
            }
        }
        // Zero-arg constructor / constant (e.g., `None`, `[]` / `List::Nil`).
        if let Some(CallTarget::Global { id, .. }) = self.call_map.get(&expr).copied() {
            return self.check_zero_arg_global(expr, id, span);
        }
        let shape = self.expr_shape(expr);
        match shape {
            TypeShape::OptionLinear { .. } => Ok(ExprVal::EmptySum),
            TypeShape::Linear { is_container: true, .. } => {
                let mut ob = self.ob_from_shape(&shape, span);
                ob.container_empty = true;
                Ok(ExprVal::Live(ob))
            }
            _ => Ok(ExprVal::Plain),
        }
    }

    fn check_zero_arg_global(&mut self, expr: Index, id: u32, span: Span) -> Result<ExprVal> {
        let gname = self.module.global_name(id);
        let short = short_name(&gname);
        let shape = self.expr_shape(expr);
        if short == "None" && matches!(shape, TypeShape::OptionLinear { .. }) {
            return Ok(ExprVal::EmptySum);
        }
        if (short == "Nil" || gname.ends_with("::Nil"))
            && matches!(shape, TypeShape::Linear { is_container: true, .. })
        {
            let mut ob = self.ob_from_shape(&shape, span);
            ob.container_empty = true;
            return Ok(ExprVal::Live(ob));
        }
        // Zero-arg function returning a fresh linear value.
        if !shape.is_plain() {
            let ob = self.ob_from_shape(&shape, span);
            return Ok(self.expr_val_for_shape(&shape, ob));
        }
        Ok(ExprVal::Plain)
    }

    fn use_slot_by_value(&mut self, slot: SlotId, span: Span, st: &mut State) -> Result<ExprVal> {
        let meta = self.metas[slot.0].clone();
        match st.slot(slot).clone() {
            VarState::Plain => {
                // Moving a plain variable is allowed unless pinned or depended on?
                // Passing a plain value (like `u64` or `Text`) by value does not relocate an owner
                // unless it is currently pinned.
                if let Some((pin_slot, pin_span)) = st.find_pin(Origin::Slot(slot)) {
                    let guard_name = &self.metas[pin_slot.0].name;
                    return Err(tactics::err(format!(
                        "cannot move `{}` while pinned by `{guard_name}`\n  help: unpin `{guard_name}` before moving `{}`",
                        meta.name, meta.name
                    ))
                    .at(span)
                    .with_note(pin_span, format!("`{}` was pinned by `{guard_name}` here", meta.name)));
                }
                Ok(ExprVal::Plain)
            }
            VarState::Borrowed { .. } => {
                if meta.is_linear_borrow {
                    return Err(tactics::err(format!(
                        "cannot move borrowed `&mut` linear parameter `{}` by value\n  help: pass `&mut {}` or take `{}` by value instead of `&mut`",
                        meta.name, meta.name, meta.name
                    ))
                    .at(span)
                    .with_note(meta.decl_span, format!("`{}` is declared `&mut` here", meta.name)));
                }
                // Reading a plain `&mut` parameter by value (e.g. `self` in `insist(..., self)`).
                if let Some((pin_slot, pin_span)) = st.find_pin(Origin::Slot(slot)) {
                    let guard_name = &self.metas[pin_slot.0].name;
                    return Err(tactics::err(format!(
                        "cannot move `{}` while pinned by `{guard_name}`",
                        meta.name
                    ))
                    .at(span)
                    .with_note(pin_span, format!("`{}` was pinned by `{guard_name}` here", meta.name)));
                }
                Ok(ExprVal::Plain)
            }
            VarState::Live(ob) => {
                if self.in_lambda && meta.lambda_depth == 0 {
                    return Err(tactics::err(format!(
                        "cannot consume outer linear resource `{}` inside a closure",
                        meta.name
                    ))
                    .at(span)
                    .with_note(ob.acquired, format!("`{}` was acquired here", meta.name)));
                }
                if let Some((pin_slot, pin_span)) = st.find_pin(Origin::Slot(slot)) {
                    let guard_name = &self.metas[pin_slot.0].name;
                    return Err(tactics::err(format!(
                        "cannot move `{}` while pinned by `{guard_name}`",
                        meta.name
                    ))
                    .at(span)
                    .with_note(pin_span, format!("`{}` was pinned by `{guard_name}` here", meta.name)));
                }
                if let Some((dep_slot, dep_span)) = st.find_dep(Origin::Slot(slot)) {
                    let child_name = &self.metas[dep_slot.0].name;
                    return Err(tactics::err(format!(
                        "cannot consume `{}` while `{child_name}` still depends on it\n  help: close or merge `{child_name}` back into `{}` first",
                        meta.name, meta.name
                    ))
                    .at(span)
                    .with_note(dep_span, format!("`{child_name}` was split from `{}` here", meta.name)));
                }
                *st.slot_mut(slot) = VarState::Consumed { at: span };
                Ok(ExprVal::Live(ob))
            }
            VarState::WrappedSum { kind, inner } => {
                if self.in_lambda && meta.lambda_depth == 0 {
                    return Err(tactics::err(format!(
                        "cannot consume outer linear resource `{}` inside a closure",
                        meta.name
                    ))
                    .at(span)
                    .with_note(inner.acquired, format!("`{}` was acquired here", meta.name)));
                }
                *st.slot_mut(slot) = VarState::Consumed { at: span };
                Ok(ExprVal::WrappedSum { kind, inner })
            }
            VarState::Consumed { at } => {
                Err(tactics::err(format!(
                    "linear resource `{}` is not live here (already closed or consumed)",
                    meta.name
                ))
                .at(span)
                .with_note(at, format!("`{}` was already consumed here", meta.name)))
            }
        }
    }

    fn check_project(&mut self, expr: Index, obj: Index, field: s::Name, span: Span, st: &mut State) -> Result<ExprVal> {
        // Zero-arg method call `x.m` (no parentheses)?
        if let Some(CallTarget::Global { id: _, receiver_slot: Some(_) }) = self.call_map.get(&expr).copied() {
            return self.check_call(expr, expr, &[], span, st);
        }
        let field_shape = self.expr_shape(expr);
        // Projecting a non-linear field out of a live/borrowed linear variable (like `f.fd` or `self.fds.len`)
        // only reads the variable and does NOT consume it!
        if field_shape.is_plain() {
            if let Some(root_slot) = self.place_root_slot(obj, st) {
                match st.slot(root_slot) {
                    VarState::Consumed { at } => {
                        let name = &self.metas[root_slot.0].name;
                        return Err(tactics::err(format!(
                            "linear resource `{name}` is not live here (already closed or consumed)"
                        ))
                        .at(span)
                        .with_note(*at, format!("`{name}` was already consumed here")));
                    }
                    _ => return Ok(ExprVal::Plain),
                }
            }
            let obj_val = self.check_expr(obj, st)?;
            self.refuse_discard(&obj_val, self.ast[obj].span, self.ast[obj].span)?;
            return Ok(ExprVal::Plain);
        }
        // Projecting a linear field directly from a variable would duplicate it!
        if let Some(root_slot) = self.place_root_slot(obj, st) {
            let rname = &self.metas[root_slot.0].name;
            let fname = self.ast[field.kind];
            return Err(tactics::err(format!(
                "cannot project linear field `{fname}` out of `{rname}` without destructuring `{rname}`\n  help: destructure `{rname}` with `let ... := {rname};` or `match {rname}` instead"
            ))
            .at(span));
        }
        let obj_val = self.check_expr(obj, st)?;
        self.refuse_discard(&obj_val, self.ast[obj].span, self.ast[obj].span)?;
        Ok(ExprVal::Plain)
    }

    fn check_tuple(&mut self, expr: Index, xs: &[Index], span: Span, st: &mut State) -> Result<ExprVal> {
        let mut lin_parts: Vec<(Option<String>, Ob)> = Vec::new();
        let mut deps = Vec::new();
        let mut pins = Vec::new();
        for (idx, &x) in xs.iter().enumerate() {
            let v = self.check_expr(x, st)?;
            if st.diverged {
                return Ok(ExprVal::Plain);
            }
            match v {
                ExprVal::Plain | ExprVal::EmptySum => {}
                ExprVal::Live(ob) if ob.is_empty_container() => {}
                ExprVal::Live(ob) | ExprVal::WrappedSum { inner: ob, .. } => {
                    deps.extend(ob.deps.iter().copied());
                    pins.extend(ob.pins.iter().copied());
                    lin_parts.push((Some(idx.to_string()), ob));
                }
            }
        }
        if lin_parts.is_empty() {
            return Ok(ExprVal::Plain);
        }
        let shape = self.expr_shape(expr);
        let mut ob = Ob {
            label: if !shape.is_plain() { shape.label().to_owned() } else { "Pair".into() },
            family_id: match shape {
                TypeShape::Linear { family_id, .. } => family_id,
                _ => None,
            },
            deps,
            pins,
            acquired: span,
            is_container: false,
            container_empty: false,
            fields: Some(lin_parts),
        };
        ob.normalize();
        Ok(ExprVal::Live(ob))
    }

    fn check_lambda(&mut self, ps: &[s::Node<s::Param>], body: Index, st: &mut State) -> Result<ExprVal> {
        // Check lambda body in a cloned state with `in_lambda = true` so outer linear
        // vars cannot be consumed inside a closure, while non-linear fields (like `f.fd`)
        // remain readable!
        let mut lam_st = st.clone();
        lam_st.push_scope();
        for p in ps {
            let pname = self.ast[p.kind.name.kind];
            if pname != "_" {
                let slot = self.alloc_slot(
                    &mut lam_st,
                    SlotMeta {
                        name: pname.to_owned(),
                        decl_span: p.kind.name.span,
                        is_local: true,
                        is_linear_borrow: false,
                        steady_param: false,
                        lambda_depth: 1,
                    },
                    VarState::Plain,
                );
                lam_st.bind_in_scope(pname.to_owned(), slot);
            }
        }
        let prev = std::mem::replace(&mut self.in_lambda, true);
        let res = self.check_expr(body, &mut lam_st);
        self.in_lambda = prev;
        let _ = res?;
        Ok(ExprVal::Plain)
    }

    // ## Checking calls (functions, methods, constructors, containers, wrappers)

    fn check_call(
        &mut self,
        call_expr: Index,
        head: Index,
        args: &[s::Node<s::Arg>],
        span: Span,
        st: &mut State,
    ) -> Result<ExprVal> {
        let target = self.call_map.get(&head).copied().or_else(|| self.call_map.get(&call_expr).copied());
        let Some(target) = target else {
            let ret_shape = self.expr_shape(call_expr);
            // Goal-directed constructors handled directly by `Elab::check_inner` (such as list
            // literals `[x, ..xs]` -> `Cons`, `known_literal` struct literals, and `AnonCtor`):
            let ctor_head = match &self.ast[head].kind {
                X::Path(p) => p.last().map(|n| self.ast[n.kind]),
                X::Hole(None) => Some("mk"),
                _ => None,
            };
            if let Some(cname) = ctor_head
                && (!ret_shape.is_plain()
                    || matches!(cname, "Cons" | "Nil" | "Some" | "None" | "Ok" | "Err" | "AnonCtor"))
                && (matches!(cname, "Cons" | "Nil" | "Some" | "None" | "Ok" | "Err" | "AnonCtor" | "mk")
                    || args.iter().any(|a| a.kind.name.is_some()))
            {
                return self.check_ctor_call(call_expr, 0, cname, args, span, &ret_shape, st);
            }
            // Fallback for unresolved / local higher-order function calls (like `f(x)`).
            let mut h_val = ExprVal::Plain;
            if !matches!(self.ast[head].kind, X::Path(_) | X::Project(..)) {
                h_val = self.check_expr(head, st)?;
                self.refuse_discard(&h_val, self.ast[head].span, self.ast[head].span)?;
            } else if let X::Project(obj, _) = self.ast[head].kind {
                // Unknown method receiver: check receiver isn't consumed.
                if let Some(rs) = self.place_root_slot(obj, st)
                    && let VarState::Consumed { at } = st.slot(rs)
                {
                    let name = &self.metas[rs.0].name;
                    return Err(tactics::err(format!(
                        "linear resource `{name}` is not live here (already closed or consumed)"
                    ))
                    .at(span)
                    .with_note(*at, format!("`{name}` was already consumed here")));
                }
            }
            let _ = h_val;
            for a in args {
                let v = self.check_expr(a.kind.value, st)?;
                self.refuse_discard(&v, self.ast[a.kind.value].span, self.ast[a.kind.value].span)?;
            }
            return Ok(if ret_shape.is_plain() {
                ExprVal::Plain
            } else {
                let ob = self.ob_from_shape(&ret_shape, span);
                self.expr_val_for_shape(&ret_shape, ob)
            });
        };

        match target {
            CallTarget::Global { id, receiver_slot } => {
                self.check_global_call(call_expr, head, id, receiver_slot, args, span, st)
            }
            CallTarget::SelfCall { receiver_slot } => {
                self.check_self_call(call_expr, head, receiver_slot, args, span, st)
            }
            CallTarget::Measured { receiver_slot, .. } => {
                self.check_self_call(call_expr, head, receiver_slot, args, span, st)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_global_call(
        &mut self,
        call_expr: Index,
        head: Index,
        id: u32,
        receiver_slot: Option<usize>,
        args: &[s::Node<s::Arg>],
        span: Span,
        st: &mut State,
    ) -> Result<ExprVal> {
        let gname = self.module.global_name(id);
        let short = short_name(&gname);
        let lends = self.module.lends(id).cloned();
        let ret_shape = self.call_ret_shape(call_expr, lends.as_ref());

        // 1. Special-case standard sum/container constructors & combinators!
        if self.module.built_by(id).is_some() {
            return self.check_ctor_call(call_expr, id, &gname, args, span, &ret_shape, st);
        }

        // `Result::map_err` / `Result::ok` preserve `WrappedSum` linearity cleanly!
        if (gname.ends_with("::Result::map_err") || gname == "Result::map_err")
            && let Some(recv) = self.dot_receiver(head)
        {
            let rval = self.check_expr(recv, st)?;
            for a in args {
                let v = self.check_expr(a.kind.value, st)?;
                self.refuse_discard(&v, self.ast[a.kind.value].span, self.ast[a.kind.value].span)?;
            }
            return Ok(rval);
        }
        if (gname.ends_with("::Result::ok") || gname == "Result::ok")
            && let Some(recv) = self.dot_receiver(head)
        {
            let rval = self.check_expr(recv, st)?;
            return Ok(match rval {
                ExprVal::WrappedSum { inner, .. } => ExprVal::WrappedSum { kind: SumKind::Option, inner },
                other => other,
            });
        }

        // Generic `RoomVec::new`, `RoomVec::with_room`, `RoomVec::push`, `RoomVec::pop`,
        // `RoomVec::pop_back`, and `RoomVec::drop_empty` on `RoomVec<LinearT>`!
        let full_name = self.module.in_full(id);
        if full_name == "std::memory::vec::room::RoomVec::new"
            || full_name == "std::memory::vec::room::RoomVec::with_room"
        {
            for a in args {
                let v = self.check_expr(a.kind.value, st)?;
                self.refuse_discard(&v, self.ast[a.kind.value].span, self.ast[a.kind.value].span)?;
            }
            if matches!(ret_shape, TypeShape::Linear { is_container: true, .. }) {
                let mut ob = self.ob_from_shape(&ret_shape, span);
                ob.container_empty = true;
                return Ok(ExprVal::Live(ob));
            }
            return Ok(ExprVal::Plain);
        }
        if full_name == "std::memory::vec::room::RoomVec::push" {
            return self.check_container_push(head, receiver_slot, args, span, st);
        }
        if full_name == "std::memory::vec::room::RoomVec::pop" {
            return self.check_container_pop(head, receiver_slot, args, span, &ret_shape, false, st);
        }
        if full_name == "std::memory::vec::room::RoomVec::pop_back" {
            return self.check_container_pop(head, receiver_slot, args, span, &ret_shape, true, st);
        }
        if full_name == "std::memory::vec::room::RoomVec::drop_empty" {
            if let Some(recv) = receiver_slot.and_then(|_| self.dot_receiver(head)) {
                let _ = self.check_expr(recv, st)?;
            } else if let Some(first) = args.first() {
                let _ = self.check_expr(first.kind.value, st)?;
            }
            let skip = if receiver_slot.is_some() { 0 } else { 1 };
            for a in args.iter().skip(skip) {
                let v = self.check_expr(a.kind.value, st)?;
                self.refuse_discard(&v, self.ast[a.kind.value].span, self.ast[a.kind.value].span)?;
            }
            return Ok(ExprVal::Plain);
        }

        // 2. General function / method call using `param_info`, `lends`, and `resource_sig`.
        let param_info = self.module.param_info(id).unwrap_or_default();
        let rsig = self.module.resource_sig(id).cloned();

        // Build aligned explicit parameter descriptors.
        let mut explicit_params: Vec<CalleeParam> = Vec::new();
        let mut lends_idx = 0usize;
        for (pi, (mode, pname)) in param_info.iter().enumerate() {
            if matches!(mode, Mode::Implicit | Mode::Inst) {
                continue;
            }
            let is_mut = lends.as_ref().is_some_and(|l| {
                let m = l.params().get(lends_idx).is_some_and(|p| p.1);
                lends_idx += 1;
                m
            });
            let rmode = rsig.as_ref().and_then(|s| s.params.get(pi)).cloned().flatten();
            explicit_params.push(CalleeParam {
                name: pname.clone().unwrap_or_default(),
                is_mut,
                rmode,
            });
        }
        // Fallback when `param_info` is empty (e.g. a class projection op like `Write::write`).
        if explicit_params.is_empty() && let Some(l) = &lends {
            for (pname, is_mut) in l.params() {
                explicit_params.push(CalleeParam {
                    name: pname.clone(),
                    is_mut: *is_mut,
                    rmode: None,
                });
            }
        }

        self.check_call_with_sig(
            short,
            head,
            receiver_slot,
            args,
            &explicit_params,
            rsig.as_ref().and_then(|s| s.ret.as_ref()),
            &ret_shape,
            span,
            st,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_self_call(
        &mut self,
        _call_expr: Index,
        head: Index,
        receiver_slot: Option<usize>,
        args: &[s::Node<s::Arg>],
        span: Span,
        st: &mut State,
    ) -> Result<ExprVal> {
        let ret_shape = self.fn_ret_shape.clone();
        let mut explicit_params = Vec::new();
        for (i, p) in self.header.params.iter().enumerate() {
            if p.kind.generic || matches!(p.kind.mode, Mode::Implicit | Mode::Inst | Mode::Annotated) {
                continue;
            }
            let is_mut = lend::marked(self.ast, p.kind.ty).is_some();
            let rmode = self.resource_sig.and_then(|s| s.params.get(i)).cloned().flatten();
            explicit_params.push(CalleeParam {
                name: self.ast[p.kind.name.kind].to_owned(),
                is_mut,
                rmode,
            });
        }
        let ret_mode = self.resource_sig.and_then(|s| s.ret.as_ref()).cloned();
        let name = self.ast[self.header.name.kind];
        self.check_call_with_sig(
            name,
            head,
            receiver_slot,
            args,
            &explicit_params,
            ret_mode.as_ref(),
            &ret_shape,
            span,
            st,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_call_with_sig(
        &mut self,
        callee_name: &str,
        head: Index,
        receiver_slot: Option<usize>,
        args: &[s::Node<s::Arg>],
        params: &[CalleeParam],
        ret_mode: Option<&ResourceReturnMode>,
        ret_shape: &TypeShape,
        span: Span,
        st: &mut State,
    ) -> Result<ExprVal> {
        // Align arguments (receiver + positional/named args) with `params`.
        let mut arg_exprs: Vec<Option<Index>> = vec![None; params.len()];
        if let Some(rslot) = receiver_slot
            && let Some(recv) = self.dot_receiver(head)
            && rslot < arg_exprs.len()
        {
            arg_exprs[rslot] = Some(recv);
        }
        let mut next_pos = 0usize;
        let mut extra_args = Vec::new();
        for a in args {
            if let Some(aname) = a.kind.name {
                let key = self.ast[aname.kind];
                if let Some(idx) = params.iter().position(|p| p.name == key) {
                    arg_exprs[idx] = Some(a.kind.value);
                } else {
                    extra_args.push(a.kind.value);
                }
            } else {
                while next_pos < arg_exprs.len() && arg_exprs[next_pos].is_some() {
                    next_pos += 1;
                }
                if next_pos < arg_exprs.len() {
                    arg_exprs[next_pos] = Some(a.kind.value);
                    next_pos += 1;
                } else {
                    extra_args.push(a.kind.value);
                }
            }
        }

        // Resolve owner SlotIds for every parameter (used by `merge(p)`, `split(p)`, `pin(t)`).
        let mut param_origins: Vec<Option<Origin>> = vec![None; params.len()];
        for (i, &expr_opt) in arg_exprs.iter().enumerate() {
            let Some(expr) = expr_opt else { continue };
            let target_expr = lend::marked(self.ast, expr).unwrap_or(expr);
            if let Some(slot) = self.place_root_slot(target_expr, st) {
                param_origins[i] = Some(Origin::Slot(slot));
            }
        }

        // Evaluate arguments and verify each parameter's mode!
        let mut forwarded_obs: Vec<(usize, Ob)> = Vec::new();
        let mut mut_places_used: Vec<(SlotId, Vec<String>, Span)> = Vec::new();

        for (i, param) in params.iter().enumerate() {
            let Some(arg_expr) = arg_exprs[i] else { continue };
            let arg_span = self.ast[arg_expr].span;

            if param.is_mut {
                let steady = matches!(param.rmode, Some(ResourceParamMode::Steady));
                let target_expr = lend::marked(self.ast, arg_expr).unwrap_or(arg_expr);
                if let Some((slot, fields)) = self.place_path(target_expr, st) {
                    let _ = self.check_mut_place(target_expr, steady, arg_span, st)?;
                    let overlaps = |(s, f, _): &(SlotId, Vec<String>, Span)| {
                        *s == slot && (f.starts_with(&fields) || fields.starts_with(f))
                    };
                    if let Some((_, _, prev_span)) = mut_places_used.iter().find(|p| overlaps(p)) {
                        let vname = &self.metas[slot.0].name;
                        let place_label = if fields.is_empty() {
                            vname.clone()
                        } else {
                            format!("{vname}.{}", fields.join("."))
                        };
                        return Err(tactics::err(format!(
                            "cannot pass `{place_label}` mutably more than once in the same call to `{callee_name}`"
                        ))
                        .at(arg_span)
                        .with_note(*prev_span, format!("`{vname}` was already borrowed mutably here")));
                    }
                    mut_places_used.push((slot, fields, arg_span));
                }
                continue;
            }

            // By-value argument: evaluate it (consuming any linear variable).
            let val = self.check_expr(arg_expr, st)?;
            if st.diverged {
                return Ok(ExprVal::Plain);
            }
            match &param.rmode {
                Some(ResourceParamMode::Merge(parent_name)) => {
                    let expected_origin = params
                        .iter()
                        .position(|p| p.name == *parent_name)
                        .and_then(|pi| param_origins[pi]);
                    let ExprVal::Live(ob) = val else { continue };
                    if !ob.pins.is_empty() {
                        return Err(tactics::err(format!(
                            "cannot pass pin guard of type `{}` to `merge({parent_name})`; use an `unpin` function instead",
                            ob.label
                        ))
                        .at(arg_span)
                        .with_note(ob.acquired, "pin guard was acquired here"));
                    }
                    // Before the first successful push, a vector carries
                    // the empty obligation. A deferred drain must also
                    // work on that path, including when the first open
                    // fails. A populated vector retains its exact parent.
                    if let Some(expected) = expected_origin
                        && !(ob.is_empty_container() && ob.deps.is_empty())
                        && (ob.deps.len() != 1 || ob.deps[0] != expected)
                    {
                        let got_parent = self.origin_name(expected);
                        let actual_desc = if ob.deps.is_empty() {
                            "no parent".to_owned()
                        } else {
                            ob.deps.iter().map(|&o| self.origin_name(o)).collect::<Vec<_>>().join(", ")
                        };
                        let arg_name = self.place_root_name(arg_expr).unwrap_or_else(|| ob.label.clone());
                        let mut err = tactics::err(format!(
                            "linear resource `{arg_name}` (`{}`) is merged into the wrong parent (`{got_parent}` instead of `{actual_desc}`)\n  help: merge `{arg_name}` back into `{actual_desc}`",
                            ob.label
                        ))
                        .at(arg_span);
                        err = err.with_note(
                            ob.acquired,
                            format!("`{arg_name}` was split from `{actual_desc}` here"),
                        );
                        return Err(err);
                    }
                }
                Some(ResourceParamMode::Unpin) => {
                    let ExprVal::Live(ob) = val else { continue };
                    if ob.pins.is_empty() {
                        return Err(tactics::err(format!(
                            "argument of type `{}` to `{callee_name}` (`unpin`) is not a pin guard",
                            ob.label
                        ))
                        .at(arg_span)
                        .with_note(ob.acquired, "value was acquired here"));
                    }
                }
                Some(ResourceParamMode::Forward) => {
                    if let ExprVal::Live(ob) | ExprVal::WrappedSum { inner: ob, .. } = val {
                        forwarded_obs.push((i, ob));
                    }
                }
                Some(ResourceParamMode::Steady) | None => {
                    // Plain by-value consume: if it's a linear value with `deps` or `pins`,
                    // only functions taking it with `merge` / `unpin` / `forward` (or returning it)
                    // can accept obligations!
                    // Wait: what if `f: ReadFile` is passed to a plain helper `fn take(f: ReadFile)`
                    // without `merge`? That's only valid if `f` has NO split deps / pins!
                    if let ExprVal::Live(ob) = val && !ob.is_empty_container() {
                        if !ob.pins.is_empty() {
                            let target = self.origin_name(ob.pins[0]);
                            return Err(tactics::err(format!(
                                "cannot consume pin guard of type `{}` via plain parameter of `{callee_name}` while it pins `{target}`\n  help: mark the parameter `unpin` or `forward`",
                                ob.label
                            ))
                            .at(arg_span)
                            .with_note(ob.acquired, format!("pin guard pinning `{target}` was acquired here")));
                        }
                        if !ob.deps.is_empty() {
                            let parent = self.origin_name(ob.deps[0]);
                            return Err(tactics::err(format!(
                                "cannot consume split resource of type `{}` via plain parameter of `{callee_name}` because it depends on `{parent}`\n  help: mark the parameter `merge({parent})` or `forward`",
                                ob.label
                            ))
                            .at(arg_span)
                            .with_note(ob.acquired, format!("resource was split from `{parent}` here")));
                        }
                    }
                }
            }
        }

        // Check any remaining extra arguments (e.g. from variadic or fallback resolution).
        for extra in extra_args {
            let v = self.check_expr(extra, st)?;
            self.refuse_discard(&v, self.ast[extra].span, self.ast[extra].span)?;
        }

        // Compute the returned `ExprVal` based on `ret_mode` and `ret_shape`.
        if ret_shape.is_plain() {
            return Ok(ExprVal::Plain);
        }
        let mut ob = self.ob_from_shape(ret_shape, span);
        match ret_mode {
            Some(ResourceReturnMode::Split(parent_name)) => {
                if let Some(origin) = params
                    .iter()
                    .position(|p| p.name == *parent_name)
                    .and_then(|pi| param_origins[pi])
                {
                    ob.deps.push(origin);
                }
                ob.normalize();
            }
            Some(ResourceReturnMode::Pin(target_name)) => {
                if let Some(origin) = params
                    .iter()
                    .position(|p| p.name == *target_name)
                    .and_then(|pi| param_origins[pi])
                {
                    ob.pins.push(origin);
                }
                ob.normalize();
            }
            Some(ResourceReturnMode::Forward(param_name)) => {
                if let Some(pi) = params.iter().position(|p| p.name == *param_name)
                    && let Some((_, fwd)) = forwarded_obs.into_iter().find(|(idx, _)| *idx == pi)
                {
                    ob.deps = fwd.deps;
                    ob.pins = fwd.pins;
                    ob.fields = fwd.fields;
                    ob.is_container = fwd.is_container;
                    ob.container_empty = fwd.container_empty;
                }
            }
            None => {}
        }
        Ok(self.expr_val_for_shape(ret_shape, ob))
    }

    #[allow(clippy::too_many_arguments)]
    fn check_ctor_call(
        &mut self,
        _call_expr: Index,
        ctor_id: u32,
        gname: &str,
        args: &[s::Node<s::Arg>],
        span: Span,
        ret_shape: &TypeShape,
        st: &mut State,
    ) -> Result<ExprVal> {
        let short = short_name(gname);
        // `Option::Some(x)` / `Option::None` / `Result::Ok(x)` / `Result::Err(e)`
        if matches!(ret_shape, TypeShape::OptionLinear { .. }) {
            if short == "None" {
                return Ok(ExprVal::EmptySum);
            }
            if short == "Some" && let Some(a) = args.last() {
                let v = self.check_expr(a.kind.value, st)?;
                return Ok(match v {
                    ExprVal::Live(ob) => ExprVal::WrappedSum { kind: SumKind::Option, inner: ob },
                    ExprVal::WrappedSum { inner, .. } => {
                        ExprVal::WrappedSum { kind: SumKind::Option, inner }
                    }
                    _ => ExprVal::EmptySum,
                });
            }
        }
        if matches!(ret_shape, TypeShape::ResultLinear { .. }) {
            if short == "Err" {
                for a in args {
                    let v = self.check_expr(a.kind.value, st)?;
                    self.refuse_discard(&v, self.ast[a.kind.value].span, self.ast[a.kind.value].span)?;
                }
                return Ok(ExprVal::EmptySum);
            }
            if short == "Ok" && let Some(a) = args.last() {
                let v = self.check_expr(a.kind.value, st)?;
                return Ok(match v {
                    ExprVal::Live(ob) => ExprVal::WrappedSum { kind: SumKind::Result, inner: ob },
                    ExprVal::WrappedSum { inner, .. } => {
                        ExprVal::WrappedSum { kind: SumKind::Result, inner }
                    }
                    _ => ExprVal::EmptySum,
                });
            }
        }

        // `List::Nil` / `List::Cons(head, tail)` on `List<LinearT>`!
        if matches!(ret_shape, TypeShape::Linear { is_container: true, .. }) {
            if short == "Nil" {
                let mut ob = self.ob_from_shape(ret_shape, span);
                ob.container_empty = true;
                return Ok(ExprVal::Live(ob));
            }
            if short == "Cons" && args.len() >= 2 {
                let head_v = self.check_expr(args[args.len() - 2].kind.value, st)?;
                let tail_v = self.check_expr(args[args.len() - 1].kind.value, st)?;
                return self.combine_container_cons(head_v, tail_v, ret_shape, span);
            }
        }

        // General constructor (including composite linear structs, leaf linear structs, `Pair::mk`, etc.)
        let mut field_obs: Vec<(Option<String>, Ob)> = Vec::new();
        let mut deps = Vec::new();
        let mut pins = Vec::new();
        for a in args {
            let v = self.check_expr(a.kind.value, st)?;
            if st.diverged {
                return Ok(ExprVal::Plain);
            }
            match v {
                ExprVal::Plain | ExprVal::EmptySum => {}
                ExprVal::Live(ob) if ob.is_empty_container() => {}
                ExprVal::Live(ob) | ExprVal::WrappedSum { inner: ob, .. } => {
                    deps.extend(ob.deps.iter().copied());
                    pins.extend(ob.pins.iter().copied());
                    let fname = a.kind.name.map(|n| self.ast[n.kind].to_owned());
                    field_obs.push((fname, ob));
                }
            }
        }
        if ret_shape.is_plain() {
            // If someone tried to put a linear value inside a plain type (impossible in well-typed code
            // because structural linearity propagates, but guard defensively).
            if let Some((_, ob)) = field_obs.first() {
                return Err(tactics::err(format!(
                    "linear resource of type `{}` cannot be placed into non-linear constructor `{short}`",
                    ob.label
                ))
                .at(span));
            }
            return Ok(ExprVal::Plain);
        }
        let mut ob = self.ob_from_shape(ret_shape, span);
        ob.deps = deps;
        ob.pins = pins;
        ob.normalize();
        if !field_obs.is_empty() {
            ob.fields = Some(field_obs);
        }
        let _ = ctor_id;
        Ok(self.expr_val_for_shape(ret_shape, ob))
    }

    fn combine_container_cons(
        &self,
        head_v: ExprVal,
        tail_v: ExprVal,
        ret_shape: &TypeShape,
        span: Span,
    ) -> Result<ExprVal> {
        let mut ob = self.ob_from_shape(ret_shape, span);
        ob.is_container = true;
        match (head_v, tail_v) {
            (ExprVal::Live(h), ExprVal::Live(t)) => {
                if !t.container_empty && (t.deps != h.deps || t.pins != h.pins) {
                    return Err(tactics::err(
                        "cannot mix linear resources with different parents or pins in the same collection",
                    )
                    .at(span)
                    .with_note(h.acquired, "element was acquired here")
                    .with_note(t.acquired, "collection held resources from a different origin"));
                }
                ob.deps = h.deps;
                ob.pins = h.pins;
                ob.container_empty = false;
                Ok(ExprVal::Live(ob))
            }
            (ExprVal::Live(h), _) => {
                ob.deps = h.deps;
                ob.pins = h.pins;
                ob.container_empty = false;
                Ok(ExprVal::Live(ob))
            }
            (_, ExprVal::Live(t)) => Ok(ExprVal::Live(t)),
            _ => Ok(ExprVal::Live(ob)),
        }
    }

    fn check_container_push(
        &mut self,
        head: Index,
        receiver_slot: Option<usize>,
        args: &[s::Node<s::Arg>],
        span: Span,
        st: &mut State,
    ) -> Result<ExprVal> {
        let (vec_expr, item_expr) = match (receiver_slot, self.dot_receiver(head), args) {
            (Some(0), Some(recv), [item, ..]) => (recv, item.kind.value),
            (_, _, [vec_a, item, ..]) => (vec_a.kind.value, item.kind.value),
            _ => return Ok(ExprVal::Plain),
        };
        let target_vec = lend::marked(self.ast, vec_expr).unwrap_or(vec_expr);
        let vec_slot = self.check_mut_place(target_vec, false, self.ast[vec_expr].span, st)?;
        let item_val = self.check_expr(item_expr, st)?;
        if st.diverged {
            return Ok(ExprVal::Plain);
        }
        if let (Some(slot), ExprVal::Live(item_ob)) = (vec_slot, item_val) {
            let cur = st.slot(slot).clone();
            if let VarState::Live(mut vec_ob) = cur && vec_ob.is_container {
                if !vec_ob.container_empty && (vec_ob.deps != item_ob.deps || vec_ob.pins != item_ob.pins) {
                    let vname = &self.metas[slot.0].name;
                    return Err(tactics::err(format!(
                        "cannot mix linear resources with different parents or pins in collection `{vname}`"
                    ))
                    .at(span)
                    .with_note(item_ob.acquired, "element was acquired here"));
                }
                vec_ob.deps = item_ob.deps;
                vec_ob.pins = item_ob.pins;
                vec_ob.container_empty = false;
                *st.slot_mut(slot) = VarState::Live(vec_ob);
            }
        }
        Ok(ExprVal::Plain)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_container_pop(
        &mut self,
        head: Index,
        receiver_slot: Option<usize>,
        args: &[s::Node<s::Arg>],
        span: Span,
        ret_shape: &TypeShape,
        direct: bool,
        st: &mut State,
    ) -> Result<ExprVal> {
        let vec_expr = match (receiver_slot, self.dot_receiver(head), args) {
            (Some(0), Some(recv), _) => Some(recv),
            (_, _, [vec_a, ..]) => Some(vec_a.kind.value),
            _ => None,
        };
        let mut elem_ob = self.ob_from_shape(ret_shape, span);
        if let Some(ve) = vec_expr {
            let target_vec = lend::marked(self.ast, ve).unwrap_or(ve);
            if let Some(slot) = self.check_mut_place(target_vec, false, self.ast[ve].span, st)?
                && let VarState::Live(vec_ob) = st.slot(slot)
                && vec_ob.is_container
            {
                if vec_ob.container_empty {
                    if direct {
                        // `pop_back` requires `0 < self.len`, so this path is unreachable while empty.
                        st.diverged = true;
                        return Ok(ExprVal::Plain);
                    }
                    return Ok(ExprVal::EmptySum);
                }
                elem_ob.deps = vec_ob.deps.clone();
                elem_ob.pins = vec_ob.pins.clone();
            }
        }
        let skip = if receiver_slot.is_some() { 0 } else { 1 };
        for a in args.iter().skip(skip) {
            let v = self.check_expr(a.kind.value, st)?;
            self.refuse_discard(&v, self.ast[a.kind.value].span, self.ast[a.kind.value].span)?;
        }
        if ret_shape.is_plain() {
            Ok(ExprVal::Plain)
        } else if direct {
            Ok(ExprVal::Live(elem_ob))
        } else {
            Ok(ExprVal::WrappedSum { kind: SumKind::Option, inner: elem_ob })
        }
    }

    // ## Checking `match` & pattern destructuring

    fn check_match(
        &mut self,
        _match_expr: Index,
        scrutinee: Index,
        arms: &[s::Node<s::Arm>],
        span: Span,
        st: &mut State,
    ) -> Result<ExprVal> {
        let scr_val = self.check_expr(scrutinee, st)?;
        if st.diverged {
            return Ok(ExprVal::Plain);
        }
        if arms.is_empty() {
            return Ok(ExprVal::Plain);
        }
        let scr_shape = self.expr_shape(scrutinee);

        let mut merged: Option<(Span, ExprVal, State)> = None;
        for arm in arms {
            let mut arm_st = st.clone();
            arm_st.push_scope();
            let slot_base = self.metas.len();
            self.bind_pattern(arm.kind.pat, &scr_val, &scr_shape, self.ast[scrutinee].span, &mut arm_st)?;
            let arm_val = self.check_expr(arm.kind.body, &mut arm_st)?;
            if !arm_st.diverged {
                self.check_scope_leaks(slot_base, self.ast[arm.kind.body].span, "leaving this match arm", &arm_st)?;
            }
            arm_st.pop_scope();

            let arm_span = arm.span;
            match merged {
                None => merged = Some((arm_span, arm_val, arm_st)),
                Some((prev_span, prev_val, prev_st)) => {
                    let mut out_st = st.clone();
                    let joined_val = self.join_branches(
                        span,
                        (prev_span, prev_val, prev_st),
                        (arm_span, arm_val, arm_st),
                        &mut out_st,
                    )?;
                    merged = Some((prev_span, joined_val, out_st));
                }
            }
        }
        if let Some((_, val, final_st)) = merged {
            *st = final_st;
            Ok(val)
        } else {
            Ok(ExprVal::Plain)
        }
    }

    fn bind_pattern(
        &mut self,
        pat: s::PatId,
        val: &ExprVal,
        shape: &TypeShape,
        scr_span: Span,
        st: &mut State,
    ) -> Result<()> {
        let pspan = self.ast[pat].span;
        match &self.ast[pat].kind {
            Pattern::Wild => {
                // Discarding a linear value via `_` is refused unless it's plain / empty sum / empty container!
                self.refuse_discard(val, pspan, scr_span)
            }
            Pattern::Rest => Ok(()),
            Pattern::Nat(_) => Ok(()),
            Pattern::Field(_, inner) => self.bind_pattern(*inner, val, shape, scr_span, st),
            Pattern::Path(path, None) => {
                // Either a 0-arg constructor (`None`, `Nil`, `true`, ...) or a variable binder (`x`).
                if path.len() == 1 {
                    let name = path[0];
                    let text = self.ast[name.kind];
                    if text == "None" || text == "Nil" || text == "true" || text == "false" {
                        return Ok(());
                    }
                    // Check if it's a nullary constructor in scope rather than a binder.
                    if !self.binder_ty_map.contains_key(&(name.span.start, name.span.end))
                        && let Some(id) = self.module.decl_id(text)
                        && self.module.built_by(id).is_some()
                    {
                        return Ok(());
                    }
                    let bshape = self.binder_shape(name.span);
                    let eff_shape = if !bshape.is_plain() { &bshape } else { shape };
                    let vst = self.expr_val_to_var_state(val.clone(), eff_shape, name.span);
                    let slot = self.alloc_slot(
                        st,
                        SlotMeta {
                            name: text.to_owned(),
                            decl_span: name.span,
                            is_local: true,
                            is_linear_borrow: false,
                            steady_param: false,
                            lambda_depth: usize::from(self.in_lambda),
                        },
                        vst,
                    );
                    st.bind_in_scope(text.to_owned(), slot);
                }
                Ok(())
            }
            Pattern::Path(path, Some(subpats)) => {
                let ctor_name = path.last().map(|n| self.ast[n.kind]).unwrap_or("");
                // Handle `Some(p)` / `Ok(p)` / `Err(p)` on `WrappedSum`!
                if matches!(val, ExprVal::WrappedSum { .. } | ExprVal::EmptySum)
                    || matches!(shape, TypeShape::OptionLinear { .. } | TypeShape::ResultLinear { .. })
                {
                    match ctor_name {
                        "Some" | "Ok" => {
                            let inner_shape = match shape {
                                TypeShape::OptionLinear { inner, .. }
                                | TypeShape::ResultLinear { inner, .. } => inner.as_ref().clone(),
                                _ => TypeShape::Plain,
                            };
                            let inner_val = match val {
                                ExprVal::WrappedSum { inner, .. } => ExprVal::Live(inner.clone()),
                                ExprVal::EmptySum => ExprVal::Plain,
                                _ => ExprVal::Plain,
                            };
                            if let Some(&sp) = subpats.first() {
                                self.bind_pattern(sp, &inner_val, &inner_shape, scr_span, st)?;
                            }
                            return Ok(());
                        }
                        "Err" => {
                            // `Err` payload is plain (`Result<Linear, Plain>`).
                            for &sp in subpats {
                                self.bind_pattern(sp, &ExprVal::Plain, &TypeShape::Plain, scr_span, st)?;
                            }
                            return Ok(());
                        }
                        _ => {}
                    }
                }

                // Destructuring a leaf linear struct (`ReadFile { fd, ch }`) is ONLY allowed when it
                // carries NO split deps or pins (otherwise it must be merged/unpinned or done inside
                // a `register resource_primitive`).
                if let TypeShape::Linear { is_leaf_linear: true, label, .. } = shape {
                    if let ExprVal::Live(ob) = val
                        && (!ob.deps.is_empty() || !ob.pins.is_empty())
                    {
                        let dep_desc = if !ob.pins.is_empty() {
                            format!("pins `{}`", self.origin_name(ob.pins[0]))
                        } else {
                            format!("depends on `{}`", self.origin_name(ob.deps[0]))
                        };
                        return Err(tactics::err(format!(
                            "cannot destructure linear resource `{label}` directly while it {dep_desc}\n  help: close/merge/unpin it through its resource API, or mark this function `register resource_primitive`"
                        ))
                        .at(pspan)
                        .with_note(ob.acquired, format!("`{label}` was acquired here")));
                    }
                    // Plain standalone leaf (no deps/pins): destructuring consumes it and binds plain fields.
                    for &sp in subpats {
                        self.bind_pattern(sp, &ExprVal::Plain, &TypeShape::Plain, scr_span, st)?;
                    }
                    return Ok(());
                }

                // `Cons(h, t)` on `List<LinearT>`
                if ctor_name == "Cons" && subpats.len() == 2 && matches!(shape, TypeShape::Linear { is_container: true, .. }) {
                    let parent_ob = match val {
                        ExprVal::Live(ob) => ob.clone(),
                        _ => self.ob_from_shape(shape, pspan),
                    };
                    let head_shape = self.pat_shape(subpats[0]);
                    let head_ob = Ob {
                        label: head_shape.label().to_owned(),
                        family_id: match &head_shape {
                            TypeShape::Linear { family_id, .. } => *family_id,
                            _ => None,
                        },
                        deps: parent_ob.deps.clone(),
                        pins: parent_ob.pins.clone(),
                        acquired: self.ast[subpats[0]].span,
                        is_container: false,
                        container_empty: false,
                        fields: None,
                    };
                    self.bind_pattern(subpats[0], &ExprVal::Live(head_ob), &head_shape, scr_span, st)?;
                    self.bind_pattern(subpats[1], &ExprVal::Live(parent_ob), shape, scr_span, st)?;
                    return Ok(());
                }

                // Composite linear struct / inductive constructor destructuring:
                self.bind_composite_fields(subpats, val, pspan, scr_span, st)
            }
            Pattern::Tuple(subpats) => self.bind_composite_fields(subpats, val, pspan, scr_span, st),
        }
    }

    fn bind_composite_fields(
        &mut self,
        subpats: &[s::PatId],
        val: &ExprVal,
        pspan: Span,
        scr_span: Span,
        st: &mut State,
    ) -> Result<()> {
        let parent_ob = match val {
            ExprVal::Live(ob) | ExprVal::WrappedSum { inner: ob, .. } => Some(ob),
            _ => None,
        };
        let mut bound_lin_idx = 0usize;
        let has_rest = subpats.iter().any(|&p| matches!(self.ast[p].kind, Pattern::Rest));
        for &sp in subpats {
            if matches!(self.ast[sp].kind, Pattern::Rest) {
                continue;
            }
            let (fname, inner_p) = match self.ast[sp].kind {
                Pattern::Field(n, p) => (Some(self.ast[n.kind].to_owned()), p),
                _ => (None, sp),
            };
            let fshape = self.pat_shape(inner_p);
            if fshape.is_plain() {
                self.bind_pattern(inner_p, &ExprVal::Plain, &TypeShape::Plain, scr_span, st)?;
            } else {
                let fob = if let Some(ob) = parent_ob {
                    // Use exact stored per-field Ob if available, otherwise inherit parent deps/pins.
                    let matched = ob.fields.as_ref().and_then(|fs| {
                        fname
                            .as_ref()
                            .and_then(|n| fs.iter().find(|(k, _)| k.as_deref() == Some(n.as_str())))
                            .or_else(|| fs.get(bound_lin_idx))
                            .map(|(_, o)| o.clone())
                    });
                    bound_lin_idx += 1;
                    matched.unwrap_or_else(|| {
                        let mut o = self.ob_from_shape(&fshape, self.ast[inner_p].span);
                        o.deps = ob.deps.clone();
                        o.pins = ob.pins.clone();
                        o
                    })
                } else {
                    self.ob_from_shape(&fshape, self.ast[inner_p].span)
                };
                let fval = self.expr_val_for_shape(&fshape, fob);
                self.bind_pattern(inner_p, &fval, &fshape, scr_span, st)?;
            }
        }
        // If `..` was used on a composite struct with known linear fields, ensure none were dropped!
        if has_rest && let Some(ob) = parent_ob && let Some(fs) = &ob.fields && bound_lin_idx < fs.len() {
            return Err(tactics::err(format!(
                "pattern with `..` discards remaining linear field(s) of `{}`\n  help: bind every linear field explicitly and consume it",
                ob.label
            ))
            .at(pspan)
            .with_note(ob.acquired, format!("`{}` was acquired here", ob.label)));
        }
        Ok(())
    }

    fn pat_shape(&mut self, pat: s::PatId) -> TypeShape {
        match &self.ast[pat].kind {
            Pattern::Path(p, None) if p.len() == 1 => self.binder_shape(p[0].span),
            Pattern::Field(_, inner) => self.pat_shape(*inner),
            _ => TypeShape::Plain,
        }
    }

    // ## Checking assignments & mutable borrows

    fn check_assign(
        &mut self,
        lhs: Index,
        rhs_val: ExprVal,
        stmt_span: Span,
        rhs_span: Span,
        st: &mut State,
    ) -> Result<()> {
        // Simple variable assignment `x := rhs`
        if let X::Path(p) = &self.ast[lhs].kind && p.len() == 1 {
            let vname = self.ast[p[0].kind];
            if let Some(slot) = st.lookup(vname) {
                let meta = self.metas[slot.0].clone();
                if meta.steady_param {
                    return Err(tactics::err(format!(
                        "cannot reassign `&mut steady` parameter `{vname}`"
                    ))
                    .at(stmt_span)
                    .with_note(meta.decl_span, format!("`{vname}` is declared `&mut steady` here")));
                }
                if let Some((pin_slot, pin_span)) = st.find_pin(Origin::Slot(slot)) {
                    let guard_name = &self.metas[pin_slot.0].name;
                    return Err(tactics::err(format!(
                        "cannot mutate `{vname}` while pinned by `{guard_name}`\n  help: unpin `{guard_name}` before reassigning `{vname}`"
                    ))
                    .at(stmt_span)
                    .with_note(pin_span, format!("`{vname}` was pinned by `{guard_name}` here")));
                }
                // Refuse overwriting a STILL-LIVE linear variable (unless it's a plain/consumed/empty-container slot).
                match st.slot(slot) {
                    VarState::Live(ob) if !ob.is_empty_container() => {
                        return Err(tactics::err(format!(
                            "cannot overwrite live linear resource `{vname}` (`{}`) before closing or consuming it",
                            ob.label
                        ))
                        .at(stmt_span)
                        .with_note(ob.acquired, format!("previous value of `{vname}` was acquired here")));
                    }
                    VarState::WrappedSum { inner, .. } => {
                        return Err(tactics::err(format!(
                            "cannot overwrite live linear resource `{vname}` (`{}`) before handling or consuming it",
                            inner.label
                        ))
                        .at(stmt_span)
                        .with_note(inner.acquired, format!("previous value of `{vname}` was acquired here")));
                    }
                    _ => {}
                }
                let lhs_shape = self.expr_shape(lhs);
                let new_st = match st.slot(slot) {
                    VarState::Borrowed { steady } => VarState::Borrowed { steady: *steady },
                    _ => self.expr_val_to_var_state(rhs_val, &lhs_shape, rhs_span),
                };
                *st.slot_mut(slot) = new_st;
                return Ok(());
            }
        }

        // Field / indexed assignment `x.f := rhs` or `buf[i] := rhs`:
        self.check_mut_place(lhs, false, stmt_span, st)?;
        self.refuse_discard(&rhs_val, rhs_span, rhs_span)?;
        Ok(())
    }

    fn check_mut_place(
        &mut self,
        place: Index,
        steady: bool,
        use_span: Span,
        st: &mut State,
    ) -> Result<Option<SlotId>> {
        let Some(slot) = self.place_root_slot(place, st) else {
            return Ok(None);
        };
        let meta = &self.metas[slot.0];
        if let VarState::Consumed { at } = st.slot(slot) {
            return Err(tactics::err(format!(
                "linear resource `{}` is not live here (already closed or consumed)",
                meta.name
            ))
            .at(use_span)
            .with_note(*at, format!("`{}` was already consumed here", meta.name)));
        }
        if !steady {
            if meta.steady_param {
                return Err(tactics::err(format!(
                    "cannot pass `&mut steady` parameter `{}` to a non-steady `&mut` operation",
                    meta.name
                ))
                .at(use_span)
                .with_note(meta.decl_span, format!("`{}` is declared `&mut steady` here", meta.name)));
            }
            if let Some((pin_slot, pin_span)) = st.find_pin(Origin::Slot(slot)) {
                let guard_name = &self.metas[pin_slot.0].name;
                return Err(tactics::err(format!(
                    "cannot mutate `{}` while pinned by `{guard_name}`\n  help: unpin `{guard_name}` before mutating `{}`, or use a `&mut steady` method",
                    meta.name, meta.name
                ))
                .at(use_span)
                .with_note(pin_span, format!("`{}` was pinned by `{guard_name}` here", meta.name)));
            }
        }
        Ok(Some(slot))
    }

    // ## Branch joining & exit verification

    fn join_branches(
        &self,
        join_span: Span,
        (span_a, val_a, st_a): (Span, ExprVal, State),
        (span_b, val_b, st_b): (Span, ExprVal, State),
        out: &mut State,
    ) -> Result<ExprVal> {
        if st_a.diverged && st_b.diverged {
            out.diverged = true;
            return Ok(ExprVal::Plain);
        }
        if st_a.diverged {
            let outer_len = out.slots.len();
            *out = st_b;
            out.slots.truncate(outer_len);
            return Ok(val_b);
        }
        if st_b.diverged {
            let outer_len = out.slots.len();
            *out = st_a;
            out.slots.truncate(outer_len);
            return Ok(val_a);
        }
        let n = out.slots.len().min(st_a.slots.len()).min(st_b.slots.len());
        let mut joined_slots = out.slots.clone();
        for i in 0..n {
            let a = &st_a.slots[i];
            let b = &st_b.slots[i];
            if a.same_for_join(b) {
                joined_slots[i] = a.clone();
                continue;
            }
            // Allow joining `Container(Empty)` with `Container(NonEmpty(D))` -> `Container(NonEmpty(D))`!
            if let (VarState::Live(ob_a), VarState::Live(ob_b)) = (a, b)
                && ob_a.is_container
                && ob_b.is_container
            {
                if ob_a.container_empty {
                    joined_slots[i] = VarState::Live(ob_b.clone());
                    continue;
                }
                if ob_b.container_empty {
                    joined_slots[i] = VarState::Live(ob_a.clone());
                    continue;
                }
            }
            let meta = &self.metas[i];
            let mut err = tactics::err(format!(
                "linear resource `{}` disagrees across control-flow branches ({} in one branch, {} in another)\n  help: ensure every branch either closes/consumes `{}` or leaves it live with the same obligations",
                meta.name,
                describe_state(a),
                describe_state(b),
                meta.name,
            ))
            .at(join_span);
            err = err
                .with_note(span_a, format!("in this branch, `{}` is {}", meta.name, describe_state(a)))
                .with_note(span_b, format!("in this branch, `{}` is {}", meta.name, describe_state(b)));
            return Err(err);
        }
        out.slots = joined_slots;
        out.diverged = false;
        self.join_expr_vals(join_span, span_a, val_a, span_b, val_b)
    }

    fn join_expr_vals(
        &self,
        join_span: Span,
        span_a: Span,
        val_a: ExprVal,
        span_b: Span,
        val_b: ExprVal,
    ) -> Result<ExprVal> {
        match (val_a, val_b) {
            (ExprVal::Plain, ExprVal::Plain) => Ok(ExprVal::Plain),
            (ExprVal::EmptySum, ExprVal::EmptySum) => Ok(ExprVal::EmptySum),
            (ExprVal::EmptySum, ExprVal::WrappedSum { kind, inner })
            | (ExprVal::WrappedSum { kind, inner }, ExprVal::EmptySum) => {
                Ok(ExprVal::WrappedSum { kind, inner })
            }
            (
                ExprVal::WrappedSum { kind: ka, inner: a },
                ExprVal::WrappedSum { kind: kb, inner: b },
            ) if ka == kb && a.same_obligations(&b) => Ok(ExprVal::WrappedSum { kind: ka, inner: a }),
            (ExprVal::Live(a), ExprVal::Live(b)) => {
                if a.same_obligations(&b) {
                    Ok(ExprVal::Live(a))
                } else if a.is_container && b.is_container && a.container_empty {
                    Ok(ExprVal::Live(b))
                } else if a.is_container && b.is_container && b.container_empty {
                    Ok(ExprVal::Live(a))
                } else {
                    Err(tactics::err(
                        "branch results disagree on linear resource obligations",
                    )
                    .at(join_span)
                    .with_note(span_a, "first branch produces one set of obligations")
                    .with_note(span_b, "second branch produces different obligations"))
                }
            }
            (ExprVal::Plain, other) | (other, ExprVal::Plain) => Ok(other),
            (a, _) => Ok(a),
        }
    }

    fn check_fn_exit(&self, ret_val: ExprVal, ret_span: Span, st: &mut State) -> Result<()> {
        // 1. Check returned value against declared return mode & no escaping local origins!
        let ret_ob = match &ret_val {
            ExprVal::Live(ob) if !ob.is_empty_container() => Some(ob),
            ExprVal::WrappedSum { inner, .. } => Some(inner),
            _ => None,
        };
        if let Some(ob) = ret_ob {
            for &origin in ob.deps.iter().chain(&ob.pins) {
                if let Origin::Slot(s) = origin && self.metas[s.0].is_local {
                    let lname = &self.metas[s.0].name;
                    return Err(tactics::err(format!(
                        "returned linear resource (`{}`) pins or depends on local variable `{lname}`, which cannot escape `{}`",
                        ob.label, self.fn_name
                    ))
                    .at(ret_span)
                    .with_note(self.metas[s.0].decl_span, format!("local variable `{lname}` is declared here")));
                }
            }
            match &self.fn_ret_mode {
                Some(FnRetMode::Split(expected_parent)) => {
                    if ob.deps.len() != 1 || ob.deps[0] != Origin::Slot(*expected_parent) || !ob.pins.is_empty() {
                        let pname = &self.metas[expected_parent.0].name;
                        return Err(tactics::err(format!(
                            "returned `{}` does not carry the declared `split({pname})` obligation\n  help: return a value split from `{pname}`, or mark `{}` with `register resource_primitive` if it mints this capability",
                            ob.label, self.fn_name
                        ))
                        .at(ret_span));
                    }
                }
                Some(FnRetMode::Pin(expected_target)) => {
                    if ob.pins.len() != 1 || ob.pins[0] != Origin::Slot(*expected_target) {
                        let tname = &self.metas[expected_target.0].name;
                        return Err(tactics::err(format!(
                            "returned `{}` does not carry the declared `pin({tname})` obligation\n  help: return a pin guard for `{tname}`, or mark `{}` with `register resource_primitive` if it mints this capability",
                            ob.label, self.fn_name
                        ))
                        .at(ret_span));
                    }
                }
                Some(FnRetMode::Forward(param_idx)) => {
                    let expected = Origin::Forwarded(*param_idx);
                    if !ob.deps.contains(&expected) {
                        let pname = self.ast[self.header.params[*param_idx].kind.name.kind];
                        return Err(tactics::err(format!(
                            "returned `{}` does not match the declared `forward({pname})` obligation",
                            ob.label
                        ))
                        .at(ret_span));
                    }
                }
                Some(FnRetMode::Plain) | None => {
                    if !ob.deps.is_empty() {
                        let pname = self.origin_name(ob.deps[0]);
                        return Err(tactics::err(format!(
                            "returned `{}` depends on `{pname}`, which is not declared in the return signature of `{}`\n  help: annotate the return type with `-> split({pname}) ...`",
                            ob.label, self.fn_name
                        ))
                        .at(ret_span)
                        .with_note(ob.acquired, format!("resource was split from `{pname}` here")));
                    }
                    if !ob.pins.is_empty() {
                        let tname = self.origin_name(ob.pins[0]);
                        return Err(tactics::err(format!(
                            "returned `{}` pins `{tname}`, which is not declared in the return signature of `{}`\n  help: annotate the return type with `-> pin({tname}) ...`",
                            ob.label, self.fn_name
                        ))
                        .at(ret_span)
                        .with_note(ob.acquired, format!("pin guard for `{tname}` was acquired here")));
                    }
                }
            }
        } else if matches!(ret_val, ExprVal::Plain) && !self.fn_ret_shape.is_plain() {
            // Returning a non-tracked value for a linear return type is only possible if it wasn't produced;
            // nothing extra to do since K1 already verified types.
        }

        // 2. Verify zero leaked linear slots remain anywhere in the function!
        self.check_all_clean_on_exit(ret_span, "when leaving this function", st)
    }

    fn check_all_clean_on_exit(&self, exit_span: Span, context: &str, st: &State) -> Result<()> {
        for (i, vst) in st.slots.iter().enumerate() {
            let meta = &self.metas[i];
            match vst {
                VarState::Live(ob) if !ob.is_empty_container() => {
                    let hint = if context.contains('?') {
                        format!("register a `defer` cleanup for `{}` before this `?`", meta.name)
                    } else {
                        format!("close or consume `{}` before exiting, or add a `defer` statement", meta.name)
                    };
                    return Err(tactics::err(format!(
                        "linear resource `{}` (`{}`) is leaked {context} before being closed or consumed\n  help: {hint}",
                        meta.name, ob.label
                    ))
                    .at(exit_span)
                    .with_note(ob.acquired, format!("`{}` was acquired here", meta.name)));
                }
                VarState::WrappedSum { inner, .. } => {
                    return Err(tactics::err(format!(
                        "linear resource `{}` (`{}`) is leaked {context} before being closed or consumed\n  help: match on `{}` or unwrap it with `?` and close the inner resource",
                        meta.name, inner.label, meta.name
                    ))
                    .at(exit_span)
                    .with_note(inner.acquired, format!("`{}` was acquired here", meta.name)));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn check_scope_leaks(&self, slot_base: usize, exit_span: Span, context: &str, st: &State) -> Result<()> {
        for i in slot_base.min(st.slots.len())..st.slots.len() {
            let meta = &self.metas[i];
            match &st.slots[i] {
                VarState::Live(ob) if !ob.is_empty_container() => {
                    return Err(tactics::err(format!(
                        "linear resource `{}` (`{}`) is leaked {context} before being closed or consumed\n  help: close or consume `{}` before the block ends, or add a `defer` statement",
                        meta.name, ob.label, meta.name
                    ))
                    .at(exit_span)
                    .with_note(ob.acquired, format!("`{}` was acquired here", meta.name)));
                }
                VarState::WrappedSum { inner, .. } => {
                    return Err(tactics::err(format!(
                        "linear resource `{}` (`{}`) is leaked {context} before being closed or consumed\n  help: match on `{}` and close or consume its inner resource",
                        meta.name, inner.label, meta.name
                    ))
                    .at(exit_span)
                    .with_note(inner.acquired, format!("`{}` was acquired here", meta.name)));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn refuse_discard(&self, val: &ExprVal, primary_span: Span, value_span: Span) -> Result<()> {
        match val {
            ExprVal::Live(ob) if !ob.is_empty_container() => {
                let mut err = tactics::err(format!(
                    "linear resource value of type `{}` cannot be discarded\n  help: bind it with `let` and close or consume it",
                    ob.label
                ))
                .at(primary_span);
                if value_span != primary_span {
                    err = err.with_note(value_span, "linear value is produced here");
                }
                Err(err)
            }
            ExprVal::WrappedSum { inner, .. } => {
                let mut err = tactics::err(format!(
                    "linear resource result containing `{}` cannot be discarded\n  help: handle it with `?` or `match` and close or consume the resource",
                    inner.label
                ))
                .at(primary_span);
                if value_span != primary_span {
                    err = err.with_note(value_span, "linear result is produced here");
                }
                Err(err)
            }
            _ => Ok(()),
        }
    }

    fn expr_val_to_var_state(&self, val: ExprVal, shape: &TypeShape, bind_span: Span) -> VarState {
        match val {
            ExprVal::Live(mut ob) => {
                ob.acquired = bind_span;
                VarState::Live(ob)
            }
            ExprVal::WrappedSum { kind, mut inner } => {
                inner.acquired = bind_span;
                VarState::WrappedSum { kind, inner }
            }
            ExprVal::EmptySum => VarState::Plain,
            ExprVal::Plain => {
                if shape.is_plain() {
                    VarState::Plain
                } else {
                    let mut ob = self.ob_from_shape(shape, bind_span);
                    if ob.is_container {
                        ob.container_empty = true;
                    }
                    self.var_state_for_shape(shape, ob)
                }
            }
        }
    }

    // ## AST place helpers

    fn dot_receiver(&self, mut expr: Index) -> Option<Index> {
        loop {
            match &self.ast[expr].kind {
                X::Group(inner) | X::Generic(inner, ..) | X::Universes(inner, _) | X::Unary(_, inner) => {
                    expr = *inner;
                }
                X::Project(obj, _) => return Some(*obj),
                _ => return None,
            }
        }
    }

    fn place_path(&self, mut expr: Index, st: &State) -> Option<(SlotId, Vec<String>)> {
        let mut fields = Vec::new();
        loop {
            match &self.ast[expr].kind {
                X::Group(inner) => expr = *inner,
                X::Project(obj, f) => {
                    fields.push(self.ast[f.kind].to_owned());
                    expr = *obj;
                }
                X::Call(h, args)
                    if let X::Path(p) = &self.ast[*h].kind
                        && p.len() == 1
                        && matches!(self.ast[p[0].kind], "RefMut" | "Index")
                        && let Some(first) = args.first() =>
                {
                    if self.ast[p[0].kind] == "Index" {
                        // Treat indexed elements conservatively as overlapping on the parent container.
                        fields.clear();
                    }
                    expr = first.kind.value;
                }
                X::Path(p) if p.len() == 1 => {
                    let slot = st.lookup(self.ast[p[0].kind])?;
                    fields.reverse();
                    return Some((slot, fields));
                }
                _ => return None,
            }
        }
    }

    fn place_root_slot(&self, expr: Index, st: &State) -> Option<SlotId> {
        self.place_path(expr, st).map(|(slot, _)| slot)
    }

    fn place_root_name(&self, mut expr: Index) -> Option<String> {
        loop {
            match &self.ast[expr].kind {
                X::Group(inner) => expr = *inner,
                X::Project(obj, _) => expr = *obj,
                X::Call(h, args)
                    if let X::Path(p) = &self.ast[*h].kind
                        && p.len() == 1
                        && self.ast[p[0].kind] == "RefMut"
                        && let Some(first) = args.first() =>
                {
                    expr = first.kind.value;
                }
                X::Path(p) if p.len() == 1 => return Some(self.ast[p[0].kind].to_owned()),
                _ => return None,
            }
        }
    }
}

struct CalleeParam {
    name: String,
    is_mut: bool,
    rmode: Option<ResourceParamMode>,
}

fn short_name(canonical: &str) -> &str {
    canonical.rsplit("::").next().unwrap_or(canonical)
}

fn is_loop_jump(ast: &s::Ast<'_>, i: Index) -> Option<&'static str> {
    let X::Path(p) = &ast[i].kind else { return None };
    let [n] = p.as_slice() else { return None };
    match ast[n.kind] {
        "break" => Some("break"),
        "continue" => Some("continue"),
        _ => None,
    }
}

fn describe_state(st: &VarState) -> &'static str {
    match st {
        VarState::Plain => "plain",
        VarState::Borrowed { steady: true } => "borrowed (`&mut steady`)",
        VarState::Borrowed { steady: false } => "borrowed (`&mut`)",
        VarState::Live(ob) if ob.is_empty_container() => "empty collection",
        VarState::Live(_) => "live",
        VarState::WrappedSum { .. } => "live (unhandled result/option)",
        VarState::Consumed { .. } => "consumed",
    }
}
