//! Type recovery for the surface well-founded lowering. Queries run in a
//! disposable elaborator; neither provisional signatures nor goals commit.
use crate::*;
use heather_syntax::{Block, Stmt};
use crate::declarations::Declarations;
use crate::module_pass::ModulePassMut;

/// Measure contexts' part of the elaborator.
pub(crate) struct MeasureContext<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for MeasureContext<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl MeasureContext<'_> {
    pub(crate) fn measure_local_evidence(
        &self, decl: &Decl, scope: &[measure::Binder], goal: &Ty, arithmetic: bool,
    ) -> Option<Expr> {
        let span = goal.span;
        let mut facts = Vec::new();
        // Nearest binding first. A candidate gets only its own dependencies
        // and the goal's, so an unrelated unspellable local cannot poison it.
        for (i, binder) in scope.iter().enumerate().rev() {
            if binder.ty.is_none() || scope[i + 1..].iter().any(|b| b.name == binder.name) { continue; }
            let proof = Expr { kind: ExprKind::Var(binder.name.clone()), span };
            let Some(selected) = measure::select_scope(scope, goal, Some(&proof)) else { continue; };
            let mut head = decl.clone();
            head.params = selected.iter().map(|b| measure_param(&b.name, b.ty.as_ref().unwrap(), span)).collect();
            let mut query = self.0.clone();
            query.pass.demand = None;
            query.attempt.prepare();
            query.attempt.goal_arena.configure(0, 0);
            query.refresh_delta_psi();
            let Ok(cx) = Declarations(&query).decl_head_cx(&head) else { continue; };
            let Ok((expected, level)) = query.elab_ty(&cx, goal) else { continue; };
            let Ok((_, actual, _)) = query.elab_infer(&cx, &proof) else { continue; };
            if query.conv_types(&cx, &actual, &expected, &level) { return Some(proof); }
            // A refinement's own `__dec_eq` is the rewrite's: obligations
            // are stated at the refined measure already, and the companions
            // bind those equations to `refl` at the leaf.
            if arithmetic && facts.len() < 16 && !binder.name.starts_with("__dec_eq")
                && measure::arithmetic_fact(binder.ty.as_ref().unwrap(), goal, scope)
            { facts.push(proof); }
        }
        if facts.is_empty() { return None; }
        // Mention each selected fact in the proof expression so the ordinary
        // lifter captures it. The existing Omega closer combines the facts.
        let stmts = facts.into_iter().enumerate().map(|(i, expr)| {
            let mut name = format!("__dec_fact_{i}");
            while scope.iter().any(|b| b.name == name) { name.push('_'); }
            Stmt::Let { name, ty: None, expr, span, opaque: false }
        }).collect();
        let body = Block { stmts, result: Box::new(Expr { kind: ExprKind::Var(measure::CLOSER.into()), span }),
            ons: Vec::new(), span };
        let proof = Expr { kind: ExprKind::Block(Box::new(body.clone())), span };
        let selected = measure::select_scope(scope, goal, Some(&proof))?;
        let mut trial = decl.clone();
        trial.name = format!("{}#local_evidence", decl.name);
        trial.kind = DeclKind::Theorem;
        trial.decreases = None;
        trial.params = selected.iter().map(|b| measure_param(&b.name, b.ty.as_ref().unwrap(), span)).collect();
        trial.result = goal.clone();
        trial.body = body;
        let mut query = self.0.clone();
        query.pass.demand = None;
        ModulePassMut(&mut query).serially(|q| q.elab_decl_one(&trial, None)).ok()?;
        Some(proof)
    }

    /// A disposable elaborator and the walk's local telescope in it: the type
    /// parameters, the members' neutral signatures, then every binder in
    /// scope. `None` where a binder has no type (it cannot be left out: its
    /// name could then resolve to an unrelated global).
    fn measure_query(&self, decl: &Decl, signatures: &[(String, Ty)], scope: &[measure::Binder]) -> Option<(Elaborator, Cx)> {
        self.measure_query_valued(decl, signatures, scope, false)
    }

    /// [`Self::measure_query`], where `valued` binds each `let` with a value
    /// as the alias of its value, as the body does, instead of as a local of
    /// its type: a search that reads `let j₂ = j - 1` then knows what `j₂`
    /// is. Each value is elaborated (and its own searches run), so a query
    /// asks this only once the plain telescope was not enough.
    fn measure_query_valued(&self, decl: &Decl, signatures: &[(String, Ty)], scope: &[measure::Binder], valued: bool) -> Option<(Elaborator, Cx)> {
        if scope.iter().any(|b| b.ty.is_none()) {
            return None;
        }
        let (query, mut cx) = self.measure_query_base(decl, signatures)?;
        for binder in scope {
            push_scope_binder(&query, &mut cx, binder, valued)?;
        }
        Some((query, cx))
    }

    fn measure_query_base(&self, decl: &Decl, signatures: &[(String, Ty)]) -> Option<(Elaborator, Cx)> {
        let mut query = self.0.clone();
        query.pass.demand = None;
        query.attempt.prepare();
        query.attempt.goal_arena.configure(0, 0);
        query.refresh_delta_psi();
        // Start with type parameters only, then neutral local signatures.
        // They supply result types, never proofs or global definitions.
        let mut head = decl.clone();
        head.params.clear();
        let mut cx = Declarations(&query).decl_head_cx(&head).ok()?;
        for (name, surface) in signatures {
            let (ty, level) = query.elab_ty(&cx, surface).ok()?;
            cx.push_skel(name.clone(), ty, level, skel_of_ty(surface));
        }
        Some((query, cx))
    }

    /// The proofs `call` leaves to a default that searches its context, each
    /// with the goal it is found at, as a surface type over the walk's
    /// telescope. Read off an elaboration of the call that records its
    /// defaults, then checked: the call elaborates again with a local of
    /// each goal's type given by name.
    pub(crate) fn measure_default_goals(
        &self, decl: &Decl, signatures: &[(String, Ty)],
        scope: &[measure::Binder], call: &Expr,
    ) -> Option<Vec<measure::FoundGoal>> {
        let stripped = heather_syntax::without_decrease_labels(call);
        let recorded_at = |valued: bool| {
            let (query, cx) = self.measure_query_valued(decl, signatures, scope, valued)?;
            *query.pass.default_goals.borrow_mut() = Some(Vec::new());
            query.elab_infer(&cx, &stripped).ok()?;
            let recorded = query.pass.default_goals.borrow_mut().take()?;
            Some((recorded, valued))
        };
        // A search that reads what a `let` in scope is bound to fails over
        // the plain telescope; it is asked again with the values bound.
        let valued_scope = scope.iter().any(|b| b.value.is_some());
        let (recorded, valued) = recorded_at(false).or_else(|| if valued_scope { recorded_at(true) } else { None })?;
        // An argument's own defaults are elaborated before the call's, so
        // the call's are the last run of distinct parameters of one owner.
        let owner = recorded.last()?.owner.clone();
        let mut own: Vec<&crate::defaults::DefaultGoal> = Vec::new();
        for goal in recorded.iter().rev() {
            if goal.owner != owner || own.iter().any(|g| g.index == goal.index) { break; }
            own.push(goal);
        }
        own.reverse();
        let mut found = Vec::new();
        for goal in own {
            if !crate::defaults::is_context_search(&goal.default) { continue; }
            let wrapper = format!("fn __measure_type() -> {} {{ 0 }}", goal.goal.as_ref()?);
            let mut file = heather_syntax::parse_file(&wrapper).ok()?;
            let Item::Decl(parsed) = file.items.pop()? else { return None; };
            let mut ty = parsed.result;
            // A condition the callee takes squashed (`∥P∥`) is lifted too,
            // at its squashed type. Two searches finding two terms would
            // convert there (docs/language/strict-conditions-design.md §5), so this
            // is for cost alone: the companions spell the body many times
            // over, and a proof left at its call is searched for at every
            // copy (issues/squashed-found-proof-searched-per-copy.md).
            ty.span = call.span;
            found.push(measure::FoundGoal { name: goal.name.clone(), goal: ty, default: goal.default.clone() });
        }
        if found.is_empty() { return None; }
        // The check: with each goal assumed, the call takes the assumptions.
        let (check, mut cx) = self.measure_query_valued(decl, signatures, scope, valued)?;
        let mut given = stripped.clone();
        for (i, f) in found.iter().enumerate() {
            let local = format!("__found_given_{i}");
            let (ty, level) = check.elab_ty(&cx, &f.goal).ok()?;
            cx.push_skel(local.clone(), ty, level, skel_of_ty(&f.goal));
            let arg = heather_syntax::NamedArg { name: f.name.clone(), name_span: call.span,
                expr: Expr { kind: ExprKind::Var(local), span: call.span }, span: call.span };
            match &mut given.kind {
                ExprKind::App { named, .. } | ExprKind::Dot { named, .. } => named.push(arg),
                _ => return None,
            }
        }
        check.elab_infer(&cx, &given).ok()?;
        Some(found)
    }

    pub(crate) fn infer_measure_local(
        &self, decl: &Decl, signatures: &[(String, Ty)],
        scope: &[measure::Binder], expr: &Expr,
    ) -> Option<Ty> {
        let stripped = heather_syntax::without_decrease_labels(expr);
        let expr = &stripped;
        let (query, cx) = self.measure_query(decl, signatures, scope)?;
        let (term, ty, level) = query.elab_infer(&cx, expr).ok()?;
        let mut surface = if let Some(source) = query.spell_type_source(&cx, &ty) {
            let wrapper = format!("fn __measure_type() -> {source} {{ 0 }}");
            let mut file = heather_syntax::parse_file(&wrapper).ok()?;
            let Item::Decl(parsed) = file.items.pop()? else { return None; };
            parsed.result
        } else {
            // A provisional signature already has an exact surface result
            // telescope. Instantiate it before attempting structural inversion
            // of a dependent record whose generated code may be unavailable.
            measure::signature_result(signatures, expr)
                .or_else(|| MeasureContext(&query).measure_decl_result(&cx, &term))
                .or_else(|| MeasureContext(&query).measure_field_result(&cx, scope, expr))?
        };
        surface.span = expr.span;
        let (roundtrip, _) = query.elab_ty(&cx, &surface).ok()?;
        if !query.conv_types(&cx, &ty, &roundtrip, &level) { return None; }
        Some(surface)
    }
    // A projection may have no printable kernel spelling (for example an
    // inline dependent record). Its stored field signature is another checked
    // candidate, instantiated from the receiver's known surface annotation.
    fn measure_field_result(&self, cx: &Cx, scope: &[measure::Binder], expr: &Expr) -> Option<Ty> {
        let ExprKind::Dot { recv, name, args: None, .. } = &expr.kind else { return None; };
        let ExprKind::Var(local) = &recv.kind else { return None; };
        let surface = scope.iter().rev().find(|b| &b.name == local)?.ty.as_ref()?;
        let (_, ty, _) = self.elab_infer(cx, recv).ok()?;
        let ind = self.record_of_at(cx, &ty, expr.span)?;
        let (type_args, values) = match &surface.kind {
            TyKind::Named { args, .. } => (args.as_slice(), &[][..]),
            TyKind::OfExpr(e) => {
                let ExprKind::App { head, args, .. } = &e.kind else { return None; };
                let types = match &head.kind { ExprKind::TyApp { args, .. } => args.as_slice(),
                    ExprKind::Var(_) => &[][..], _ => return None };
                (types, args.as_slice())
            }
            _ => return None,
        };
        if type_args.len() != ind.params.len() || values.len() != ind.valparams.len() { return None; }
        let fields = &ind.ctors.first()?.fields;
        let index = fields.iter().position(|(field, _)| field.as_ref() == Some(name))?;
        let mut result = fields[index].1.clone();
        for (parameter, arg) in ind.params.iter().zip(type_args) {
            let code = Expr { kind: ExprKind::TyLit(Box::new(arg.clone())), span: expr.span };
            result = measure::subst_surface_ty(&result, parameter, &code);
        }
        for ((parameter, _), arg) in ind.valparams.iter().zip(values) {
            result = measure::subst_surface_ty(&result, parameter, arg);
        }
        for (field, _) in &fields[..index] {
            if let Some(field) = field {
                let projection = Expr { kind: ExprKind::Dot { recv: recv.clone(), name: field.clone(),
                    tyargs: Vec::new(), args: None, named: Vec::new() }, span: expr.span };
                result = measure::subst_surface_ty(&result, field, &projection);
            }
        }
        Some(result)
    }

    fn measure_decl_result(&self, cx: &Cx, term: &Term) -> Option<Ty> {
        let mut args = Vec::new();
        let mut head = term;
        while let Some((fun, arg)) = crate::spelling::app_of(head) {
            args.push(arg);
            head = fun;
        }
        args.reverse();
        let Term::GlobalTm { var, .. } = head else { return None; };
        let abs = self.global_abs_of(*var)?;
        // Surface reflection is indexed by written name. This remains only
        // a candidate: the inferred type comparison above is authoritative.
        let name = self.global_name_at(abs)?;
        let decl = self.names.surface_decl(&name)?;
        let names: Vec<_> = decl.tyvars.iter().map(|v| &v.name)
            .chain(decl.params.iter().map(|p| &p.name)).collect();
        if names.len() != args.len() { return None; }
        let mut result = decl.result.clone();
        for (name, arg) in names.into_iter().zip(args) {
            let source = self.spell_term_source(cx, arg)?;
            let mut file = heather_syntax::parse_file(&format!("fn __arg() -> Nat {{ {source} }}")).ok()?;
            let Item::Decl(parsed) = file.items.pop()? else { return None; };
            result = measure::subst_surface_ty(&result, name, &parsed.body.result);
        }
        Some(result)
    }
}

fn push_scope_binder(query: &Elaborator, cx: &mut Cx, binder: &measure::Binder, valued: bool) -> Option<()> {
    // Unknown locals cannot be omitted: that could resolve their
    // names to unrelated globals. Decline the query conservatively.
    let surface = binder.ty.as_ref()?;
    let (ty, level) = query.elab_ty(cx, surface).ok()?;
    if valued
        && let Some(value) = &binder.value
        && let Ok(term) = query.elab_check(cx, value, &ty, &level)
    {
        let depth = cx.names.len();
        cx.aliases.push(Rc::new(crate::context::Alias {
            name: binder.name.clone(),
            depth,
            term: Rc::new(term),
            ty,
            level,
            skel: None,
            spliced: None,
            shifted: Default::default(),
        }));
        return Some(());
    }
    cx.push_skel(binder.name.clone(), ty.clone(), level, skel_of_ty(surface));
    if let Type::Ty(level) = ty {
        cx.tyvars.push(TyVar {
            name: binder.name.clone(),
            ty: Type::El { level: level.clone(), tm: Rc::new(Term::Var(LocalVar(0))) },
            level,
            depth: cx.names.len(),
        });
    }
    Some(())
}

/// Sync newly discovered `omega_memo` entries from a disposable query clone
/// back into the parent elaborator's memo table so lifted `f#found_N` and
/// companion declarations immediately reuse proofs already found during
/// `lift_found` (every replayed proof is still kernel-checked via
/// `allocate_proved`).
fn sync_query_omega_memo(parent: &Elaborator, query: &Elaborator, mark: usize) {
    let q_memo = query.memos.omega_memo.borrow();
    if q_memo.len() <= mark {
        return;
    }
    let mut p_memo = parent.memos.omega_memo.borrow_mut();
    const MAX_OMEGA_MEMO: usize = 64;
    for entry in &q_memo[mark..] {
        if p_memo.len() >= MAX_OMEGA_MEMO {
            p_memo.remove(0);
        }
        p_memo.push(entry.clone());
    }
}

struct TelescopePrefix {
    valued: bool,
    ids: Vec<u64>,
    query: Elaborator,
    cx: Cx,
}

#[derive(Default)]
struct TelescopeCache {
    base: Option<(String, Vec<String>, Elaborator, Cx)>,
    prefixes: Vec<TelescopePrefix>,
}

/// Walk-scoped [`measure::BinderTys`] wrapper over a frozen `&Elaborator`
/// that caches elaborated telescope prefixes `(Elaborator, Cx)` across all
/// `default_goals` and `infer_local` queries of a single `lift_found`,
/// `lower`, or `companions` pass
/// (`issues/principle-found-proof-lifting-cost.md`).
///
/// Because this borrows `&'e Elaborator`, Rust's borrow checker guarantees the
/// committed world cannot mutate while the cache is alive.
pub(crate) struct CachedMeasureContext<'e> {
    elab: &'e Elaborator,
    cache: RefCell<TelescopeCache>,
}

impl<'e> CachedMeasureContext<'e> {
    pub(crate) fn new(elab: &'e Elaborator) -> Self {
        Self { elab, cache: RefCell::new(TelescopeCache::default()) }
    }

    fn measure_query_valued(
        &self,
        decl: &Decl,
        signatures: &[(String, Ty)],
        scope: &[measure::Binder],
        valued: bool,
    ) -> Option<(Elaborator, Cx)> {
        if scope.iter().any(|b| b.ty.is_none()) {
            return None;
        }
        let sig_names: Vec<String> = signatures.iter().map(|(n, _)| n.clone()).collect();
        let (query, mut cx, start) = {
            let cache = self.cache.borrow();
            let base_matches = cache
                .base
                .as_ref()
                .is_some_and(|(dn, sn, _, _)| dn == &decl.name && sn == &sig_names);
            if !base_matches {
                drop(cache);
                let (bq, bcx) = MeasureContext(self.elab).measure_query_base(decl, signatures)?;
                let mut cache = self.cache.borrow_mut();
                cache.base = Some((decl.name.clone(), sig_names, bq.clone(), bcx.clone()));
                cache.prefixes.clear();
                (bq, bcx, 0)
            } else {
                // Longest cached prefix matching `scope` for this `valued` mode.
                let mut best: Option<(usize, usize)> = None;
                for (idx, p) in cache.prefixes.iter().enumerate() {
                    if p.valued != valued || p.ids.len() > scope.len() {
                        continue;
                    }
                    if best.is_some_and(|(_, len)| p.ids.len() <= len) {
                        continue;
                    }
                    if p.ids.iter().enumerate().all(|(i, &id)| id != 0 && scope[i].id == id) {
                        best = Some((idx, p.ids.len()));
                    }
                }
                if let Some((idx, len)) = best {
                    let p = &cache.prefixes[idx];
                    (p.query.clone(), p.cx.clone(), len)
                } else {
                    let (_, _, bq, bcx) = cache.base.as_ref().expect("base just checked");
                    (bq.clone(), bcx.clone(), 0)
                }
            }
        };
        if start == scope.len() {
            return Some((query, cx));
        }
        let omega_mark = query.memos.omega_memo.borrow().len();
        let mut new_entries = Vec::with_capacity(scope.len() - start);
        for i in start..scope.len() {
            push_scope_binder(&query, &mut cx, &scope[i], valued)?;
            if scope[..=i].iter().all(|b| b.id != 0) {
                new_entries.push(TelescopePrefix {
                    valued,
                    ids: scope[..=i].iter().map(|b| b.id).collect(),
                    query: query.clone(),
                    cx: cx.clone(),
                });
            }
        }
        sync_query_omega_memo(self.elab, &query, omega_mark);
        if !new_entries.is_empty() {
            let mut cache = self.cache.borrow_mut();
            const MAX_PREFIXES: usize = 128;
            for entry in new_entries {
                if cache.prefixes.len() >= MAX_PREFIXES {
                    cache.prefixes.remove(0);
                }
                cache.prefixes.push(entry);
            }
        }
        Some((query, cx))
    }

    fn measure_default_goals(
        &self,
        decl: &Decl,
        signatures: &[(String, Ty)],
        scope: &[measure::Binder],
        call: &Expr,
    ) -> Option<Vec<measure::FoundGoal>> {
        let stripped = heather_syntax::without_decrease_labels(call);
        let recorded_at = |valued: bool| {
            let (query, cx) = self.measure_query_valued(decl, signatures, scope, valued)?;
            let omega_mark = query.memos.omega_memo.borrow().len();
            *query.pass.default_goals.borrow_mut() = Some(Vec::new());
            query.elab_infer(&cx, &stripped).ok()?;
            let recorded = query.pass.default_goals.borrow_mut().take()?;
            sync_query_omega_memo(self.elab, &query, omega_mark);
            Some((recorded, valued))
        };
        let valued_scope = scope.iter().any(|b| b.value.is_some());
        let (recorded, valued) =
            recorded_at(false).or_else(|| if valued_scope { recorded_at(true) } else { None })?;
        let owner = recorded.last()?.owner.clone();
        let mut own: Vec<&crate::defaults::DefaultGoal> = Vec::new();
        for goal in recorded.iter().rev() {
            if goal.owner != owner || own.iter().any(|g| g.index == goal.index) {
                break;
            }
            own.push(goal);
        }
        own.reverse();
        let mut found = Vec::new();
        for goal in own {
            if !crate::defaults::is_context_search(&goal.default) {
                continue;
            }
            let wrapper = format!("fn __measure_type() -> {} {{ 0 }}", goal.goal.as_ref()?);
            let mut file = heather_syntax::parse_file(&wrapper).ok()?;
            let Item::Decl(parsed) = file.items.pop()? else {
                return None;
            };
            let mut ty = parsed.result;
            ty.span = call.span;
            found.push(measure::FoundGoal {
                name: goal.name.clone(),
                goal: ty,
                default: goal.default.clone(),
            });
        }
        if found.is_empty() {
            return None;
        }
        // Hits the prefix cache directly: zero binder re-elaboration.
        let (check, mut cx) = self.measure_query_valued(decl, signatures, scope, valued)?;
        let mut given = stripped.clone();
        for (i, f) in found.iter().enumerate() {
            let local = format!("__found_given_{i}");
            let (ty, level) = check.elab_ty(&cx, &f.goal).ok()?;
            cx.push_skel(local.clone(), ty, level, skel_of_ty(&f.goal));
            let arg = heather_syntax::NamedArg {
                name: f.name.clone(),
                name_span: call.span,
                expr: Expr { kind: ExprKind::Var(local), span: call.span },
                span: call.span,
            };
            match &mut given.kind {
                ExprKind::App { named, .. } | ExprKind::Dot { named, .. } => named.push(arg),
                _ => return None,
            }
        }
        check.elab_infer(&cx, &given).ok()?;
        Some(found)
    }

    fn infer_measure_local(
        &self,
        decl: &Decl,
        signatures: &[(String, Ty)],
        scope: &[measure::Binder],
        expr: &Expr,
    ) -> Option<Ty> {
        let stripped = heather_syntax::without_decrease_labels(expr);
        let expr = &stripped;
        let (query, cx) = self.measure_query_valued(decl, signatures, scope, false)?;
        let (term, ty, level) = query.elab_infer(&cx, expr).ok()?;
        let mut surface = if let Some(source) = query.spell_type_source(&cx, &ty) {
            let wrapper = format!("fn __measure_type() -> {source} {{ 0 }}");
            let mut file = heather_syntax::parse_file(&wrapper).ok()?;
            let Item::Decl(parsed) = file.items.pop()? else {
                return None;
            };
            parsed.result
        } else {
            measure::signature_result(signatures, expr)
                .or_else(|| MeasureContext(&query).measure_decl_result(&cx, &term))
                .or_else(|| MeasureContext(&query).measure_field_result(&cx, scope, expr))?
        };
        surface.span = expr.span;
        let (roundtrip, _) = query.elab_ty(&cx, &surface).ok()?;
        if !query.conv_types(&cx, &ty, &roundtrip, &level) {
            return None;
        }
        Some(surface)
    }
}

impl measure::BinderTys for CachedMeasureContext<'_> {
    fn local_evidence(&self, decl: &Decl, scope: &[measure::Binder], goal: &Ty, arithmetic: bool) -> Option<Expr> {
        measure::BinderTys::local_evidence(self.elab, decl, scope, goal, arithmetic)
    }
    fn ctor_fields(&self, scrut: &Ty, ctor: &str) -> Option<Vec<Ty>> {
        measure::BinderTys::ctor_fields(self.elab, scrut, ctor)
    }
    fn infer_local(&self, decl: &Decl, signatures: &[(String, Ty)], scope: &[measure::Binder], expr: &Expr) -> Option<Ty> {
        self.infer_measure_local(decl, signatures, scope, expr)
    }
    fn default_goals(&self, decl: &Decl, signatures: &[(String, Ty)], scope: &[measure::Binder], call: &Expr) -> Vec<measure::FoundGoal> {
        self.measure_default_goals(decl, signatures, scope, call).unwrap_or_default()
    }
    fn member_has_context_default(&self, name: &str) -> bool {
        measure::BinderTys::member_has_context_default(self.elab, name)
    }
    fn has_context_default(&self, callee: &str) -> bool {
        measure::BinderTys::has_context_default(self.elab, callee)
    }
}

fn measure_param(name: &str, ty: &Ty, span: Span) -> heather_syntax::Param {
    heather_syntax::Param { name: name.into(), ty: ty.clone(), implicit: false,
        is_self: false, solver: None, default: None, origin: heather_syntax::ParamOrigin::Written,
        symbol: None, mode: Default::default(), span }
}
