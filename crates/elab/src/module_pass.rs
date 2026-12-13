//! A module pass's part of the elaborator: entering a module and elaborating its items in order.

use std::collections::HashMap;

use heather_syntax::{Decl, Item, Span, parse_file};

use crate::{
    COMMON_MODULE, Elaborator, GroupKind, ItemPlan, PRELUDE_MODULE, R, err, item_timing_name, lint,
    measure_groups, mutual_family, mutual_rec, slice_names, slice_source, stats,
};
use crate::datarepr::DataReprMut;
use crate::declarations::DeclarationsMut;
use crate::diagnostics::ElabError;
use crate::host::HostMut;
use crate::module_delta::{Deltas, DeltasMut};
use crate::name_lookup::NameLookup;
use crate::names::{ImportSpec, NameKind, Scope, canonical_module_name, qkey, surface_module_name};
use crate::resolve::ResolutionMut;
use crate::traits::ClassesMut;

/// A module pass's part of the elaborator: entering a module and elaborating its items in order.
pub(crate) struct ModulePassMut<'e>(pub(crate) &'e mut Elaborator);

impl std::ops::Deref for ModulePassMut<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl std::ops::DerefMut for ModulePassMut<'_> {
    fn deref_mut(&mut self) -> &mut Elaborator {
        self.0
    }
}

impl ModulePassMut<'_> {
    /// [`Elaborator::elab_source`] into a named module. The elaborator does no file
    /// IO: an `import m;` here requires that `m` has *already* been elaborated
    /// into this same accumulator, which is exactly what the CLI's topological
    /// walk guarantees (docs/language/modules-design.md §3.2).
    /// What one container's item loop needs before it starts: the mutual
    /// groups of `docs/language/recursion/mutual-recursion-design.md` §1, and the declaration
    /// names §8's forward-reference message reads.
    fn begin_container(&mut self, file: &heather_syntax::File) -> ItemPlan {
        let mut groups = measure_groups(&file.items);
        let mut kinds = vec![GroupKind::Measure; groups.len()];
        // Mutual `inductive` groups (docs/inductives/mutual-inductive-design.md §1).
        for g in mutual_family::inductive_groups(&file.items) {
            groups.push(g);
            kinds.push(GroupKind::Inductive);
        }
        // Mutual structural recursion over a mutual family (§6 there): a
        // member is one of this container's groups', or an imported one.
        let local_members: Vec<&str> = groups
            .iter()
            .zip(&kinds)
            .filter(|(_, k)| **k == GroupKind::Inductive)
            .flat_map(|(g, _)| g.iter())
            .filter_map(|&i| match &file.items[i] {
                Item::Inductive(d) => Some(d.name.as_str()),
                _ => None,
            })
            .collect();
        let is_member = |n: &str| local_members.contains(&n) || self.lookup_member(n).is_some();
        let structural = mutual_rec::structural_groups(&file.items, &is_member);
        for g in structural {
            groups.push(g);
            kinds.push(GroupKind::Structural);
        }
        let mut in_group: HashMap<usize, usize> = HashMap::new();
        for (g, members) in groups.iter().enumerate() {
            for &idx in members {
                in_group.insert(idx, g);
            }
        }
        *self.pass.container_decls.borrow_mut() = file
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, it)| match it {
                Item::Decl(d) => {
                    Some((d.name.clone(), d.decreases.is_some(), i))
                }
                Item::Prefixed(p) => Some((p.decl.name.clone(), false, i)),
                _ => None,
            })
            .collect();
        self.pass.container_at.set(0);
        ItemPlan { groups, kinds, in_group }
    }

    /// One item, with a mutual group elaborated at its *first* member and the
    /// rest of the group a no-op (§1).
    fn elab_item_at(
        &mut self,
        file: &heather_syntax::File,
        idx: usize,
        item: &Item,
        plan: &ItemPlan,
    ) -> R<()> {
        self.pass.container_at.set(idx);
        let prev_vis = self.pass.decl_visibility.replace(item.visibility());
        let res = match item {
            Item::Decl(d) => match plan.in_group.get(&idx) {
                Some(&g) if plan.groups[g][0] == idx => {
                    let members: Vec<&Decl> = plan.groups[g]
                        .iter()
                        .map(|&k| match &file.items[k] {
                            Item::Decl(d) => d,
                            _ => unreachable!("a group holds declarations"),
                        })
                        .collect();
                    // Mutual groups can mix `priv`/`pkg`/`pub` members: clear
                    // the ambient item visibility so each member uses its own
                    // `decl.visibility`.
                    self.pass.decl_visibility.set(heather_syntax::Visibility::Public);
                    match plan.kinds[g] {
                        GroupKind::Structural => {
                            self.session_transaction(|me| me.elab_structural_group(&members))
                        }
                        _ => self.session_transaction(|me| DeclarationsMut(me).elab_measure_group(&members)),
                    }
                }
                Some(_) => Ok(()),
                None => {
                    // Only the item's own refusal is searched for a
                    // counterexample (crate::counterexample).
                    let _item = crate::counterexample::CheckedItem::enter(d);
                    self.elab_decl(d)
                }
            },
            // The declaration forms that are not a `fn`: each lowers to a
            // family of generated definitions. `gendefs` already times
            // *pushing* one; this brackets the lowering that builds them, so
            // an `inductive`'s or an `instance`'s own work has a column
            // instead of landing in `other`
            // (`docs/infrastructure/instrumentation-design.md` §5).
            Item::Inductive(i) => match plan.in_group.get(&idx) {
                Some(&g) if plan.groups[g][0] == idx => {
                    let members: Vec<&heather_syntax::InductiveDecl> = plan.groups[g]
                        .iter()
                        .map(|&k| match &file.items[k] {
                            Item::Inductive(d) => d,
                            _ => unreachable!("an inductive group holds inductives"),
                        })
                        .collect();
                    stats::timed(stats::Timer::Lower, || {
                        self.session_transaction(|me| me.elab_mutual_inductives(&members))
                    })
                }
                Some(_) => Ok(()),
                None => stats::timed(stats::Timer::Lower, || self.elab_inductive(i)),
            },
            Item::Class(c) => stats::timed(stats::Timer::Lower, || ClassesMut(self).elab_class(c)),
            Item::Instance(i) => stats::timed(stats::Timer::Lower, || ClassesMut(self).elab_instance(i)),
            Item::Designation(d) => stats::timed(stats::Timer::Lower, || ClassesMut(self).elab_designation(d)),
            Item::Datarepr(d) => stats::timed(stats::Timer::Lower, || DataReprMut(self).elab_datarepr(d)),
            Item::Impl(i) => stats::timed(stats::Timer::Lower, || DataReprMut(self).elab_impl(i)),
            Item::Generate(g) => HostMut(self).elab_generate(g),
            Item::Prefixed(p) => HostMut(self).elab_prefixed(p),
            Item::PrefixedRecord(p) => HostMut(self).elab_prefixed_record(p),
            Item::Import(_) => Ok(()),
        };
        self.pass.decl_visibility.set(prev_vis);
        res
    }

    /// Run `f` with the kernel gate inline, restoring the configured width
    /// afterwards. The pool is quiescent at both ends: the fallback is entered
    /// only after a join, and the inline pass queues nothing.
    pub(crate) fn serially<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let width = self.pass.kernel_pool.workers();
        self.pass.kernel_pool.set_workers(1);
        // The discarded pass's verdicts become answerable exactly here, for
        // exactly this pass (§5.2).
        self.pass.kernel_replay.arm();
        let out = f(self);
        self.pass.kernel_replay.finish();
        self.pass.kernel_pool.set_workers(width);
        out
    }

    /// One pass over a module's items at whatever width the pool is set to.
    /// `deferred_failed` is set when a *queued* proof was rejected or its
    /// worker panicked — the one outcome a parallel pass can reach that the
    /// serial gate could not, and therefore the one that costs a replay.
    pub(crate) fn elab_module_pass(
        &mut self,
        module: &str,
        src: &str,
        deferred_failed: &mut bool,
    ) -> R<()> {
        // Parse time is its own column: it is not elaboration, and a frontend
        // regression in one is not a regression in the other
        // (`docs/infrastructure/instrumentation-design.md` §5).
        let mut file = stats::timed(stats::Timer::Parse, || parse_file(src))?;
        crate::return_tuples::expand(&mut file.items)?;
        let lint_source = lint::Source::new(src, self.policy.lint_profile);
        self.enter_module(module, &file, src)?;
        DeltasMut(self).slice_enter(module);
        let plan = self.begin_container(&file);
        let demand_ctx = crate::demand::DemandContext::for_file(module, &file);
        for (idx, item) in file.items.iter().enumerate() {
            if matches!(item, Item::Import(_)) {
                demand_ctx.mark_committed(&[crate::demand_index::ItemId {
                    module_idx: 0,
                    item_idx: idx,
                }]);
            }
        }
        let prev_demand = self.pass.demand.replace(heather_kernel::rc::Rc::clone(&demand_ctx));
        let mut out_of_order = false;
        let mut loop_res = Ok(());
        for idx in 0..file.items.len() {
            if let Err(e) = self.elab_item_demand(
                module,
                &file,
                src,
                idx,
                &plan,
                &lint_source,
                &demand_ctx,
                &mut out_of_order,
                deferred_failed,
            ) {
                loop_res = Err(e);
                break;
            }
            // The early abort (§5.1): a queued proof has already failed, so
            // the rest of this pass is work the replay will do again. Stop
            // here and let the join report it.
            if self.pass.kernel_pool.poll_failed() {
                break;
            }
        }
        self.pass.demand = prev_demand;
        self.pass.container_decls.borrow_mut().clear();
        loop_res?;
        // The join, before this returns and therefore before any caller can
        // publish an image, record a verdict, or write an executable.
        match self.join_kernel_gate() {
            Some(e) => {
                *deferred_failed = true;
                Err(e)
            }
            None => Ok(()),
        }
    }

    /// Elaborate item `idx` (or its mutual group) on demand, recursively
    /// fulfilling any forward references or ambient registry demands before
    /// retrying (`docs/language/package-order-independence-design.md` §4, §7).
    #[allow(clippy::too_many_arguments)]
    fn elab_item_demand(
        &mut self,
        module: &str,
        file: &heather_syntax::File,
        src: &str,
        idx: usize,
        plan: &ItemPlan,
        lint_source: &lint::Source<'_>,
        demand_ctx: &crate::demand::DemandContext,
        out_of_order: &mut bool,
        deferred_failed: &mut bool,
    ) -> R<()> {
        use crate::demand::{DemandNeed, ItemStatus};
        use crate::demand_index::ItemId;

        let (rep, members): (usize, Vec<ItemId>) = match plan.in_group.get(&idx) {
            Some(&g) => (
                plan.groups[g][0],
                plan.groups[g]
                    .iter()
                    .map(|&k| ItemId { module_idx: 0, item_idx: k })
                    .collect(),
            ),
            None => (idx, vec![ItemId { module_idx: 0, item_idx: idx }]),
        };
        let rep_id = ItemId { module_idx: 0, item_idx: rep };
        match demand_ctx.status(rep_id) {
            ItemStatus::Committed | ItemStatus::Poisoned => return Ok(()),
            ItemStatus::Active(_) => {
                return Err(demand_ctx.format_cycle(rep_id, lint::item_span(&file.items[rep])));
            }
            ItemStatus::Unvisited => {}
        }

        let item = &file.items[rep];
        if self.policy.interrupted() {
            return err("the check was interrupted", lint::item_span(item));
        }
        let name = item_timing_name(item);
        let span = lint::item_span(item);
        let slice_source = slice_source(file, src, rep, plan);
        let slice_start = span.start;
        // `--only` names items that elaborate from source however exact
        // the prefix is (`docs/infrastructure/check-only-design.md`); a group is named
        // through any member.
        let forced = DeltasMut(self).slice_forced(&slice_names(file, rep, plan));

        // Fast path: when items have elaborated in source order so far,
        // replay cached declaration slices identically to the serial loop.
        if !*out_of_order && !forced {
            let slice_mark = Deltas(self).slice_begin();
            let unsealing = heather_kernel::unseal::Recording::start();
            if DeltasMut(self).try_replay_slice(
                rep,
                &slice_source,
                slice_start,
                item_is_inert(item, rep, plan),
            ) {
                if let Some(mark) = slice_mark {
                    DeltasMut(self).slice_end(
                        mark,
                        slice_source,
                        slice_start,
                        true,
                        unsealing.finish(),
                    );
                }
                demand_ctx.mark_committed(&members);
                return Ok(());
            }
        }

        // Simple `fn`/`theorem`/`axiom` items check `demand.has_pending()`
        // before mutating `CommittedWorld`, so they need no per-declaration
        // `SessionCheckpoint` (keeping CoW registry layers O(1) per module,
        // not O(N) per declaration). Compound items (`inductive`, `instance`,
        // `class`, mutual groups, `decreases`, `partial`, loops, generators)
        // may commit helpers mid-way and take a checkpoint.
        let needs_checkpoint = plan.in_group.contains_key(&rep)
            || !matches!(
                item,
                Item::Decl(d)
                    if d.decreases.is_none()
                        && d.partial.is_none()
                        && !d.is_meta
                        && !crate::loops::has_loop(d)
            );

        demand_ctx.push_active(&members, name.clone(), span);
        loop {
            demand_ctx.take_pending();
            self.memos.omega_memo.borrow_mut().clear();
            let checkpoint = needs_checkpoint.then(|| self.module_pass_checkpoint());
            let simple_marks = (!needs_checkpoint).then(|| {
                (
                    self.pass.warnings.borrow().len(),
                    self.pass.omega_reports.borrow().len(),
                    self.pass.omega_failure_reports.borrow().len(),
                    crate::stats::rows_mark(),
                )
            });
            let _item_scope = stats::scope(stats::ScopeKind::Item, module, &name);
            // The miss sampler's item column
            // (issues/conv-miss-sampler-item-attribution.md): every
            // conversion miss the kernel records until the item ends is
            // charged to this declaration. A no-op without `value-metrics`.
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(Some(std::sync::Arc::from(name.as_str())));
            }
            let slice_mark = (!*out_of_order).then(|| Deltas(self).slice_begin()).flatten();
            // Every sealed proof the item opens, here or in its kernel
            // checks, is charged to its slice (`issues/theorem-witness-unfolding.md`).
            let unsealing = heather_kernel::unseal::Recording::start();
            let warn_mark = self.pass.warnings.borrow().len();
            let omega_mark = self.pass.omega_reports.borrow().len();
            let r = self.elab_item_at(file, rep, item, plan);
            // Canonical derived instances are minted **between** items, where
            // Ψ may grow (docs/language/classes/traits-layer2-design.md §8).
            if r.is_ok() && !demand_ctx.has_pending() {
                ResolutionMut(self).mint_pending();
            }
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(None);
            }
            drop(_item_scope);

            if let Some(need) = demand_ctx.take_pending() {
                // Drain any in-flight deferred kernel proofs before rolling
                // back the suspended attempt.
                if !self.pass.kernel_pool.is_inline()
                    && let Some(e) = self.join_kernel_gate()
                {
                    *deferred_failed = true;
                    demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                    return Err(e);
                }
                if let Some(cp) = checkpoint {
                    self.restore_demand_attempt(cp);
                } else if let Some((w, o, of, rows)) = simple_marks {
                    self.pass.warnings.borrow_mut().truncate(w);
                    self.pass.omega_reports.borrow_mut().truncate(o);
                    self.pass.omega_failure_reports.borrow_mut().truncate(of);
                    self.pass.pending_derived.borrow_mut().clear();
                    self.attempt = crate::attempt::DeclAttempt::default();
                    self.scope = crate::lifetimes::DynamicScope::default();
                    crate::stats::truncate_rows(rows);
                }
                match need {
                    DemandNeed::Items(targets) => {
                        *out_of_order = true;
                        for target in targets {
                            if let Err(e) = self.elab_item_demand(
                                module,
                                file,
                                src,
                                target.item_idx,
                                plan,
                                lint_source,
                                demand_ctx,
                                out_of_order,
                                deferred_failed,
                            ) {
                                demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                                return Err(e);
                            }
                        }
                        continue;
                    }
                    DemandNeed::Cycle { target, span: cyc_span } => {
                        let e = demand_ctx.format_cycle(target, cyc_span);
                        demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                        return Err(e);
                    }
                }
            }

            if r.is_err() {
                self.pass.pending_derived.borrow_mut().clear();
                self.pass.warnings.borrow_mut().truncate(warn_mark);
                self.pass.omega_reports.borrow_mut().truncate(omega_mark);
                demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                if let Some(g) = self.policy.gate.as_ref() {
                    g.abandon(&self.psi);
                }
                if self.join_kernel_gate().is_some() {
                    *deferred_failed = true;
                }
                return r;
            }

            stats::timed(stats::Timer::Lint, || {
                NameLookup(self).run_source_lints(item, lint_source, warn_mark)
            });
            if let Some(mark) = slice_mark {
                DeltasMut(self).slice_elaborated();
                DeltasMut(self).slice_end(
                    mark,
                    slice_source,
                    slice_start,
                    false,
                    unsealing.finish(),
                );
            }
            demand_ctx.pop_active(&members, ItemStatus::Committed);
            return Ok(());
        }
    }

    /// Set the scope for a module about to be elaborated: its own name plus
    /// its written imports, each checked for existence and for the one
    /// import-time error the regime has (two lists claiming one name).
    fn enter_module(&mut self, module: &str, file: &heather_syntax::File, src: &str) -> R<()> {
        let module_canon = canonical_module_name(module);
        let module = module_canon.as_str();
        // Re-entering a module is *not* an error here, and it is **additive**:
        // a caller that feeds one accumulator two chunks of the same module
        // (every test that calls `check_source` twice, and every REPL-shaped
        // use) is doing what one file would do, so the second chunk keeps the
        // first's imports and may add to them. Duplicate declarations already
        // error one layer down; two distinct *files* claiming one module name
        // is a loader concern, where the paths are known.
        let mut scope = self
            .names
            .module_scope(module)
            .cloned()
            .unwrap_or_else(|| Scope::new(module));
        scope.pkg_private |= file.pkg_private;
        let mut written: Vec<(String, bool)> = Vec::new();
        let mut written_tactics: Vec<String> = Vec::new();
        // §3.9: the names whole-module exports (`export import m;`) gave, as
        // (module, name), and those two of them clashed on: a glob gives way.
        let mut globbed: Vec<(String, String)> = Vec::new();
        let mut clashed: Vec<String> = Vec::new();
        for item in &file.items {
            let Item::Import(imp) = item else { continue };
            let imp_module = crate::names::resolve_relative_module_name(module, &imp.module)
                .map_err(|msg| ElabError::Elab { msg, span: imp.module_span })?;
            if imp_module == module {
                return err(
                    format!("a module cannot import itself (`{}`)", surface_module_name(module)),
                    imp.span,
                );
            }
            if imp_module != PRELUDE_MODULE && !self.names.has_module(&imp_module) {
                return err(
                    format!(
                        "unknown module `{}`: it is not in this run's import closure",
                        imp.module
                    ),
                    imp.module_span,
                );
            }
            if self.names.is_pkg_private_module(&imp_module)
                && crate::names::package_of(&imp_module) != crate::names::package_of(module)
            {
                return err(
                    crate::names::pkg_module_msg(&imp_module, module),
                    imp.module_span,
                );
            }
            // `import m for tactics;` (issues/tactic-only-imports.md): the
            // tactics' own, kept apart from the imports the module's
            // declarations and its importers read.
            if imp.tactic {
                if imp_module == PRELUDE_MODULE || imp_module == COMMON_MODULE {
                    return err(format!("`{}` is every module's already: a tactic-only import of it adds nothing", imp.module), imp.span);
                }
                if file.items.iter().any(|i| {
                    matches!(i, Item::Import(o) if !o.tactic
                        && crate::names::resolve_relative_module_name(module, &o.module).ok().as_deref()
                            == Some(imp_module.as_str()))
                }) {
                    return err(
                        format!("`{}` is imported both for tactics and as an ordinary import: keep one", imp.module),
                        imp.span,
                    );
                }
                if written_tactics.contains(&imp_module) {
                    return err(format!("`{}` is imported twice", imp.module), imp.span);
                }
                written_tactics.push(imp_module.clone());
                if !scope.tactics.contains(&imp_module) {
                    scope.tactics.push(imp_module);
                }
                continue;
            }
            // Twice *in this file* is the error; an import repeated across
            // two chunks of one module is the same import.
            if written.iter().any(|(m, r)| *m == imp_module && *r == imp.reexport) {
                return err(format!("`{}` is imported twice", imp.module), imp.span);
            }
            written.push((imp_module.clone(), imp.reexport));
            if let Some((alias_name, alias_span)) = &imp.alias
                && let Some(other) = scope.imports.iter().find(|i| i.module != imp_module && i.alias.as_deref() == Some(alias_name.as_str()))
            {
                return err(
                    format!(
                        "qualifier alias `{alias_name}` is bound by two imports (`{}` and `{}`)",
                        surface_module_name(&other.module),
                        imp.module
                    ),
                    *alias_span,
                );
            }
            let mut exported = Vec::new();
            // `export import m;`: every name `m` shows bare, less the
            // generated ones the access regime keeps unwritable.
            let whole: Vec<(String, Span)> = if imp.whole {
                self.names.visible_from(&imp_module).into_iter()
                    .filter(|n| !n.contains('#') && self.access_refusal(n).is_none())
                    .map(|n| (n, imp.module_span)).collect()
            } else {
                Vec::new()
            };
            for (n, nspan) in imp.listed.iter().chain(&whole) {
                if imp.reexport && let Some(why) = self.access_refusal(n) {
                    return err(why, *nspan);
                }
                if !self.names.declares(&imp_module, n) {
                    return err(format!("`{}` declares no `{n}`", imp.module), *nspan);
                }
                if let Some((origin, vis)) = self.names.visibility_in(&imp_module, n) {
                    if imp.reexport && vis != heather_syntax::Visibility::Public {
                        let kw = vis.keyword().unwrap_or("priv");
                        return err(
                            format!(
                                "cannot export `{n}` from `{}`: it is `{kw}`-private in `{}` \
                                 (remove `{kw}` to make it part of the public API)",
                                imp.module,
                                surface_module_name(origin),
                            ),
                            *nspan,
                        );
                    }
                    if !imp.reexport && !crate::names::vis_allows(vis, origin, module) {
                        return err(
                            crate::names::inaccessible_msg(n, origin, vis, module),
                            *nspan,
                        );
                    }
                }
                if let Some(other) = scope
                    .imports
                    .iter()
                    .find(|i| i.module != imp_module && i.listed.iter().any(|l| l == n)
                        && self.names.origin(&i.module, n) != self.names.origin(&imp_module, n))
                    .map(|i| surface_module_name(&i.module))
                {
                    // A glob gives way to a name listed by hand.
                    if imp.whole {
                        continue;
                    }
                    // Both were asked for by name; there is nothing left to
                    // prefer, so this is the error the regime promises rather
                    // than a silent precedence.
                    return err(
                        format!(
                            "`{n}` is listed by two imports (`{other}` and `{}`): a listed \
                             name is a standing choice, so only one import may claim it",
                            imp.module
                        ),
                        *nspan,
                    );
                }
                if imp.reexport {
                    exported.push(n.clone());
                    // Selecting a type also exposes its constructors. Methods and
                    // instances remain explicit selections (including qualified names).
                    if let Some(origin) = self.names.origin(&imp_module, n)
                        && let Some(ind) = self.types.inductive(&qkey(origin, n))
                    {
                        for ctor in &ind.ctors {
                            if self.names.declares(&imp_module, &ctor.name)
                                && !exported.contains(&ctor.name) {
                                exported.push(ctor.name.clone());
                            }
                        }
                    }
                }
            }
            // A name two exports give different origins is an error at the
            // facade when both were asked for by name (§3.4). A whole-module
            // export is a glob (§3.9): it gives way to the facade's own
            // declaration and to a name listed by hand, and two globs that
            // clash leave the name out, still reachable qualified.
            let mut kept = Vec::new();
            'names: for name in exported {
                let origin = self.names.origin(&imp_module, &name);
                if self.names.declares(module, &name) && self.names.origin(module, &name) != origin {
                    if imp.whole {
                        continue;
                    }
                    return err(format!("reexport `{name}` conflicts with a declaration in `{}`", surface_module_name(module)), imp.span);
                }
                if imp.whole && clashed.contains(&name) {
                    continue;
                }
                for previous in scope.imports.iter_mut() {
                    if !previous.exported.contains(&name) || self.names.origin(&previous.module, &name) == origin {
                        continue;
                    }
                    let previous_glob = globbed.iter().any(|(m, n)| *m == previous.module && *n == name);
                    match (imp.whole, previous_glob) {
                        (false, false) => {
                            return err(format!("reexport `{name}` conflicts between `{}` and `{}`", surface_module_name(&previous.module), imp.module), imp.span);
                        }
                        (true, false) => continue 'names,
                        (false, true) => previous.exported.retain(|n| *n != name),
                        (true, true) => {
                            previous.exported.retain(|n| *n != name);
                            clashed.push(name.clone());
                            continue 'names;
                        }
                    }
                }
                if imp.whole {
                    globbed.push((imp_module.clone(), name.clone()));
                }
                kept.push(name);
            }
            let exported = kept;
            let listed: Vec<String> = imp.listed.iter().map(|(n, _)| n.clone()).collect();
            let alias = imp.alias.as_ref().map(|(a, _)| a.clone());
            match scope.imports.iter_mut().find(|i| i.module == imp_module) {
                Some(existing) => {
                    if alias.is_some() {
                        existing.alias = alias;
                    }
                    existing.listed.extend(listed);
                    existing.exported.extend(exported);
                }
                None => scope.imports.push(ImportSpec {
                    module: imp_module,
                    alias,
                    listed,
                    exported,
                }),
            }
        }
        // The common prelude, implicitly, when it is already in this world:
        // the modules it exports from are elaborated before it and so never
        // import it, and every later module's closure holds it, as the
        // loader and the image keys add it (issues/std-prelude-facade.md).
        if module != COMMON_MODULE
            && self.names.has_module(COMMON_MODULE)
            && scope.imports.iter().all(|i| i.module != COMMON_MODULE)
        {
            scope.imports.push(ImportSpec {
                module: COMMON_MODULE.to_string(),
                alias: None,
                listed: Vec::new(),
                exported: Vec::new(),
            });
        }
        // The modules its paths name (`fs::read`, `regex::dfa::accepts`) without
        // an import: in its closure, qualified only
        // (docs/language/modules-design.md §3.8, module-paths-design.md §3).
        // Probe prefixes longest-first so `regex::dfa::accepts` picks `regex/dfa`
        // over `regex`, while `m::f::pos` falls back to `m`.
        for raw_path in heather_syntax::written_paths(src) {
            let mut candidate: &str = &raw_path;
            loop {
                if let Some(canon) = crate::names::resolve_relative_prefix(module, candidate) {
                    if !candidate.contains("::")
                        && candidate != "self"
                        && candidate != "super"
                        && scope.imports.iter().any(|i| i.short_qualifier() == canon)
                    {
                        break;
                    }
                    if canon != module && self.names.has_module(&canon) {
                        if !(self.names.is_pkg_private_module(&canon)
                            && crate::names::package_of(&canon) != crate::names::package_of(module))
                            && !scope.imports_module(&canon)
                            // A path to a tactic-only import is read inside a `by`.
                            && !scope.tactics.contains(&canon)
                            && !scope.paths.contains(&canon)
                        {
                            scope.paths.push(canon);
                        }
                        break;
                    }
                }
                match candidate.rsplit_once("::") {
                    Some((shorter, _)) => candidate = shorter,
                    None => break,
                }
            }
        }
        self.names.enter_scope(scope);
        // The interface boundary is per module: the definitions this module
        // declares are transparent in it, every other module's are withheld.
        if !self.interfaces.is_empty() {
            self.refresh_delta_psi();
        }
        Ok(())
    }

    /// [`NameLookup::check_declarable`] then [`Elaborator::add_name`], for the sites that
    /// register in one step.
    pub(crate) fn declare_name(&mut self, name: &str, kind: NameKind, span: Span) -> R<()> {
        NameLookup(self).check_declarable(name, span)?;
        self.add_name(name, kind);
        Ok(())
    }

    pub(crate) fn check_module_source_inner(&mut self, module: &str, src: &str) -> Vec<ElabError> {
        let mut deferred_failed = false;
        if self.gate_is_inline() {
            return self.check_module_pass(module, src, &mut deferred_failed);
        }
        self.pass.kernel_replay.clear();
        let mark = self.module_pass_checkpoint();
        let parallel = self.check_module_pass(module, src, &mut deferred_failed);
        if !deferred_failed {
            return parallel;
        }
        // §5.1: the recovery contract — report every bad declaration, keep
        // checking the good ones — is a *serial* statement about declaration
        // order, and a deferred rejection arrives out of that order and after
        // its declaration has already been committed to Ψ. So the pass is
        // discarded whole, down to the last registration and warning, and the
        // module is re-checked serially. The caller sees the serial answer.
        self.restore_module_pass(mark);
        self.serially(|me| me.check_module_pass(module, src, &mut false))
    }

    fn check_module_pass(
        &mut self,
        module: &str,
        src: &str,
        deferred_failed: &mut bool,
    ) -> Vec<ElabError> {
        let mut file = match stats::timed(stats::Timer::Parse, || parse_file(src)) {
            Ok(f) => f,
            Err(e) => return vec![e.into()],
        };
        if let Err(e) = crate::return_tuples::expand(&mut file.items) {
            return vec![e];
        }
        let lint_source = lint::Source::new(src, self.policy.lint_profile);
        if let Err(e) = self.enter_module(module, &file, src) {
            return vec![e];
        }
        DeltasMut(self).slice_enter(module);
        let plan = self.begin_container(&file);
        let mut errs = Vec::new();
        for (idx, item) in file.items.iter().enumerate() {
            // A driver's interrupt (`Elaborator::set_interrupt`): no new
            // item starts, and the one error says why the rest are missing.
            if self.policy.interrupted() {
                errs.push(ElabError::Elab { msg: "the check was interrupted".into(), span: lint::item_span(item) });
                break;
            }
            self.memos.omega_memo.borrow_mut().clear();
            let warn_mark = self.pass.warnings.borrow().len();
            let name = item_timing_name(item);
            // The declaration scope, the same bracket as `elab_module_source`
            // — `heather check` is the primary command and had none
            // (`docs/infrastructure/instrumentation-design.md` §5) — carrying the miss
            // sampler's item column with it
            // (issues/conv-miss-sampler-item-attribution.md). A no-op without
            // `value-metrics`, and free without `--timings`.
            let item_scope = stats::scope(stats::ScopeKind::Item, module, &name);
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(Some(std::sync::Arc::from(name.as_str())));
            }
            // A slice of the previous delta stands in for the item when its
            // text and the prefix so far match
            // (`docs/infrastructure/declaration-slice-replay-design.md` §4).
            let slice_source = slice_source(&file, src, idx, &plan);
            let slice_start = lint::item_span(item).start;
            let slice_mark = Deltas(self).slice_begin();
            // Every sealed proof the item opens, here or in its kernel
            // checks, is charged to its slice (`issues/theorem-witness-unfolding.md`).
            let unsealing = heather_kernel::unseal::Recording::start();
            // `--only` names items that elaborate from source however exact
            // the prefix is (`docs/infrastructure/check-only-design.md`); a group is named
            // through any member.
            let forced = DeltasMut(self).slice_forced(&slice_names(&file, idx, &plan));
            // A replayed slice carries the item's warnings, source lints
            // included: nothing is re-run over it.
            if !forced && DeltasMut(self).try_replay_slice(idx, &slice_source, slice_start, item_is_inert(item, idx, &plan)) {
                if let Some(mark) = slice_mark {
                    DeltasMut(self).slice_end(mark, slice_source, slice_start, true, unsealing.finish());
                }
                #[cfg(feature = "value-metrics")]
                if let Some(metrics) = &self.policy.value_metrics {
                    metrics.set_current_item(None);
                }
                continue;
            }
            let r = self.elab_item_at(&file, idx, item, &plan);
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(None);
            }
            drop(item_scope);
            if r.is_err() {
                self.pass.pending_derived.borrow_mut().clear();
                // §4: a failed item's warnings are as speculative as the rest
                // of it — it registers nothing, and it says nothing.
                self.pass.warnings.borrow_mut().truncate(warn_mark);
                DeltasMut(self).slice_failed(slice_mark, slice_source, slice_start);
            } else {
                ResolutionMut(self).mint_pending();
                stats::timed(stats::Timer::Lint, || NameLookup(self).run_source_lints(item, &lint_source, warn_mark));
                if let Some(mark) = slice_mark {
                    DeltasMut(self).slice_elaborated();
                    DeltasMut(self).slice_end(mark, slice_source, slice_start, false, unsealing.finish());
                }
            }
            if let Err(e) = r {
                errs.push(e);
                // The refused declaration's gate question is dead, and the
                // next declaration lands at the same Ψ length.
                if let Some(g) = self.policy.gate.as_ref() {
                    g.abandon(&self.psi);
                }
            }
            // The early abort (§5.1): this pass is already doomed to be
            // replayed serially, so stop elaborating declarations for it.
            if self.pass.kernel_pool.poll_failed() {
                break;
            }
        }
        self.pass.container_decls.borrow_mut().clear();
        // The join (`docs/kernel/parallel-kernel-gate-design.md` §5). This is the
        // path `check_module_delta` runs inside, so the semantic image, the
        // declaration cache and `heather check`'s verdict all sit behind it.
        if let Some(e) = self.join_kernel_gate() {
            *deferred_failed = true;
            errs.push(e);
        }
        errs
    }
}

/// Does elaborating this item do nothing ([`ModulePassMut::elab_item_at`])?
/// An import, which `enter_module` already acted on, and every member of a
/// mutual group but its first, which elaborates the group. Such an item
/// cannot be refused, so a slice of nothing is all it ever leaves.
fn item_is_inert(item: &Item, idx: usize, plan: &ItemPlan) -> bool {
    match item {
        Item::Import(_) => true,
        Item::Decl(_) | Item::Inductive(_) => plan.in_group.get(&idx).is_some_and(|&g| plan.groups[g][0] != idx),
        _ => false,
    }
}

/// A parsed module prepared for stepwise item-by-item elaboration and
/// speculative per-declaration probing (`heather probe`).
pub struct ProbeModule {
    pub file: heather_syntax::File,
    plan: ItemPlan,
    pub module: String,
    src: String,
}

impl ProbeModule {
    /// Whether item `idx` belongs to a mutual recursion or mutual inductive group.
    pub fn in_mutual_group(&self, idx: usize) -> bool {
        self.plan.in_group.contains_key(&idx)
    }
}

/// Resource bounds for a single speculative probe attempt.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProbeLimits {
    pub timeout: Option<std::time::Duration>,
    pub max_requests: Option<usize>,
}

/// Outcome of a single speculative probe attempt.
pub struct ProbeOutcome {
    pub result: R<()>,
    pub elapsed: std::time::Duration,
    pub tactic_requests: usize,
    pub timed_out: bool,
    pub hit_request_cap: bool,
}

impl Elaborator {
    /// Parse `src`, enter `module`'s scope (plus any loaded `extra_tactic_imports`
    /// added as tactic-only imports), and prepare for stepwise item elaboration.
    /// If `previous` is supplied (from a cached semantic image of this module),
    /// non-probed items can replay their stored slices instead of re-elaborating.
    pub fn begin_probe_module(
        &mut self,
        module: &str,
        src: &str,
        extra_tactic_imports: &[&str],
        previous: Option<&crate::ModuleDelta>,
    ) -> R<ProbeModule> {
        let mut file = parse_file(src)?;
        crate::return_tuples::expand(&mut file.items)?;
        if let Some(prev) = previous {
            let psi_base = self.psi.bindings.len();
            *self.pass.module_journal.borrow_mut() = Some(crate::module_delta::ModuleJournal::new(
                psi_base,
                self.pass.warnings.borrow().len(),
            ));
            self.pass.slice_plan = Some(crate::module_delta::SlicePlan {
                previous: heather_kernel::rc::Rc::new(prev.clone()),
                exact: false,
                report: Default::default(),
                force: Default::default(),
                met: Default::default(),
                changed: Default::default(),
            });
        }
        ModulePassMut(self).enter_module(module, &file, src)?;
        if previous.is_some() {
            DeltasMut(self).slice_enter(module);
        }
        if !extra_tactic_imports.is_empty() {
            let mut scope = self.names.scope().clone();
            let mut changed = false;
            for &extra in extra_tactic_imports {
                if extra != module
                    && self.names.has_module(extra)
                    && !scope.imports_module(extra)
                    && !scope.tactics.iter().any(|t| t == extra)
                {
                    scope.tactics.push(extra.to_string());
                    changed = true;
                }
            }
            if changed {
                self.names.enter_scope(scope);
            }
        }
        let plan = ModulePassMut(self).begin_container(&file);
        Ok(ProbeModule { file, plan, module: module.to_string(), src: src.to_string() })
    }

    /// Elaborate (or, when `allow_replay` is true and a previous module delta
    /// matches, slice-replay) and commit item `idx` of a [`ProbeModule`],
    /// returning `(result, elapsed, replayed)`.
    pub fn probe_commit_item(
        &mut self,
        pm: &ProbeModule,
        idx: usize,
        allow_replay: bool,
    ) -> (R<()>, std::time::Duration, bool) {
        self.memos.omega_memo.borrow_mut().clear();
        self.pass.warnings.borrow_mut().clear();
        self.pass.omega_reports.borrow_mut().clear();
        self.pass.omega_failure_reports.borrow_mut().clear();
        let item = &pm.file.items[idx];
        let has_slice = self.pass.slice_plan.is_some();
        let slice_src = has_slice.then(|| slice_source(&pm.file, &pm.src, idx, &pm.plan));
        let slice_start = lint::item_span(item).start;
        let slice_mark = Deltas(self).slice_begin();
        let unsealing = heather_kernel::unseal::Recording::start();

        if allow_replay
            && let Some(src_slice) = slice_src.as_deref()
            && DeltasMut(self).try_replay_slice(idx, src_slice, slice_start, item_is_inert(item, idx, &pm.plan))
        {
            if let Some(mark) = slice_mark {
                DeltasMut(self).slice_end(mark, src_slice.to_string(), slice_start, true, unsealing.finish());
            }
            return (Ok(()), std::time::Duration::ZERO, true);
        }

        let start = std::time::Instant::now();
        let r = ModulePassMut(self).elab_item_at(&pm.file, idx, item, &pm.plan);
        let elapsed = start.elapsed();
        if r.is_err() {
            self.pass.pending_derived.borrow_mut().clear();
            self.pass.warnings.borrow_mut().clear();
            if let Some(src_slice) = slice_src {
                DeltasMut(self).slice_failed(slice_mark, src_slice, slice_start);
            }
            if let Some(g) = self.policy.gate.as_ref() {
                g.abandon(&self.psi);
            }
        } else {
            ResolutionMut(self).mint_pending();
            if let (Some(mark), Some(src_slice)) = (slice_mark, slice_src) {
                DeltasMut(self).slice_elaborated();
                DeltasMut(self).slice_end(mark, src_slice, slice_start, false, unsealing.finish());
            }
        }
        (r, elapsed, false)
    }

    /// Clean up per-container state after stepping through a [`ProbeModule`].
    pub fn finish_probe_module(&mut self) {
        self.pass.container_decls.borrow_mut().clear();
        self.pass.slice_plan = None;
        let _ = self.pass.module_journal.borrow_mut().take();
    }

    /// Speculatively elaborate `decl` in a fresh clone over the current
    /// committed world (`Rc<CommittedWorld>` copy-on-write), running the real
    /// inline kernel gate with tight deadline and tactic-request caps, then
    /// immediately drop all per-probe state and clear thread-local caches.
    pub fn probe_decl_speculative(&self, decl: &Decl, limits: ProbeLimits) -> ProbeOutcome {
        self.probe_decl_speculative_mode(decl, limits, false)
    }

    fn probe_decl_speculative_mode(
        &self,
        decl: &Decl,
        limits: ProbeLimits,
        unowned: bool,
    ) -> ProbeOutcome {
        let reqs = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let mut probe = self.clone();
        probe.policy.gate = None;
        probe.pass.slice_plan = None;
        let _ = probe.pass.module_journal.borrow_mut().take();
        probe.pass.kernel_pool.set_workers(1);
        probe.pass.warnings.borrow_mut().clear();
        probe.pass.j_rewrite_plans.borrow_mut().clear();
        probe.pass.omega_reports.borrow_mut().clear();
        probe.pass.omega_failure_reports.borrow_mut().clear();
        probe.pass.pending_derived.borrow_mut().clear();
        probe.memos.omega_memo.borrow_mut().clear();
        probe.memos.scope_memo.borrow_mut().clear();
        probe.memos.collection_memo.borrow_mut().clear();
        probe.policy.probe_deadline = limits.timeout.map(|d| std::time::Instant::now() + d);
        probe.policy.probe_max_requests = limits.max_requests;
        probe.policy.probe_requests_made = Some(std::sync::Arc::clone(&reqs));

        let start = std::time::Instant::now();
        let result = {
            let _item = crate::counterexample::CheckedItem::enter(decl);
            if unowned {
                DeclarationsMut(&mut probe).elab_decl_unowned(decl)
            } else {
                probe.elab_decl(decl)
            }
        };
        let elapsed = start.elapsed();
        let tactic_requests = reqs.load(std::sync::atomic::Ordering::Relaxed);
        drop(probe);
        crate::clear_probe_caches();

        let timed_out = result.as_ref().is_err_and(|e| {
            matches!(e, ElabError::Elab { msg, .. } if msg.contains("exceeded the probe time limit"))
        });
        let hit_request_cap = result.as_ref().is_err_and(|e| {
            matches!(e, ElabError::Elab { msg, .. } if msg.contains("requests without finishing"))
        });
        ProbeOutcome { result, elapsed, tactic_requests, timed_out, hit_request_cap }
    }

    /// Prepare a speculative clone positioned at the start of an
    /// `InstanceBody::Block`, resolving its canonical namespace prefix so
    /// `heather probe` can step through and probe `theorem` members inside
    /// `instance` blocks without duplicating instance-lowering logic.
    pub fn begin_probe_instance_block(
        &self,
        inst: &heather_syntax::InstanceDecl,
    ) -> R<ProbeInstanceBlock> {
        let (class, prefix) = crate::traits::Classes(self).instance_block_header(inst)?;
        let mut elab = self.clone();
        elab.policy.gate = None;
        elab.pass.slice_plan = None;
        let _ = elab.pass.module_journal.borrow_mut().take();
        elab.pass.kernel_pool.set_workers(1);
        elab.pass.warnings.borrow_mut().clear();
        elab.pass.j_rewrite_plans.borrow_mut().clear();
        elab.pass.omega_reports.borrow_mut().clear();
        elab.pass.omega_failure_reports.borrow_mut().clear();
        elab.pass.pending_derived.borrow_mut().clear();
        elab.memos.omega_memo.borrow_mut().clear();
        elab.memos.scope_memo.borrow_mut().clear();
        elab.memos.collection_memo.borrow_mut().clear();
        elab.scope.instance_scope.clear();
        Ok(ProbeInstanceBlock {
            elab,
            prefix,
            class,
            inst: inst.clone(),
        })
    }
}

/// Stepwise speculative probe state for `theorem` members inside an
/// `InstanceBody::Block`.
pub struct ProbeInstanceBlock {
    elab: Elaborator,
    prefix: String,
    class: heather_kernel::rc::Rc<crate::traits::ClassInfo>,
    inst: heather_syntax::InstanceDecl,
}

impl ProbeInstanceBlock {
    /// Canonical namespace prefix of the instance (e.g. `Nat::Monoid`).
    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    /// Expand a block member into its full `Decl` (carrying the instance's
    /// type/value/solver parameters and canonical prefix).
    pub fn expanded_member(&self, member: &Decl) -> Decl {
        crate::traits::expand_instance_member(&self.inst, &self.class, &self.prefix, member)
    }

    /// Speculatively probe an already-expanded instance member against the
    /// current member prefix world (including earlier `instance_scope` members).
    pub fn probe_member_speculative(&self, probed_decl: &Decl, limits: ProbeLimits) -> ProbeOutcome {
        self.elab.probe_decl_speculative_mode(probed_decl, limits, true)
    }

    /// Elaborate and commit one original instance member into the temporary
    /// instance-block world so subsequent members can reference it by short
    /// name, returning `(result, elapsed)` for baseline timing.
    pub fn commit_member(&mut self, member: &Decl) -> (R<()>, std::time::Duration) {
        let expanded = self.expanded_member(member);
        self.elab.memos.omega_memo.borrow_mut().clear();
        self.elab.pass.warnings.borrow_mut().clear();
        self.elab.pass.j_rewrite_plans.borrow_mut().clear();
        self.elab.pass.omega_reports.borrow_mut().clear();
        self.elab.pass.omega_failure_reports.borrow_mut().clear();
        let start = std::time::Instant::now();
        let res = DeclarationsMut(&mut self.elab).elab_decl_unowned(&expanded);
        let elapsed = start.elapsed();
        if res.is_ok() {
            ResolutionMut(&mut self.elab).mint_pending();
            self.elab
                .scope
                .instance_scope
                .push((member.name.clone(), expanded.name));
        } else {
            self.elab.pass.pending_derived.borrow_mut().clear();
            self.elab.pass.warnings.borrow_mut().clear();
        }
        (res, elapsed)
    }
}
