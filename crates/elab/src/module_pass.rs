//! A module pass's part of the elaborator: entering a module and elaborating its items in order.

mod opaque;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use heather_syntax::{Decl, Item, Span, parse_file};

use crate::{
    COMMON_MODULE, Elaborator, GroupKind, ItemPlan, LintProfile, PRELUDE_MODULE, R, err,
    item_timing_name, lint, measure_groups, mutual_family, mutual_rec, slice_names, slice_source,
    stats,
};
use crate::datarepr::DataReprMut;
use crate::declarations::{Declarations, DeclarationsMut};
use crate::diagnostics::{ElabError, Warning};
use crate::host::HostMut;
use crate::lifetimes::ContainerDecls;
use crate::module_delta::{Deltas, DeltasMut};
use crate::name_lookup::NameLookup;
use crate::names::{ImportSpec, NameKind, Scope, canonical_module_name, qkey, surface_module_name};
use crate::resolve::ResolutionMut;
use crate::traits::{Classes, ClassesMut};

/// Which items [`ModulePassMut::elab_cyclic_modules_pass`] drives as roots.
#[derive(Clone, Copy)]
pub(crate) enum DemandTargets<'a> {
    /// Every item of every module in the slice.
    All,
    /// Every item of the listed module indices.
    Modules(&'a [usize]),
    /// Only the listed `(mod_idx, orig_item_idx)` targets (and their transitive
    /// demand cones), where `orig_item_idx` indexes the parsed source file
    /// before return-tuple expansion.
    Items(&'a [(usize, usize)]),
}

#[derive(Clone, Copy)]
enum Attempt {
    Demand,
    Edited,
    Isolated,
    Hint(usize),
    Ordered(usize),
    // A required target item after the edit. Try ordered replay only
    // for the built-in value form, then run normally on a miss.
    Registration(usize),
}

// Part of the demand record's source key. A generator named register
// can emit exactly the same events as the built-in form. Only the
// actual dispatch at entry distinguishes them.
const BUILTIN_REGISTER: &str = "\0register\0";

// Match a record to the syntax it came from. The dispatch tag is not
// part of the source text. Ordered replay still checks the complete key
// after resolving the prefix in the live scope.
fn matches_source_slice(
    key: &str, file: &heather_syntax::File, src: &str, i: usize, plan: &ItemPlan,
) -> bool {
    let slice = slice_source(file, src, i, plan);
    key == slice || (matches!(&file.items[i], Item::Prefixed(_))
        && key.strip_suffix(BUILTIN_REGISTER) == Some(slice.as_str()))
}

/// Map historical commits back to current items. Multiple lowered items
/// can share a span. Match their full source keys in the driver as well.
fn proof_schedule(
    records: &[crate::decl_record::DeclRecord],
    change: Option<(usize, isize)>,
    files: &[heather_syntax::File],
    modules: &[(&str, &str, LintProfile)],
    plans: &[ItemPlan],
    by_name: &BTreeMap<String, usize>,
    target: usize,
) -> Option<Vec<(crate::demand_index::ItemId, Attempt)>> {
    use crate::demand_index::ItemId;
    let (changed, shift) = change.unwrap_or((records.len(), 0));
    let edit = records.get(changed);
    let mut starts = HashMap::<(usize, usize), Vec<usize>>::new();
    for (m, file) in files.iter().enumerate() {
        for (i, item) in file.items.iter().enumerate() {
            starts.entry((m, lint::item_span(item).start)).or_default().push(i);
        }
    }
    let mut schedule = Vec::with_capacity(records.len());
    for (ordinal, rec) in records.iter().enumerate() {
        let m = *by_name.get(&rec.module)?;
        let start = if m == target && edit.is_some_and(|e| rec.span_start > e.span_start) {
            rec.span_start.checked_add_signed(shift)?
        } else {
            rec.span_start
        };
        let candidates = starts.get(&(m, start))?;
        let i = if ordinal == changed {
            let edit = edit?;
            if m != target { return None; }
            *candidates.iter().find(|&&i| matches!(&files[m].items[i], Item::Decl(d)
                if d.kind == heather_syntax::DeclKind::Theorem && d.name == edit.item_name))?
        } else if let [only] = candidates.as_slice() {
            *only
        } else {
            *candidates.iter().find(|&&i|
                matches_source_slice(&rec.source, &files[m], modules[m].1, i, &plans[m]))?
        };
        let attempt = if ordinal == changed {
            Attempt::Edited
        } else if ordinal > changed && m == target {
            // Rerun order-sensitive roots without discarding the remaining
            // schedule. A generator can emit a registration too. Check the
            // actual dispatch in this module's scope before replay.
            match &files[m].items[i] {
                Item::Prefixed(_) if rec.source.ends_with(BUILTIN_REGISTER) => Attempt::Registration(ordinal),
                Item::UseInstance(_) | Item::Generate(_) | Item::Prefixed(_) | Item::PrefixedRecord(_) =>
                    Attempt::Demand,
                _ => Attempt::Ordered(ordinal),
            }
        } else {
            Attempt::Ordered(ordinal)
        };
        schedule.push((ItemId { module_idx: m, item_idx: i }, attempt));
    }
    Some(schedule)
}

/// Simple declarations check pending demands before committing anything.
/// Compound items can publish helpers first. So can an ordinary proof that
/// builds a function's equations and induction principle before its body
/// suspends, or synthesizes a class for linked constraints. Roll these
/// bindings back so the retry captures them in its own record.
fn needs_demand_checkpoint(item: &Item, rep: usize, plan: &ItemPlan) -> bool {
    plan.in_group.contains_key(&rep) || !matches!(
        item,
        Item::Decl(d)
            if d.decreases.is_none() && d.partial.is_none() && !d.is_meta
                && !Classes::may_merge_constraints(d)
                && !crate::loops::has_loop(d) && !Declarations::may_demand_principles(d)
    )
}

fn item_plan(file: &heather_syntax::File, is_member: &dyn Fn(&str) -> bool) -> ItemPlan {
    let mut groups = measure_groups(&file.items);
    let mut kinds = vec![GroupKind::Measure; groups.len()];
    for g in mutual_family::inductive_groups(&file.items) {
        groups.push(g);
        kinds.push(GroupKind::Inductive);
    }
    for g in mutual_rec::structural_groups(&file.items, is_member) {
        groups.push(g);
        kinds.push(GroupKind::Structural);
    }
    let mut in_group: HashMap<usize, usize> = HashMap::new();
    for (g, members) in groups.iter().enumerate() {
        for &idx in members {
            in_group.insert(idx, g);
        }
    }
    ItemPlan { groups, kinds, in_group }
}

struct PreparedDemand {
    canon_names: Vec<String>,
    files: Vec<heather_syntax::File>,
    orig_to_expanded: Vec<Vec<usize>>,
    scc_by_name: BTreeMap<String, usize>,
    scopes: Vec<Scope>,
    plans: Vec<ItemPlan>,
    all_scc_inductive_members: BTreeSet<String>,
    container_decls_per_mod: Vec<ContainerDecls>,
    reexporters_of: BTreeMap<crate::demand_index::ItemId, Vec<(usize, String, String)>>,
}

impl PreparedDemand {
    fn from_files(
        elab: &Elaborator, canon_names: Vec<String>, files: Vec<heather_syntax::File>,
        orig_to_expanded: Vec<Vec<usize>>, scopes: Vec<Scope>, demand_index: &crate::demand_index::DemandIndex,
        all_scc_inductive_members: BTreeSet<String>,
    ) -> Self {
        use crate::demand_index::ItemId;
        let k = files.len();
        let mut plans: Vec<ItemPlan> = Vec::with_capacity(k);
        let mut container_decls_per_mod: Vec<ContainerDecls> = Vec::with_capacity(k);
        for file in &files {
            let plan = item_plan(file, &|n| all_scc_inductive_members.contains(n) || elab.lookup_member(n).is_some());
            let cdecls = file
                .items
                .iter()
                .enumerate()
                .filter_map(|(i, it)| match it {
                    Item::Decl(d) => Some((d.name.clone(), d.decreases.is_some(), i)),
                    Item::Prefixed(p) => Some((p.decl.name.clone(), false, i)),
                    _ => None,
                })
                .collect();
            plans.push(plan);
            container_decls_per_mod.push(cdecls);
        }

        let mut reexporters_of: BTreeMap<ItemId, Vec<(usize, String, String)>> = BTreeMap::new();
        for facade_idx in 0..k {
            for (sym_name, entry) in &demand_index.modules[facade_idx].exported {
                if entry.origin.item.module_idx != facade_idx {
                    reexporters_of
                        .entry(entry.origin.item)
                        .or_default()
                        .push((
                            facade_idx,
                            entry.origin.origin_module.clone(),
                            sym_name.clone(),
                        ));
                }
            }
        }

        Self {
            canon_names, files, orig_to_expanded, scc_by_name: demand_index.by_name.clone(),
            scopes, plans, all_scc_inductive_members, container_decls_per_mod, reexporters_of,
        }
    }
}

struct PrefixState {
    world: crate::session::SemanticImage,
    // Ordinals whose complete dependency maps were validated as identity
    // maps into this immutable world. Discarded with the checkpoint.
    binding_len: usize,
    fixed_deps: BTreeSet<usize>,
    index: std::sync::Arc<crate::demand_index::DemandIndex>,
    statuses: Vec<Vec<crate::demand::ItemStatus>>,
    warnings: Vec<Vec<Warning>>,
    usage: Vec<crate::import_usage::ImportUsage>,
    records: Vec<crate::decl_record::DeclRecord>,
    remaining: Vec<(crate::demand_index::ItemId, Attempt)>,
}

/// A fully replayed prefix of a verified proof schedule. No pending
/// workers, gate verdicts, driver stacks or request policy survive here.
pub struct ProofPrefix {
    initial: heather_kernel::rc::Rc<crate::CommittedWorld>,
    sources: Vec<(String, String, LintProfile)>,
    prepared: PreparedDemand,
    state: PrefixState,
    // Primed states share one prepared graph and source snapshot. They
    // can check an isolated item but have no driver log to resume.
    alternatives: Vec<PrefixState>,
}

impl ProofPrefix {
    fn same_inputs(&self, elab: &Elaborator, modules: &[(&str, &str, LintProfile)], target: usize) -> bool {
        heather_kernel::rc::Rc::ptr_eq(&self.initial, &elab.committed)
            && modules.len() == self.sources.len()
            && self.sources.iter().zip(modules).enumerate().all(|(i, ((name, text, profile), &(n, s, p)))|
                name == n && *profile == p && (i == target || text == s))
    }

    fn same_plan(&self, elab: &Elaborator, target: usize, file: &heather_syntax::File) -> bool {
        let prep = &self.prepared;
        let old = &prep.plans[target];
        let plan = item_plan(file, &|n| prep.all_scc_inductive_members.contains(n) || elab.lookup_member(n).is_some());
        file.items.len() == prep.files[target].items.len()
            && plan.groups == old.groups && plan.kinds == old.kinds
            && crate::demand_index::DemandIndex::induction_heads(file) == self.state.index.modules[target].induction_heads
    }

    fn refresh(&mut self, elab: &Elaborator, modules: &[(&str, &str, LintProfile)], target: usize) -> Option<()> {
        if self.state.records.is_empty() || !self.same_inputs(elab, modules, target) { return None; }
        // The provider proved the old and new sources differ only within
        // this body. Check the two body-sensitive parts of the static pass
        // as well. In particular a new recursive call can merge groups.
        let mut file = parse_file(modules[target].1).ok()?;
        crate::return_tuples::expand(&mut file.items).ok()?;
        if !self.same_plan(elab, target, &file) { return None; }
        self.prepared.files[target] = file;
        Some(())
    }
}

/// Snapshot captured immediately before a module/SCC Phase A item loop when
/// Stage 3 parallel leaf theorem deferral is enabled, allowing Phase C to roll
/// back and run a per-theorem serial retry pass reusing verified Phase B proofs.
struct RetryRollbackState {
    pass_cp: crate::session::ModulePassCheckpoint,
    base_psi_len: usize,
    info_len: usize,
    emission_len: usize,
    container_decls: ContainerDecls,
    unfold_refusals: HashMap<String, String>,
    recursions: HashMap<String, (heather_kernel::rc::Rc<Decl>, crate::branch_equations::Recursion)>,
    slice_plan: Option<crate::module_delta::SlicePlan>,
    deferred_unseals_len: usize,
    deferred_glued_len: usize,
}

impl RetryRollbackState {
    fn capture(elab: &Elaborator) -> Self {
        let (deferred_unseals_len, deferred_glued_len) = elab
            .pass
            .module_journal
            .borrow()
            .as_ref()
            .map_or((0, 0), |j| (j.deferred_unseals.len(), j.deferred_glued.len()));
        Self {
            pass_cp: elab.module_pass_checkpoint(),
            base_psi_len: elab.psi.bindings.len(),
            info_len: elab.policy.info.as_ref().map_or(0, |v| v.borrow().len()),
            emission_len: elab
                .policy
                .emission_findings
                .as_ref()
                .map_or(0, |v| v.borrow().len()),
            container_decls: elab.pass.container_decls.borrow().clone(),
            unfold_refusals: elab.pass.unfold_refusals.borrow().clone(),
            recursions: elab.pass.recursions.borrow().clone(),
            slice_plan: elab.pass.slice_plan.clone(),
            deferred_unseals_len,
            deferred_glued_len,
        }
    }

    fn restore(self, elab: &mut Elaborator) {
        stats::truncate_rows(elab.restore_demand_attempt(self.pass_cp));
        if let Some(info) = elab.policy.info.as_ref() {
            info.borrow_mut().truncate(self.info_len);
        }
        if let Some(em) = elab.policy.emission_findings.as_ref() {
            em.borrow_mut().truncate(self.emission_len);
        }
        *elab.pass.container_decls.borrow_mut() = self.container_decls;
        *elab.pass.unfold_refusals.borrow_mut() = self.unfold_refusals;
        *elab.pass.recursions.borrow_mut() = self.recursions;
        elab.pass.slice_plan = self.slice_plan;
        if let Some(journal) = elab.pass.module_journal.borrow_mut().as_mut() {
            journal.deferred_unseals.truncate(self.deferred_unseals_len);
            journal.deferred_glued.truncate(self.deferred_glued_len);
        }
    }
}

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
        crate::counterexample::reset_budget();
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
            Item::UseInstance(u) => self.elab_use_instance(u),
            Item::Import(_) => Ok(()),
        };
        self.pass.decl_visibility.set(prev_vis);
        res
    }

    /// Elaborate a module-scoped `use instance path;` declaration
    /// (`issues/scoped-instance-installation.md`): resolves `path` to a
    /// global declaration, checks that its conclusion is a registered class
    /// dictionary type, and records it for this module only (non-transitively).
    fn elab_use_instance(&mut self, item: &heather_syntax::UseInstanceItem) -> R<()> {
        let Some(key) = NameLookup(self).key_of_kinds(&item.target, &[NameKind::Global]) else {
            return err(
                format!(
                    "unknown declaration `{}` in `use instance`",
                    item.target
                ),
                item.target_span,
            );
        };
        let Some(info) = self.names.global(&key) else {
            return err(
                format!(
                    "`{}` is not a value or function declaration in `use instance`",
                    item.target
                ),
                item.target_span,
            );
        };
        let abs = info.abs as usize;
        let Some(heather_kernel::term::GlobalBinding::Tm { ty, .. }) = self.psi.bindings.get(abs) else {
            return err(
                format!(
                    "`{}` is not a term declaration in `use instance`",
                    item.target
                ),
                item.target_span,
            );
        };
        let mut cur: &heather_kernel::term::Type = ty;
        let mut binders = 0usize;
        loop {
            match cur {
                heather_kernel::term::Type::UPi { body, .. }
                | heather_kernel::term::Type::TyPi { body, .. }
                | heather_kernel::term::Type::CtxPi { body, .. } => {
                    binders += 1;
                    cur = body;
                }
                heather_kernel::term::Type::Pi { cod, .. } => {
                    binders += 1;
                    cur = cod;
                }
                _ => break,
            }
        }
        let delta = self.psi.bindings.len().saturating_sub(abs) as u32;
        let conclusion_here = cur.shift_global(delta);
        let unspelled = self.unspell_here(&conclusion_here);
        let target = unspelled.as_ref().unwrap_or(&conclusion_here);
        let ind = self.tag_of(target).or_else(|| {
            if binders == 0 {
                self.whnf(&crate::context::Cx::empty(), target, item.target_span).ok().and_then(|w| {
                    let u = self.unspell_here(&w);
                    self.tag_of(u.as_ref().unwrap_or(&w))
                })
            } else {
                None
            }
        });
        let Some(ind) = ind else {
            return err(
                format!(
                    "`use instance {}` requires a declaration returning a class dictionary \
                     (issues/scoped-instance-installation.md)",
                    item.target
                ),
                item.span,
            );
        };
        let class_key = crate::names::qkey(&ind.scope.module, &ind.name);
        if !self.traits.has_class(&class_key) {
            return err(
                format!(
                    "`use instance {}` returns `{}`, which is not a registered class \
                     (issues/scoped-instance-installation.md)",
                    item.target, ind.name
                ),
                item.span,
            );
        }
        let module = self.names.module().to_string();
        DeltasMut(self).semantic_commit_use_instance(module, class_key, key);
        Ok(())
    }

    /// Run `f` with the kernel gate inline, restoring the configured width
    /// afterwards. The pool is quiescent at both ends: the fallback is entered
    /// only after a join, and the inline pass queues nothing.
    pub(crate) fn serially<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let width = self.pass.kernel_pool.workers();
        let thm_width = self.pass.theorem_workers;
        self.pass.kernel_pool.set_workers(1);
        self.pass.theorem_workers = 1;
        // The discarded pass's verdicts become answerable exactly here, for
        // exactly this pass (§5.2).
        self.pass.kernel_replay.arm();
        let out = f(self);
        self.pass.kernel_replay.finish();
        self.pass.theorem_workers = thm_width;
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
        let retry_cp = crate::parallel_theorems::can_defer_leaf_theorems(self)
            .then(|| RetryRollbackState::capture(self));
        let mut old_item_psi: Option<HashMap<(usize, usize), (usize, usize)>> =
            retry_cp.as_ref().map(|_| HashMap::new());
        let ext_extends = self.traits.class_extends_edges();
        let demand_ctx =
            crate::demand::DemandContext::for_file_with_extends(module, &file, &ext_extends);
        let prev_demand = self.pass.demand.replace(heather_kernel::rc::Rc::clone(&demand_ctx));
        let mut out_of_order = false;
        let mut deferred_leaves: Vec<crate::parallel_theorems::DeferredLeafTheorem> = Vec::new();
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
                &mut deferred_leaves,
                &mut old_item_psi,
                None,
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
        self.pass.container_decls.take();

        if !deferred_leaves.is_empty() && !self.pass.kernel_pool.poll_failed() {
            let cfg = crate::parallel_theorems::WorkerConfig::capture(
                self,
                std::sync::Arc::clone(&demand_ctx.index),
            );
            let items: Vec<&Item> = deferred_leaves
                .iter()
                .map(|j| &file.items[j.item_idx])
                .collect();
            let lint_srcs: Vec<&lint::Source<'_>> = vec![&lint_source; deferred_leaves.len()];
            let frozen_world = heather_kernel::rc::Rc::clone(&self.committed);
            let outcomes = crate::parallel_theorems::run_leaf_theorems_parallel(
                &frozen_world,
                &deferred_leaves,
                &items,
                &lint_srcs,
                &cfg,
                self.theorem_workers(),
            );
            let mut first_failed: Option<(&crate::parallel_theorems::DeferredLeafTheorem, &crate::parallel_theorems::LeafTheoremStatus)> = None;
            let mut any_fallback = false;
            for (job, outcome) in deferred_leaves.iter().zip(&outcomes) {
                match &outcome.status {
                    crate::parallel_theorems::LeafTheoremStatus::Ok(_) => {}
                    crate::parallel_theorems::LeafTheoremStatus::NeedsSerialFallback(_) => {
                        any_fallback = true;
                    }
                    crate::parallel_theorems::LeafTheoremStatus::Failed(_)
                    | crate::parallel_theorems::LeafTheoremStatus::Panicked => {
                        if first_failed.is_none() {
                            first_failed = Some((job, &outcome.status));
                        }
                    }
                }
            }
            if let Some((job, status)) = first_failed {
                drop(frozen_world);
                let _ = self.join_kernel_gate();
                *deferred_failed = true;
                return match status {
                    crate::parallel_theorems::LeafTheoremStatus::Failed(e) => Err(e.clone()),
                    crate::parallel_theorems::LeafTheoremStatus::Panicked => err(
                        format!("internal: leaf theorem worker panicked while checking `{}`", job.name),
                        job.span,
                    ),
                    _ => unreachable!(),
                };
            }
            if any_fallback {
                if let Some(e) = self.join_kernel_gate() {
                    drop(frozen_world);
                    *deferred_failed = true;
                    return Err(e);
                }
                let Some(cp) = retry_cp else {
                    drop(frozen_world);
                    *deferred_failed = true;
                    return err(
                        "internal: replaying deferred leaf theorem serially",
                        deferred_leaves[0].span,
                    );
                };
                let base_psi_len = cp.base_psi_len;
                let mut retry_plan = crate::parallel_theorems::RetryPlan::new(
                    frozen_world,
                    old_item_psi.unwrap_or_default(),
                    base_psi_len,
                    deferred_leaves,
                    outcomes,
                );
                cp.restore(self);
                let prev_thm = self.pass.theorem_workers;
                self.pass.theorem_workers = 1;
                let prev_kw = self.pass.kernel_pool.swap_width(1);
                self.pass.kernel_replay.arm();
                let retry_demand = crate::demand::DemandContext::for_file_with_extends(
                    module,
                    &file,
                    &ext_extends,
                );
                let retry_prev_demand = self
                    .pass
                    .demand
                    .replace(heather_kernel::rc::Rc::clone(&retry_demand));
                let mut retry_out_of_order = false;
                let mut no_deferred = Vec::new();
                let mut no_old_psi = None;
                let mut retry_res = Ok(());
                for idx in 0..file.items.len() {
                    if let Err(e) = self.elab_item_demand(
                        module,
                        &file,
                        src,
                        idx,
                        &plan,
                        &lint_source,
                        &retry_demand,
                        &mut retry_out_of_order,
                        &mut no_deferred,
                        &mut no_old_psi,
                        Some(&mut retry_plan),
                        deferred_failed,
                    ) {
                        retry_res = Err(e);
                        break;
                    }
                }
                self.pass.demand = retry_prev_demand;
                self.pass.container_decls.take();
                self.pass.kernel_replay.finish();
                self.pass.kernel_pool.swap_width(prev_kw);
                self.pass.theorem_workers = prev_thm;
                return retry_res;
            }
            drop(frozen_world);
            drop(retry_cp);
            if loop_res.is_ok() {
                crate::parallel_theorems::commit_single_file_outcomes(
                    self,
                    &deferred_leaves,
                    outcomes,
                );
            }
        }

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
        deferred_leaves: &mut Vec<crate::parallel_theorems::DeferredLeafTheorem>,
        old_item_psi: &mut Option<HashMap<(usize, usize), (usize, usize)>>,
        mut retry_plan: Option<&mut crate::parallel_theorems::RetryPlan>,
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
            ItemStatus::Committed | ItemStatus::Poisoned => {
                // Preserve 1-to-1 slice indexing for non-first mutual group
                // members when items elaborate in source order (`slice_replay`).
                if rep != idx && !*out_of_order {
                    let item = &file.items[idx];
                    let span = lint::item_span(item);
                    let src_slice = slice_source(file, src, idx, plan);
                    let forced = DeltasMut(self).slice_forced(&slice_names(file, idx, plan));
                    let slice_mark = Deltas(self).slice_begin();
                    let unsealing = heather_kernel::unseal::Recording::start();
                    let gluing = heather_kernel::withheld::Recording::start();
                    if !forced
                        && DeltasMut(self).try_replay_slice(
                            idx,
                            &src_slice,
                            span.start,
                            item_is_inert(item, idx, plan),
                        )
                    {
                        if let Some(mark) = slice_mark {
                            DeltasMut(self).slice_end(
                                mark,
                                src_slice,
                                span.start,
                                true,
                                unsealing.finish(),
                                gluing.finish(),
                            );
                        }
                    } else if let Some(mark) = slice_mark {
                        DeltasMut(self).slice_elaborated();
                        DeltasMut(self).slice_end(
                            mark,
                            src_slice,
                            span.start,
                            false,
                            unsealing.finish(),
                            gluing.finish(),
                        );
                    }
                }
                return Ok(());
            }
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
            let psi_before = self.psi.bindings.len();
            let slice_mark = Deltas(self).slice_begin();
            let unsealing = heather_kernel::unseal::Recording::start();
            let gluing = heather_kernel::withheld::Recording::start();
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
                        gluing.finish(),
                    );
                }
                let psi_after = self.psi.bindings.len();
                if let Some(map) = old_item_psi.as_mut() {
                    map.insert((0, rep), (psi_before, psi_after));
                }
                if let Some(retry) = retry_plan.as_deref_mut() {
                    retry.record_item_committed(self, 0, rep, psi_before, psi_after);
                }
                demand_ctx.mark_committed(&members);
                return Ok(());
            }
        }

        let needs_checkpoint = needs_demand_checkpoint(item, rep, plan);

        demand_ctx.push_active(&members, name.clone(), span);
        loop {
            demand_ctx.take_pending();
            self.memos.omega_memo.borrow_mut().clear();
            // Import usage spans this whole module. Discard only events
            // from suspended attempts, just as the full checkpoint does.
            let checkpoint = needs_checkpoint.then(|| self.module_pass_checkpoint());
            let simple_marks = (!needs_checkpoint).then(|| {
                (
                    self.pass.warnings.borrow().len(),
                    self.pass.omega_reports.borrow().len(),
                    self.pass.omega_failure_reports.borrow().len(),
                    self.pass.import_usage.borrow().len(),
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
            let psi_before_item = self.psi.bindings.len();
            let slice_mark = Deltas(self).slice_begin();
            // Every sealed proof the item opens, here or in its kernel
            // checks, is charged to its slice (`issues/theorem-witness-unfolding.md`).
            let unsealing = heather_kernel::unseal::Recording::start();
            let gluing = heather_kernel::withheld::Recording::start();
            let warn_mark = self.pass.warnings.borrow().len();
            let omega_mark = self.pass.omega_reports.borrow().len();
            if let Some(retry) = retry_plan.as_deref_mut()
                && let Item::Decl(decl) = item
                && retry.has_preproved(0, rep)
            {
                self.pass.container_at.set(rep);
                if let Some((warns, mut mapped_unsealed, mut mapped_glued)) =
                    retry.try_commit_preproved_leaf(self, 0, rep, item, decl, demand_ctx)
                {
                    #[cfg(feature = "value-metrics")]
                    if let Some(metrics) = &self.policy.value_metrics {
                        metrics.set_current_item(None);
                    }
                    drop(_item_scope);
                    self.pass.warnings.borrow_mut().extend(warns);
                    mapped_unsealed.extend(unsealing.finish());
                    mapped_unsealed.sort_unstable();
                    mapped_unsealed.dedup();
                    mapped_glued.extend(gluing.finish());
                    mapped_glued.sort_unstable();
                    mapped_glued.dedup();
                    if let Some(mark) = slice_mark {
                        DeltasMut(self).slice_elaborated();
                        DeltasMut(self).slice_end(
                            mark,
                            slice_source,
                            slice_start,
                            false,
                            mapped_unsealed,
                            mapped_glued,
                        );
                    }
                    demand_ctx.pop_active(&members, ItemStatus::Committed);
                    return Ok(());
                }
            }
            let mut deferred_outcome = None;
            if crate::parallel_theorems::can_defer_leaf_theorems(self)
                && crate::parallel_theorems::is_leaf_theorem_item(item, rep, plan)
                && let Item::Decl(decl) = item
                && !crate::parallel_theorems::body_mentions_unvisited_item(
                    demand_ctx, module, decl,
                )
            {
                self.pass.container_at.set(rep);
                match crate::parallel_theorems::ParallelTheoremsMut(self).try_defer_leaf_theorem(
                    deferred_leaves.len(),
                    0,
                    module,
                    rep,
                    item,
                    decl,
                    demand_ctx,
                    warn_mark,
                ) {
                    crate::parallel_theorems::StmtDeferOutcome::Deferred(mut job) => {
                        #[cfg(feature = "value-metrics")]
                        if let Some(metrics) = &self.policy.value_metrics {
                            metrics.set_current_item(None);
                        }
                        drop(_item_scope);
                        if let Some(map) = old_item_psi.as_mut() {
                            map.insert((0, rep), (psi_before_item, self.psi.bindings.len()));
                        }
                        let unsealed_phase_a = unsealing.finish();
                        let glued_phase_a = gluing.finish();
                        if let Some(mark) = slice_mark {
                            DeltasMut(self).slice_elaborated();
                            DeltasMut(self).slice_end(
                                mark,
                                slice_source,
                                slice_start,
                                false,
                                unsealed_phase_a,
                                glued_phase_a,
                            );
                            job.slice_idx = self
                                .pass
                                .module_journal
                                .borrow()
                                .as_ref()
                                .and_then(|j| j.items.len().checked_sub(1));
                        }
                        deferred_leaves.push(job);
                        demand_ctx.pop_active(&members, ItemStatus::Committed);
                        return Ok(());
                    }
                    crate::parallel_theorems::StmtDeferOutcome::NotDeferrable => {}
                    crate::parallel_theorems::StmtDeferOutcome::PendingDemand => {
                        deferred_outcome = Some(err("internal: pending demand", span));
                    }
                    crate::parallel_theorems::StmtDeferOutcome::Failed(e) => {
                        deferred_outcome = Some(Err(e));
                    }
                }
            }
            let r = match deferred_outcome {
                Some(r) => r,
                None => self.elab_item_at(file, rep, item, plan),
            };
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

            if let Some(need) = demand_ctx.take_pending_after(r.is_err()) {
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
                    stats::suspend_item(self.restore_demand_attempt(cp));
                } else if let Some((w, o, of, imports, rows)) = simple_marks {
                    self.pass.warnings.borrow_mut().truncate(w);
                    self.pass.omega_reports.borrow_mut().truncate(o);
                    self.pass.omega_failure_reports.borrow_mut().truncate(of);
                    self.pass.import_usage.borrow_mut().truncate(imports);
                    self.pass.pending_derived.borrow_mut().clear();
                    self.attempt = crate::attempt::DeclAttempt::default();
                    self.scope = crate::lifetimes::DynamicScope::default();
                    stats::suspend_item(rows);
                }
                match need {
                    DemandNeed::Items(targets) => {
                        if !*out_of_order {
                            *out_of_order = true;
                            DeltasMut(self).slices_out_of_order();
                        }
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
                                deferred_leaves,
                                old_item_psi,
                                retry_plan.as_deref_mut(),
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
                    gluing.finish(),
                );
            }
            let psi_after_item = self.psi.bindings.len();
            if let Some(map) = old_item_psi.as_mut() {
                map.insert((0, rep), (psi_before_item, psi_after_item));
            }
            if let Some(retry) = retry_plan.as_deref_mut() {
                retry.record_item_committed(self, 0, rep, psi_before_item, psi_after_item);
            }
            demand_ctx.pop_active(&members, ItemStatus::Committed);
            return Ok(());
        }
    }

    /// Elaborate a mutually-importing SCC of `(module_name, src, lint_profile)`
    /// modules together with cross-file order-independent demand resolution
    /// (`docs/language/package-order-independence-design.md` §4, §9 Stage 1c).
    ///
    /// Returns per-module warnings (each with spans indexing into that module's
    /// `src`), or `(failing_mod_idx, err)` on error.
    pub(crate) fn elab_cyclic_modules_pass(
        &mut self,
        modules: &[(&str, &str, LintProfile)],
        targets: DemandTargets<'_>,
        mut provider: Option<&mut dyn crate::decl_record::DeclReplayProvider>,
        capture_records: bool,
        deferred_failed: &mut bool,
    ) -> Result<crate::decl_record::CyclicElabOutcome, (usize, ElabError)> {
        use crate::decl_record::CyclicElabOutcome;
        use crate::demand::DemandContext;

        // A cyclic pass builds its item plans directly, without begin_container.
        crate::counterexample::reset_budget();
        let k = modules.len();
        if k == 0 {
            return Ok(CyclicElabOutcome {
                warnings: Vec::new(),
                scopes: Vec::new(),
                reexport_aliases: Vec::new(),
                records: Vec::new(),
                replayed_items: 0,
                elaborated_items: 0,
                has_dynamic_items: false,
            });
        }

        let resident = match (targets, provider.as_deref_mut()) {
            (DemandTargets::Modules([t]), Some(p)) if capture_records => p.proof_prefix().map(|_| *t),
            _ => None,
        };
        let prime = match (targets, provider.as_deref_mut()) {
            (DemandTargets::Modules([t]), Some(p)) if capture_records && resident.is_none() =>
                p.prime_proofs().map(|slot| { *slot = None; *t }),
            _ => None,
        };
        let mut candidates = Vec::new();
        let initial = resident.or(prime).map(|_| heather_kernel::rc::Rc::clone(&self.committed));
        let saved = resident.and_then(|t| {
            let p = provider.as_deref_mut()?;
            let mut saved = p.proof_prefix()?.take()?;
            saved.refresh(self, modules, t)?;
            p.checkpoint_bindings(true);
            Some(saved)
        });
        let (mut prepared, demand_ctx, mut checkpoint) = if let Some(saved) = saved {
            let state = saved.state;
            self.return_to(&state.world);
            let ctx = DemandContext::resume(state.index.clone(), state.statuses.clone());
            (saved.prepared, ctx, Some(state))
        } else {
            let (prepared, ctx) = self.prepare_demand(modules)?;
            (prepared, ctx, None)
        };

        // A resumed suffix must never roll back to an empty demand context
        // over a populated world during parallel leaf fallback.
        let width = self.pass.theorem_workers;
        if checkpoint.is_some() { self.pass.theorem_workers = 1; }
        let result = self.drive_demand(
            modules, targets, &mut provider, capture_records, deferred_failed,
            &mut prepared, demand_ctx.clone(), resident, &mut checkpoint, prime, &mut candidates,
        );
        self.pass.theorem_workers = width;
        if let (Ok(outcome), DemandTargets::Modules([target]), Some(p)) = (&result, targets, provider.as_deref_mut())
            && let Some(slot) = p.proof_index(&outcome.records)
        {
            let _store = stats::guard(stats::Timer::DeclStore);
            *slot = opaque::image::encode(&prepared, &demand_ctx.index, modules, *target, outcome);
        }
        if let (Some(initial), Some(p)) = (initial, provider) {
            let save = if prime.is_some() && result.is_ok() {
                candidates.pop().zip(p.prime_proofs())
            } else {
                checkpoint.zip(p.proof_prefix())
            };
            if let Some((state, slot)) = save {
                *slot = Some(ProofPrefix {
                    initial, state, prepared, alternatives: candidates,
                    sources: modules.iter().map(|&(n, s, l)| (n.to_owned(), s.to_owned(), l)).collect(),
                });
            }
        }
        result
    }

    fn prepare_demand(
        &mut self, modules: &[(&str, &str, LintProfile)],
    ) -> Result<(PreparedDemand, heather_kernel::rc::Rc<crate::demand::DemandContext>), (usize, ElabError)> {
        use crate::demand::DemandContext;
        use crate::demand_index::{DemandIndex, ItemId};
        let k = modules.len();
        // Phase 1: parse all SCC files and expand return tuples.
        let mut canon_names: Vec<String> = Vec::with_capacity(k);
        let mut files: Vec<heather_syntax::File> = Vec::with_capacity(k);
        let mut orig_to_expanded: Vec<Vec<usize>> = Vec::with_capacity(k);
        let mut scc_by_name: BTreeMap<String, usize> = BTreeMap::new();
        for (mod_idx, &(raw_name, src, _)) in modules.iter().enumerate() {
            let mut file = stats::timed(stats::Timer::Parse, || parse_file(src))
                .map_err(|e| (mod_idx, ElabError::from(e)))?;
            let orig_len = file.items.len();
            crate::return_tuples::expand(&mut file.items).map_err(|e| (mod_idx, e))?;
            let mapping = if file.items.len() == orig_len {
                (0..orig_len).collect()
            } else {
                file.items
                    .iter()
                    .enumerate()
                    .filter_map(|(i, it)| {
                        if matches!(it, Item::Inductive(d) if d.name.contains("#ret")) {
                            None
                        } else {
                            Some(i)
                        }
                    })
                    .collect()
            };
            orig_to_expanded.push(mapping);
            let canon = canonical_module_name(raw_name);
            scc_by_name.insert(canon.clone(), mod_idx);
            canon_names.push(canon);
            files.push(file);
        }

        // Phase 2: collect implicit imports (in-SCC written paths + in-SCC `common`)
        // for `DemandIndex::build_with_external`.
        let common_scc = scc_by_name.get(COMMON_MODULE).copied();
        let mut implicit_imports: Vec<Vec<usize>> = vec![Vec::new(); k];
        let mut written_paths_per_mod: Vec<Vec<String>> = vec![Vec::new(); k];
        for mod_idx in 0..k {
            let cur = &canon_names[mod_idx];
            let src = modules[mod_idx].1;
            let mut direct_ordinary: BTreeSet<String> = BTreeSet::new();
            let mut direct_tactics: BTreeSet<String> = BTreeSet::new();
            let mut short_quals: BTreeSet<String> = BTreeSet::new();
            for item in &files[mod_idx].items {
                let Item::Import(imp) = item else { continue };
                let Ok(imp_mod) = crate::names::resolve_relative_module_name(cur, &imp.module) else {
                    continue;
                };
                if imp.tactic {
                    direct_tactics.insert(imp_mod);
                } else {
                    if let Some((a, _)) = &imp.alias {
                        short_quals.insert(a.clone());
                    } else {
                        short_quals.insert(crate::names::module_leaf(&imp_mod).to_string());
                    }
                    direct_ordinary.insert(imp_mod);
                }
            }
            if let Some(c_idx) = common_scc
                && c_idx != mod_idx
                && !direct_ordinary.contains(COMMON_MODULE)
            {
                implicit_imports[mod_idx].push(c_idx);
            }
            for raw_path in heather_syntax::written_paths(src) {
                let mut candidate: &str = &raw_path;
                loop {
                    if let Some(canon) = crate::names::resolve_relative_prefix(cur, candidate) {
                        if !candidate.contains("::")
                            && candidate != "self"
                            && candidate != "super"
                            && short_quals.contains(&canon)
                        {
                            break;
                        }
                        if canon != *cur {
                            if let Some(&target_idx) = scc_by_name.get(&canon) {
                                let pkg_ok = !files[target_idx].pkg_private
                                    || crate::names::package_of(&canon)
                                        == crate::names::package_of(cur);
                                if pkg_ok
                                    && !direct_ordinary.contains(&canon)
                                    && !direct_tactics.contains(&canon)
                                    && !written_paths_per_mod[mod_idx].contains(&canon)
                                {
                                    written_paths_per_mod[mod_idx].push(canon);
                                    if !implicit_imports[mod_idx].contains(&target_idx) {
                                        implicit_imports[mod_idx].push(target_idx);
                                    }
                                }
                                break;
                            }
                            if self.names.has_module(&canon) {
                                let pkg_ok = !self.names.is_pkg_private_module(&canon)
                                    || crate::names::package_of(&canon)
                                        == crate::names::package_of(cur);
                                if pkg_ok
                                    && !direct_ordinary.contains(&canon)
                                    && !direct_tactics.contains(&canon)
                                    && !written_paths_per_mod[mod_idx].contains(&canon)
                                {
                                    written_paths_per_mod[mod_idx].push(canon);
                                }
                                break;
                            }
                        }
                    }
                    match candidate.rsplit_once("::") {
                        Some((shorter, _)) => candidate = shorter,
                        None => break,
                    }
                }
            }
        }

        // Phase 3: build the cross-file static symbol table, monotone visibility
        // fixpoint, and syntactic registry head index.
        let file_refs: Vec<(&str, &heather_syntax::File)> = canon_names
            .iter()
            .zip(&files)
            .map(|(n, f)| (n.as_str(), f))
            .collect();
        let demand_index = DemandIndex::build_with_external(
            &file_refs,
            &implicit_imports,
            |m| self.names.has_module(m),
        )?;

        // Phase 4: construct every SCC module's `Scope` and pre-register all K
        // scopes in `self.names` before interleaving item elaboration.
        self.names.finish_layer();
        let mut scopes: Vec<Scope> = Vec::with_capacity(k);
        for mod_idx in 0..k {
            let scope = self
                .build_scc_scope(
                    mod_idx,
                    &canon_names[mod_idx],
                    &files[mod_idx],
                    &written_paths_per_mod[mod_idx],
                    &scc_by_name,
                    &demand_index,
                )
                .map_err(|e| (mod_idx, e))?;
            scopes.push(scope);
        }
        for scope in &scopes {
            self.names.register_module_scope(scope.clone());
        }
        // Propagate already-committed external re-export aliases across in-SCC
        // `export import` / `export M::{...}` edges to a fixpoint.
        self.propagate_scc_reexports(&canon_names, &demand_index);

        // Validate listed imports/re-exports targeting in-SCC modules that had
        // external re-exports (deferred by `DemandIndex` Phase 5).
        for mod_idx in 0..k {
            let cur = &canon_names[mod_idx];
            for imp in &demand_index.modules[mod_idx].imports {
                if imp.tactic || imp.whole {
                    continue;
                }
                let target = &demand_index.modules[imp.target];
                for (name, nspan) in &imp.listed {
                    if target.exported.contains_key(name)
                        || self.names.declares(&target.name, name)
                        || !target.generators.is_empty()
                    {
                        continue;
                    }
                    // Also allow matching prefix hooks (`f::program`).
                    if target
                        .prefix_hooks
                        .keys()
                        .any(|stem| name == stem || name.starts_with(&format!("{stem}::")))
                    {
                        continue;
                    }
                    let _ = cur;
                    return Err((
                        mod_idx,
                        ElabError::Elab {
                            msg: format!(
                                "`{}` declares no `{name}`",
                                surface_module_name(&imp.target_name)
                            ),
                            span: *nspan,
                        },
                    ));
                }
            }
        }

        // Phase 5: precompute `ItemPlan`, `container_decls`, and reverse
        // re-exporter map (`ItemId -> [(facade_idx, origin_mod, sym_name)]`).
        let mut all_scc_inductive_members: BTreeSet<String> = BTreeSet::new();
        for file in &files {
            for g in mutual_family::inductive_groups(&file.items) {
                for idx in g {
                    if let Item::Inductive(d) = &file.items[idx] {
                        all_scc_inductive_members.insert(d.name.clone());
                    }
                }
            }
        }
        let mut demand_index = demand_index;
        demand_index.seed_external_class_extends(&self.traits.class_extends_edges());
        let item_counts: Vec<usize> = files.iter().map(|f| f.items.len()).collect();
        let demand_ctx = DemandContext::for_modules(demand_index, &item_counts);
        for (mod_idx, file) in files.iter().enumerate() {
            for (item_idx, item) in file.items.iter().enumerate() {
                if matches!(item, Item::Import(_)) {
                    demand_ctx.mark_committed(&[ItemId { module_idx: mod_idx, item_idx }]);
                }
            }
        }

        Ok((PreparedDemand::from_files(self, canon_names, files, orig_to_expanded, scopes,
            &demand_ctx.index, all_scc_inductive_members), demand_ctx))
    }

    #[allow(clippy::too_many_arguments)]
    fn drive_demand(
        &mut self,
        modules: &[(&str, &str, LintProfile)],
        targets: DemandTargets<'_>,
        provider: &mut Option<&mut dyn crate::decl_record::DeclReplayProvider>,
        capture_records: bool,
        deferred_failed: &mut bool,
        prepared: &mut PreparedDemand,
        demand_ctx: heather_kernel::rc::Rc<crate::demand::DemandContext>,
        resident: Option<usize>,
        checkpoint: &mut Option<PrefixState>,
        prime: Option<usize>,
        candidates: &mut Vec<PrefixState>,
    ) -> Result<crate::decl_record::CyclicElabOutcome, (usize, ElabError)> {
        use crate::decl_record::{CyclicElabOutcome, DeclRecord};
        use crate::demand::DemandContext;
        use crate::demand_index::ItemId;
        let PreparedDemand {
            canon_names, files, orig_to_expanded, scc_by_name, scopes, plans,
            container_decls_per_mod, reexporters_of, ..
        } = prepared;
        let k = modules.len();
        let lint_sources: Vec<lint::Source<'_>> = modules
            .iter()
            .map(|&(_, src, profile)| lint::Source::new(src, profile))
            .collect();

        // Phase 6: drive demand-based elaboration over every `(mod_idx, item_idx)`.
        let prev_demand = self
            .pass
            .demand
            .replace(heather_kernel::rc::Rc::clone(&demand_ctx));
        let prev_profile = self.policy.lint_profile;
        let prev_journal = if capture_records {
            let base_psi = self.psi.bindings.len();
            let base_warnings = self.pass.warnings.borrow().len();
            self.pass
                .module_journal
                .borrow_mut()
                .replace(crate::module_delta::ModuleJournal::new(
                    base_psi,
                    base_warnings,
                ))
        } else {
            None
        };
        let mut per_mod_warnings: Vec<Vec<Warning>> = vec![Vec::new(); k];
        let mut per_mod_import_usage: Vec<crate::import_usage::ImportUsage> =
            vec![crate::import_usage::ImportUsage::default(); k];
        let mut recorded_decls: Vec<DeclRecord> = Vec::new();
        let mut replayed_items = 0usize;
        let mut elaborated_items = 0usize;
        let mut deferred_leaves: Vec<crate::parallel_theorems::DeferredLeafTheorem> = Vec::new();
        let mut loop_res: Result<(), (usize, ElabError)> = Ok(());
        let retry_cp = crate::parallel_theorems::can_defer_leaf_theorems(self)
            .then(|| RetryRollbackState::capture(self));
        let mut old_item_psi: Option<HashMap<(usize, usize), (usize, usize)>> =
            retry_cp.as_ref().map(|_| HashMap::new());

        let drive_items: Vec<ItemId> = match targets {
            DemandTargets::All => (0..k)
                .flat_map(|mod_idx| {
                    (0..files[mod_idx].items.len())
                        .map(move |item_idx| ItemId { module_idx: mod_idx, item_idx })
                })
                .collect(),
            DemandTargets::Modules(req) => req
                .iter()
                .flat_map(|&mod_idx| {
                    (0..files[mod_idx].items.len())
                        .map(move |item_idx| ItemId { module_idx: mod_idx, item_idx })
                })
                .collect(),
            DemandTargets::Items(req_items) => req_items
                .iter()
                .filter_map(|&(mod_idx, orig_idx)| {
                    let expanded = *orig_to_expanded.get(mod_idx)?.get(orig_idx)?;
                    Some(ItemId { module_idx: mod_idx, item_idx: expanded })
                })
                .collect(),
        };

        // Keep the previous order until a cache-only step fails. The
        // edited theorem itself is a real root. Always finish with the
        // ordinary roots, including any not represented in the snapshot.
        let schedule = if let Some(saved) = checkpoint.as_ref() {
            per_mod_warnings.clone_from(&saved.warnings);
            per_mod_import_usage.clone_from(&saved.usage);
            recorded_decls.clone_from(&saved.records);
            replayed_items = recorded_decls.len();
            Some(saved.remaining.clone())
        } else {
            match (targets, provider.as_deref()) {
                (DemandTargets::Modules([target]), Some(prov)) if capture_records =>
                    prov.proof_edit().and_then(|(records, at, shift)|
                        proof_schedule(records, Some((at, shift)), files, modules, plans, scc_by_name, *target)),
                _ => None,
            }
        };
        let schedule = schedule.unwrap_or_default();
        // Do not retain positions from later target declarations brought
        // forward by demand. They can shift when the body changes length.
        let stop = resident.and_then(|t| {
            let (edit, _) = schedule.iter().find(|(_, a)| matches!(a, Attempt::Edited))?;
            schedule.iter().position(|(id, _)| id.module_idx == t && id.item_idx >= edit.item_idx)
        });
        // Generators and directives may inspect the changed proof's
        // surface without recording an opening. Never skip one after it.
        let prime = prime.filter(|&t| opaque::primeable(&files[t]));
        let mut ordered = schedule.into_iter();
        let mut roots = drive_items.iter().map(|&id| (id, Attempt::Demand));
        while let Some((id, attempt)) = ordered.next().or_else(|| roots.next()) {
            if checkpoint.is_none() && stop == Some(recorded_decls.len())
                && !recorded_decls.is_empty() && replayed_items == recorded_decls.len()
                && deferred_leaves.is_empty() && elaborated_items == 0
                && let Some(p) = provider.as_deref_mut()
            {
                p.checkpoint_bindings(false);
                *checkpoint = Some(PrefixState {
                    world: self.semantic_image(),
                    binding_len: self.psi.bindings.len(),
                    fixed_deps: BTreeSet::new(),
                    index: demand_ctx.index.clone(),
                    statuses: demand_ctx.statuses_snapshot(),
                    warnings: per_mod_warnings.clone(),
                    usage: per_mod_import_usage.clone(),
                    records: recorded_decls.clone(),
                    remaining: std::iter::once((id, attempt)).chain(ordered.clone()).collect(),
                });
            }
            let before = recorded_decls.len();
            let candidate = if prime == Some(id.module_idx) && candidates.len() < opaque::MAX_PREFIXES {
                PrefixState::before_theorem(self, id, &demand_ctx, &files[id.module_idx],
                    &plans[id.module_idx], modules[id.module_idx].1, &recorded_decls)
            } else { None };
            if let Err(e) = self.elab_item_demand_multi(
                id,
                attempt,
                checkpoint.as_mut(),
                &canon_names,
                &files,
                modules,
                &scopes,
                &plans,
                &container_decls_per_mod,
                &lint_sources,
                &reexporters_of,
                &demand_ctx,
                provider,
                capture_records,
                &mut recorded_decls,
                &mut replayed_items,
                &mut elaborated_items,
                &mut per_mod_warnings,
                &mut per_mod_import_usage,
                &mut deferred_leaves,
                &mut old_item_psi,
                None,
                deferred_failed,
            ) {
                loop_res = Err(e);
                break;
            }
            // A fresh demand changes the prefix. Only retain roots that
            // committed exactly their own record at this position.
            if let Some(candidate) = candidate
                && recorded_decls.len() == before + 1
                && recorded_decls[before].can_retain_suffix(&[])
            {
                candidates.push(candidate);
            }
            if ordered.len() != 0 && demand_ctx.status(id) != crate::demand::ItemStatus::Committed {
                ordered = Vec::new().into_iter();
            }
            if self.pass.kernel_pool.poll_failed() {
                break;
            }
        }

        self.pass.demand = prev_demand;
        self.policy.lint_profile = prev_profile;
        self.pass.container_decls.take();

        if !deferred_leaves.is_empty() && !self.pass.kernel_pool.poll_failed() {
            let cfg = crate::parallel_theorems::WorkerConfig::capture(
                self,
                std::sync::Arc::clone(&demand_ctx.index),
            );
            let items: Vec<&Item> = deferred_leaves
                .iter()
                .map(|j| &files[j.mod_idx].items[j.item_idx])
                .collect();
            let lint_srcs: Vec<&lint::Source<'_>> = deferred_leaves
                .iter()
                .map(|j| &lint_sources[j.mod_idx])
                .collect();
            let frozen_world = heather_kernel::rc::Rc::clone(&self.committed);
            let outcomes = crate::parallel_theorems::run_leaf_theorems_parallel(
                &frozen_world,
                &deferred_leaves,
                &items,
                &lint_srcs,
                &cfg,
                self.theorem_workers(),
            );
            let mut first_failed: Option<(&crate::parallel_theorems::DeferredLeafTheorem, &crate::parallel_theorems::LeafTheoremStatus)> = None;
            let mut any_fallback = false;
            for (job, outcome) in deferred_leaves.iter().zip(&outcomes) {
                match &outcome.status {
                    crate::parallel_theorems::LeafTheoremStatus::Ok(_) => {}
                    crate::parallel_theorems::LeafTheoremStatus::NeedsSerialFallback(_) => {
                        any_fallback = true;
                    }
                    crate::parallel_theorems::LeafTheoremStatus::Failed(_)
                    | crate::parallel_theorems::LeafTheoremStatus::Panicked => {
                        if first_failed.is_none() {
                            first_failed = Some((job, &outcome.status));
                        }
                    }
                }
            }
            if let Some((job, status)) = first_failed {
                drop(frozen_world);
                let _ = self.join_kernel_gate();
                self.names.finish_layer();
                if capture_records {
                    *self.pass.module_journal.borrow_mut() = prev_journal;
                }
                *deferred_failed = true;
                return match status {
                    crate::parallel_theorems::LeafTheoremStatus::Failed(e) => {
                        Err((job.mod_idx, e.clone()))
                    }
                    crate::parallel_theorems::LeafTheoremStatus::Panicked => Err((
                        job.mod_idx,
                        ElabError::Elab {
                            msg: format!(
                                "internal: leaf theorem worker panicked while checking `{}`",
                                job.name
                            ),
                            span: job.span,
                        },
                    )),
                    _ => unreachable!(),
                };
            }
            if any_fallback {
                if let Some(e) = self.join_kernel_gate() {
                    drop(frozen_world);
                    self.names.finish_layer();
                    if capture_records {
                        *self.pass.module_journal.borrow_mut() = prev_journal;
                    }
                    *deferred_failed = true;
                    return Err((0, e));
                }
                let Some(cp) = retry_cp else {
                    drop(frozen_world);
                    self.names.finish_layer();
                    if capture_records {
                        *self.pass.module_journal.borrow_mut() = prev_journal;
                    }
                    *deferred_failed = true;
                    return Err((
                        deferred_leaves[0].mod_idx,
                        ElabError::Elab {
                            msg: "internal: replaying deferred leaf theorem serially".into(),
                            span: deferred_leaves[0].span,
                        },
                    ));
                };
                let base_psi_len = cp.base_psi_len;
                let mut retry_plan = crate::parallel_theorems::RetryPlan::new(
                    frozen_world,
                    old_item_psi.unwrap_or_default(),
                    base_psi_len,
                    deferred_leaves,
                    outcomes,
                );
                cp.restore(self);
                let prev_thm = self.pass.theorem_workers;
                self.pass.theorem_workers = 1;
                let prev_kw = self.pass.kernel_pool.swap_width(1);
                self.pass.kernel_replay.arm();
                let retry_demand = DemandContext::for_modules(
                    (*demand_ctx.index).clone(),
                    &files.iter().map(|f| f.items.len()).collect::<Vec<_>>(),
                );
                for (mod_idx, file) in files.iter().enumerate() {
                    for (item_idx, item) in file.items.iter().enumerate() {
                        if matches!(item, Item::Import(_)) {
                            retry_demand.mark_committed(&[ItemId { module_idx: mod_idx, item_idx }]);
                        }
                    }
                }
                let retry_prev_demand = self
                    .pass
                    .demand
                    .replace(heather_kernel::rc::Rc::clone(&retry_demand));
                let retry_prev_profile = self.policy.lint_profile;
                per_mod_warnings = vec![Vec::new(); k];
                per_mod_import_usage = vec![crate::import_usage::ImportUsage::default(); k];
                candidates.clear();
                recorded_decls.clear();
                replayed_items = 0;
                elaborated_items = 0;
                let mut no_deferred = Vec::new();
                let mut no_old_psi = None;
                loop_res = Ok(());
                for &id in &drive_items {
                    if let Err(e) = self.elab_item_demand_multi(
                        id,
                        Attempt::Demand,
                        None,
                        &canon_names,
                        &files,
                        modules,
                        &scopes,
                        &plans,
                        &container_decls_per_mod,
                        &lint_sources,
                        &reexporters_of,
                        &retry_demand,
                        provider,
                        capture_records,
                        &mut recorded_decls,
                        &mut replayed_items,
                        &mut elaborated_items,
                        &mut per_mod_warnings,
                        &mut per_mod_import_usage,
                        &mut no_deferred,
                        &mut no_old_psi,
                        Some(&mut retry_plan),
                        deferred_failed,
                    ) {
                        loop_res = Err(e);
                        break;
                    }
                }
                self.pass.demand = retry_prev_demand;
                self.policy.lint_profile = retry_prev_profile;
                self.pass.container_decls.take();
                self.pass.kernel_replay.finish();
                self.pass.kernel_pool.swap_width(prev_kw);
                self.pass.theorem_workers = prev_thm;
            } else {
                drop(frozen_world);
                drop(retry_cp);
                if loop_res.is_ok() {
                    crate::parallel_theorems::commit_cyclic_outcomes(
                        self,
                        &deferred_leaves,
                        outcomes,
                        &mut per_mod_warnings,
                        &mut per_mod_import_usage,
                        &mut recorded_decls,
                    );
                }
            }
        }

        self.names.finish_layer();
        if let Err(e) = loop_res {
            if capture_records {
                *self.pass.module_journal.borrow_mut() = prev_journal;
            }
            return Err(e);
        }

        if let Some(e) = self.join_kernel_gate() {
            if capture_records {
                *self.pass.module_journal.borrow_mut() = prev_journal;
            }
            *deferred_failed = true;
            return Err((0, e));
        }

        if capture_records {
            let finished = self.pass.module_journal.borrow_mut().take();
            *self.pass.module_journal.borrow_mut() = prev_journal;
            if let Some(journal) = finished {
                for (queued_at, unsealed) in journal.deferred_unseals {
                    if let Some(rec) = recorded_decls.iter_mut().find(|r| {
                        queued_at >= r.base_psi_len
                            && queued_at < r.base_psi_len + r.extension.len()
                    }) {
                        let mut changed = false;
                        for pos in unsealed {
                            if pos < rec.base_psi_len
                                && let Some(proof) = self.psi.sealed_kept(pos)
                                && !rec.opened_deps.iter().any(|(p, _)| *p == pos)
                            {
                                rec.opened_deps.push((pos, heather_kernel::rc::Rc::clone(proof)));
                                changed = true;
                            }
                        }
                        if changed {
                            rec.opened_deps.sort_by_key(|(p, _)| *p);
                            rec.dep_positions = crate::module_relocate::collect_decl_dep_positions(
                                rec.base_psi_len,
                                &rec.extension,
                                &rec.sealed,
                                &rec.export_proofs,
                                &rec.opened_deps,
                                &rec.glued_deps,
                                &rec.events,
                            );
                        }
                    }
                }
                for (queued_at, glued) in journal.deferred_glued {
                    if let Some(rec) = recorded_decls.iter_mut().find(|r| {
                        queued_at >= r.base_psi_len
                            && queued_at < r.base_psi_len + r.extension.len()
                    }) {
                        let mut changed = false;
                        for pos in glued {
                            if pos < rec.base_psi_len && !rec.glued_deps.contains(&pos) {
                                rec.glued_deps.push(pos);
                                changed = true;
                            }
                        }
                        if changed {
                            rec.glued_deps.sort_unstable();
                            rec.glued_deps.dedup();
                            rec.dep_positions = crate::module_relocate::collect_decl_dep_positions(
                                rec.base_psi_len,
                                &rec.extension,
                                &rec.sealed,
                                &rec.export_proofs,
                                &rec.opened_deps,
                                &rec.glued_deps,
                                &rec.events,
                            );
                        }
                    }
                }
            }
        }

        // Fresh and replayed declarations both contribute uses. Only full
        // targets have enough evidence to report an unused import. Leave
        // the last finalized target's `ImportUsage` and
        // scope installed so `last_import_explanation` works after demand-first
        // checking too.
        let finalize_mods: Vec<usize> = match targets {
            DemandTargets::All => (0..k).collect(),
            DemandTargets::Modules(req) => req.to_vec(),
            DemandTargets::Items(_) => Vec::new(),
        };
        let saved_profile_final = self.policy.lint_profile;
        for mod_idx in finalize_mods {
            self.names.switch_scope(scopes[mod_idx].clone());
            self.policy.lint_profile = modules[mod_idx].2;
            *self.pass.import_usage.borrow_mut() = per_mod_import_usage[mod_idx].clone();
            let unused = crate::import_usage::unused_import_warnings(
                self,
                &canon_names[mod_idx],
                modules[mod_idx].1,
            );
            for w in unused {
                if !per_mod_warnings[mod_idx]
                    .iter()
                    .any(|e| e.lint == w.lint && e.span == w.span)
                {
                    per_mod_warnings[mod_idx].push(w);
                }
            }
        }
        self.policy.lint_profile = saved_profile_final;

        let mut reexport_aliases: Vec<(String, String, String)> = Vec::new();
        for reexps in reexporters_of.values() {
            for (facade_idx, origin_mod, sym_name) in reexps {
                reexport_aliases.push((
                    canon_names[*facade_idx].clone(),
                    origin_mod.clone(),
                    sym_name.clone(),
                ));
            }
        }
        reexport_aliases.sort();
        reexport_aliases.dedup();

        Ok(CyclicElabOutcome {
            warnings: per_mod_warnings,
            scopes: if checkpoint.is_some() || !candidates.is_empty() { scopes.clone() } else { std::mem::take(scopes) },
            reexport_aliases,
            records: recorded_decls,
            replayed_items,
            elaborated_items,
            has_dynamic_items: files.iter().any(|file| file.items.iter().any(|item| match item {
                Item::Generate(_) | Item::Prefixed(_) | Item::PrefixedRecord(_) | Item::UseInstance(_)
                | Item::Datarepr(_) | Item::Impl(_) => true,
                Item::Decl(d) => d.is_meta || d.elaborates.is_some(),
                _ => false,
            })),
        })
    }

    fn build_scc_scope(
        &self,
        mod_idx: usize,
        module: &str,
        file: &heather_syntax::File,
        written_paths: &[String],
        scc_by_name: &BTreeMap<String, usize>,
        demand_index: &crate::demand_index::DemandIndex,
    ) -> R<Scope> {
        let mut scope = Scope::new(module);
        scope.pkg_private = file.pkg_private;
        let mut written: Vec<(String, bool)> = Vec::new();
        let mut written_tactics: Vec<String> = Vec::new();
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
            let in_scc = scc_by_name.contains_key(&imp_module);
            if imp_module != PRELUDE_MODULE && !in_scc && !self.names.has_module(&imp_module) {
                return err(
                    format!(
                        "unknown module `{}`: it is not in this run's import closure",
                        imp.module
                    ),
                    imp.module_span,
                );
            }
            let target_pkg_priv = if let Some(&tidx) = scc_by_name.get(&imp_module) {
                demand_index.modules[tidx].pkg_private
            } else {
                self.names.is_pkg_private_module(&imp_module)
            };
            if target_pkg_priv
                && crate::names::package_of(&imp_module) != crate::names::package_of(module)
            {
                return err(
                    crate::names::pkg_module_msg(&imp_module, module),
                    imp.module_span,
                );
            }
            if imp.tactic {
                if imp_module == PRELUDE_MODULE || imp_module == COMMON_MODULE {
                    return err(
                        format!(
                            "`{}` is every module's already: a tactic-only import of it adds nothing",
                            imp.module
                        ),
                        imp.span,
                    );
                }
                if file.items.iter().any(|i| {
                    matches!(i, Item::Import(o) if !o.tactic
                        && crate::names::resolve_relative_module_name(module, &o.module).ok().as_deref()
                            == Some(imp_module.as_str()))
                }) {
                    return err(
                        format!(
                            "`{}` is imported both for tactics and as an ordinary import: keep one",
                            imp.module
                        ),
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
            if written.iter().any(|(m, r)| *m == imp_module && *r == imp.reexport) {
                return err(format!("`{}` is imported twice", imp.module), imp.span);
            }
            written.push((imp_module.clone(), imp.reexport));
            if let Some((alias_name, alias_span)) = &imp.alias
                && let Some(other) = scope
                    .imports
                    .iter()
                    .find(|i| i.module != imp_module && i.alias.as_deref() == Some(alias_name.as_str()))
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
            if !in_scc {
                // Target is an already-committed external module: validate and
                // collect its re-exports immediately (same rules as `enter_module`).
                let whole: Vec<(String, Span)> = if imp.whole {
                    self.names
                        .visible_from(&imp_module)
                        .into_iter()
                        .filter(|n| !n.contains('#') && self.access_refusal(n).is_none())
                        .map(|n| (n, imp.module_span))
                        .collect()
                } else {
                    Vec::new()
                };
                for (n, nspan) in imp.listed.iter().chain(&whole) {
                    if imp.reexport
                        && let Some(why) = self.access_refusal(n)
                    {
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
                        .find(|i| {
                            i.module != imp_module
                                && i.listed.iter().any(|l| l == n)
                                && self.names.origin(&i.module, n) != self.names.origin(&imp_module, n)
                        })
                        .map(|i| surface_module_name(&i.module))
                    {
                        if imp.whole {
                            continue;
                        }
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
                        if let Some(origin) = self.names.origin(&imp_module, n)
                            && let Some(ind) = self.types.inductive(&qkey(origin, n))
                        {
                            for ctor in &ind.ctors {
                                if self.names.declares(&imp_module, &ctor.name)
                                    && !exported.contains(&ctor.name)
                                {
                                    exported.push(ctor.name.clone());
                                }
                            }
                        }
                    }
                }
                let mut kept = Vec::new();
                'names: for name in exported {
                    let origin = self.names.origin(&imp_module, &name);
                    if demand_index.modules[mod_idx].local.contains_key(&name) {
                        if imp.whole {
                            continue;
                        }
                        return err(
                            format!(
                                "reexport `{name}` conflicts with a declaration in `{}`",
                                surface_module_name(module)
                            ),
                            imp.span,
                        );
                    }
                    if imp.whole && clashed.contains(&name) {
                        continue;
                    }
                    for previous in scope.imports.iter_mut() {
                        if !previous.exported.contains(&name)
                            || self.names.origin(&previous.module, &name) == origin
                        {
                            continue;
                        }
                        let previous_glob =
                            globbed.iter().any(|(m, n)| *m == previous.module && *n == name);
                        match (imp.whole, previous_glob) {
                            (false, false) => {
                                return err(
                                    format!(
                                        "reexport `{name}` conflicts between `{}` and `{}`",
                                        surface_module_name(&previous.module),
                                        imp.module
                                    ),
                                    imp.span,
                                );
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
                exported = kept;
            } else if imp.reexport && !imp.whole {
                // Explicit in-SCC re-export: check access refusal and conflict
                // with own local declaration; aliases publish when origins commit.
                for (n, nspan) in &imp.listed {
                    if let Some(why) = self.access_refusal(n) {
                        return err(why, *nspan);
                    }
                    if demand_index.modules[mod_idx].local.contains_key(n) {
                        return err(
                            format!(
                                "reexport `{n}` conflicts with a declaration in `{}`",
                                surface_module_name(module)
                            ),
                            imp.span,
                        );
                    }
                }
            }

            let listed: Vec<String> = imp.listed.iter().map(|(n, _)| n.clone()).collect();
            let alias = imp.alias.as_ref().map(|(a, _)| a.clone());
            match scope.imports.iter_mut().find(|i| i.module == imp_module) {
                Some(existing) => {
                    if alias.is_some() {
                        existing.alias = alias;
                    }
                    existing.listed.extend(listed);
                    existing.exported.extend(exported);
                    existing.hide_instances |= imp.hidden_registries.instances;
                    for cls in &imp.hidden_registries.hidden_classes {
                        if !existing.hide_instance_classes.contains(cls) {
                            existing.hide_instance_classes.push(cls.clone());
                        }
                    }
                    existing.hide_designations |= imp.hidden_registries.designations;
                    existing.hide_evidence |= imp.hidden_registries.evidence;
                }
                None => scope.imports.push(ImportSpec {
                    module: imp_module,
                    alias,
                    listed,
                    exported,
                    hide_instances: imp.hidden_registries.instances,
                    hide_instance_classes: imp.hidden_registries.hidden_classes.clone(),
                    hide_designations: imp.hidden_registries.designations,
                    hide_evidence: imp.hidden_registries.evidence,
                }),
            }
        }

        if module != COMMON_MODULE
            && (self.names.has_module(COMMON_MODULE) || scc_by_name.contains_key(COMMON_MODULE))
            && scope.imports.iter().all(|i| i.module != COMMON_MODULE)
        {
            scope.imports.push(ImportSpec {
                module: COMMON_MODULE.to_string(),
                alias: None,
                listed: Vec::new(),
                exported: Vec::new(),
                hide_instances: false,
                hide_instance_classes: Vec::new(),
                hide_designations: false,
                hide_evidence: false,
            });
        }
        scope.paths.extend(written_paths.iter().cloned());
        Ok(scope)
    }

    /// Propagate already-committed visibility aliases (from external modules or
    /// `Generate`/`Prefixed` items) across in-SCC `export import` / `export M::{…}`
    /// edges to a least fixpoint.
    fn propagate_scc_reexports(
        &mut self,
        canon_names: &[String],
        demand_index: &crate::demand_index::DemandIndex,
    ) {
        let mut changed = true;
        while changed {
            changed = false;
            for (mod_idx, facade_name) in canon_names.iter().enumerate() {
                for imp in &demand_index.modules[mod_idx].imports {
                    if !imp.reexport {
                        continue;
                    }
                    let src_name = &canon_names[imp.target];
                    let candidates: Vec<String> = if imp.whole {
                        self.names
                            .visible_from(src_name)
                            .into_iter()
                            .filter(|n| {
                                !n.contains('#')
                                    && self.access_refusal(n).is_none()
                                    && !demand_index.modules[mod_idx].local.contains_key(n)
                            })
                            .collect()
                    } else {
                        imp.listed.iter().map(|(n, _)| n.clone()).collect()
                    };
                    for name in candidates {
                        let Some((origin, vis)) = self.names.visibility_in(src_name, &name) else {
                            continue;
                        };
                        if vis != heather_syntax::Visibility::Public {
                            continue;
                        }
                        if self.names.declares(facade_name, &name) {
                            continue;
                        }
                        let origin = origin.to_string();
                        self.names.publish_reexport_alias(facade_name, &origin, &name);
                        changed = true;
                    }
                }
            }
        }
    }

    /// Demand capture owns a scratch journal, separate from any enclosing
    /// module delta. Move a committed item's events into its record.
    fn take_record_events(&self, mark: usize) -> Vec<crate::module_delta::DeltaEvent> {
        self.pass.module_journal.borrow_mut().as_mut()
            .expect("demand capture installs a journal").events.split_off(mark)
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_item_demand_multi(
        &mut self,
        id: crate::demand_index::ItemId,
        attempt: Attempt,
        prefix: Option<&mut PrefixState>,
        canon_names: &[String],
        files: &[heather_syntax::File],
        modules: &[(&str, &str, LintProfile)],
        scopes: &[Scope],
        plans: &[ItemPlan],
        container_decls_per_mod: &[ContainerDecls],
        lint_sources: &[lint::Source<'_>],
        reexporters_of: &BTreeMap<crate::demand_index::ItemId, Vec<(usize, String, String)>>,
        demand_ctx: &crate::demand::DemandContext,
        provider: &mut Option<&mut dyn crate::decl_record::DeclReplayProvider>,
        capture_records: bool,
        recorded_decls: &mut Vec<crate::decl_record::DeclRecord>,
        replayed_items: &mut usize,
        elaborated_items: &mut usize,
        per_mod_warnings: &mut [Vec<Warning>],
        per_mod_import_usage: &mut [crate::import_usage::ImportUsage],
        deferred_leaves: &mut Vec<crate::parallel_theorems::DeferredLeafTheorem>,
        old_item_psi: &mut Option<HashMap<(usize, usize), (usize, usize)>>,
        mut retry_plan: Option<&mut crate::parallel_theorems::RetryPlan>,
        deferred_failed: &mut bool,
    ) -> Result<(), (usize, ElabError)> {
        use crate::decl_record::DeclRecord;
        use crate::demand::{DemandNeed, ItemStatus};
        use crate::demand_index::ItemId;

        let mod_idx = id.module_idx;
        let idx = id.item_idx;
        let file = &files[mod_idx];
        let plan = &plans[mod_idx];

        let (rep, members): (usize, Vec<ItemId>) = match plan.in_group.get(&idx) {
            Some(&g) => (
                plan.groups[g][0],
                plan.groups[g]
                    .iter()
                    .map(|&k| ItemId { module_idx: mod_idx, item_idx: k })
                    .collect(),
            ),
            None => (idx, vec![ItemId { module_idx: mod_idx, item_idx: idx }]),
        };
        let rep_id = ItemId { module_idx: mod_idx, item_idx: rep };
        match demand_ctx.status(rep_id) {
            ItemStatus::Committed | ItemStatus::Poisoned => return Ok(()),
            ItemStatus::Active(_) => {
                return Err((
                    mod_idx,
                    demand_ctx.format_cycle(rep_id, lint::item_span(&file.items[rep])),
                ));
            }
            ItemStatus::Unvisited => {}
        }

        let item = &file.items[rep];
        if self.policy.interrupted() {
            return Err((
                mod_idx,
                ElabError::Elab {
                    msg: "the check was interrupted".into(),
                    span: lint::item_span(item),
                },
            ));
        }

        let name = item_timing_name(item);
        let span = lint::item_span(item);
        let label = format!("{}::{}", surface_module_name(&canon_names[mod_idx]), name);
        let mut item_slice_src = (capture_records || provider.is_some())
            .then(|| slice_source(file, modules[mod_idx].1, rep, plan));
        let key_len = item_slice_src.as_ref().map_or(0, String::len);

        // A cache hit never elaborates the body. Inspect it on the first
        // real attempt and reuse that decision across suspensions.
        let needs_checkpoint = std::cell::LazyCell::new(|| needs_demand_checkpoint(item, rep, plan));
        demand_ctx.push_active(&members, label, span);
        let mut tried_hints = false;
        loop {
            // Switch active elaborator state to `mod_idx` before each attempt.
            self.names.switch_scope(scopes[mod_idx].clone());
            *self.pass.container_decls.borrow_mut() = container_decls_per_mod[mod_idx].clone();
            self.policy.lint_profile = modules[mod_idx].2;
            if !self.interfaces.is_empty() {
                self.refresh_delta_psi();
            }

            // A suspended attempt can return to a different set of
            // generated names. Resolve the prefix in this attempt's scope.
            if let (Item::Prefixed(p), Some(key)) = (item, &mut item_slice_src) {
                key.truncate(key_len);
                if crate::registered::Registered(self).builtin_prefix(&p.generator) {
                    key.push_str(BUILTIN_REGISTER);
                }
            }

            // Fast path: try replaying a cached `DeclRecord` for this item once
            // all of its referenced upstream bindings are present in Ψ with
            // matching content hashes (also fires on retry after a cross-file
            // demand commits its dependencies!).
            // A UseInstance event stores only names, so its dependency slots
            // cannot tell whether the target still returns a class dictionary.
            // Resolve the directive again on edits, including forward targets.
            // Generators can inspect a sibling by name and emit a literal
            // without retaining any reference to it in the resulting term.
            // Outside a verified prefix require a complete generator log
            // in addition to the provider's ordinary content validation.
            let mut missing = Vec::new();
            let generator = matches!(item, Item::Generate(_) | Item::Prefixed(_) | Item::PrefixedRecord(_));
            let lookup = provider.as_deref_mut().zip(item_slice_src.as_deref()).and_then(|(prov, src)| {
                match attempt {
                    // A generator is safe only in the uninterrupted prefix
                    // before the changed proof, with every prior commit intact.
                    Attempt::Ordered(n) | Attempt::Registration(n) => {
                        let (records, changed, _) = prov.proof_edit()?;
                        if matches!(attempt, Attempt::Ordered(_))
                            && (generator || matches!(item, Item::UseInstance(_)))
                            && (n >= changed || recorded_decls.len() != n)
                        {
                            return None;
                        }
                        let rec = records.get(n)?;
                        if rec.module != canon_names[mod_idx] || rec.source != src {
                            return None;
                        }
                        if prefix.as_ref().is_some_and(|p| p.fixed_deps.contains(&n)) {
                            // Binding identities are fixed, but the live scope
                            // and registries still depend on earlier demands.
                            let rec = prov.proof_edit()?.0.get(n)?;
                            return (self.item_static_fingerprint(&rec.module, src) == rec.static_fingerprint)
                                .then_some((rec, None));
                        }
                        prov.lookup_ordered(self, n).map(|(r, m)| (r, Some(m)))
                    }
                    Attempt::Edited | Attempt::Isolated => None,
                    _ if matches!(item, Item::UseInstance(_)) => None,
                    Attempt::Demand if generator && prov.tracks_generators() => {
                        let (r, map) = prov.lookup(self, &canon_names[mod_idx], src)?;
                        r.generator_reads.as_ref()?.matches(self, &canon_names[mod_idx])
                            .then_some((r, Some(map)))
                    }
                    _ if generator => None,
                    _ => prov.lookup_with_hints(self, &canon_names[mod_idx], src, &mut missing)
                        .map(|(r, m)| (r, Some(m))),
                }
            });
            if let Some((cached, dep_map)) = lookup {
                let psi_mark = self.psi.bindings.len();
                let ev_mark = self
                    .pass
                    .module_journal
                    .borrow()
                    .as_ref()
                    .map_or(0, |j| j.events.len());
                let mut resolve = |a| match &dep_map {
                    Some(map) => map.get(&a).copied(),
                    None => cached.dep_positions.binary_search(&a).ok().map(|_| a),
                };
                let replay_res = self.replay_decl_record(cached, span.start, &mut resolve);
                if let Ok(replayed_warns) = replay_res {
                    per_mod_warnings[mod_idx].extend(replayed_warns.clone());
                    *replayed_items += 1;
                    per_mod_import_usage[mod_idx].replay(&cached.imports);
                    if capture_records {
                        let extension: Vec<_> = (psi_mark..self.psi.bindings.len())
                            .map(|p| self.psi.bindings[p].clone())
                            .collect();
                        let sealed: Vec<_> = (psi_mark..self.psi.bindings.len())
                            .filter_map(|p| {
                                self.psi
                                    .sealed_kept(p)
                                    .map(|s| (p - psi_mark, heather_kernel::rc::Rc::clone(s)))
                            })
                            .collect();
                        let opened_deps: Vec<_> = cached
                            .opened_deps
                            .iter()
                            .filter_map(|(old_a, _)| {
                                let new_a = resolve(*old_a)?;
                                let proof = self.psi.sealed_kept(new_a)?;
                                Some((new_a, heather_kernel::rc::Rc::clone(proof)))
                            })
                            .collect();
                        let glued_deps: Vec<_> = cached
                            .glued_deps
                            .iter()
                            .filter_map(|old_a| resolve(*old_a))
                            .collect();
                        let events = self.take_record_events(ev_mark);
                        // We validated the entry fingerprint. Reuse it
                        // before any registry changes made by the replay itself.
                        let static_fp = cached.static_fingerprint.clone();
                        let (export_proofs, export_proofs_captured) =
                            self.collect_export_proofs_since(psi_mark);
                        let mut record = DeclRecord::capture(
                            canon_names[mod_idx].clone(),
                            name,
                            item_slice_src.expect("looked up by source"),
                            span.start,
                            psi_mark,
                            extension,
                            sealed,
                            export_proofs,
                            export_proofs_captured,
                            opened_deps,
                            glued_deps,
                            events,
                            static_fp,
                            cached.imports.clone(),
                            replayed_warns,
                        );
                        record.generator_reads = cached.generator_reads.clone();
                        record.replayed = true;
                        if let Attempt::Ordered(n) | Attempt::Registration(n) = attempt {
                            record.replay_ordinal = Some(n);
                            if let (Some(p), Some(map)) = (prefix, &dep_map)
                                && cached.dep_positions.iter().all(|a| *a < p.binding_len && map.get(a) == Some(a))
                            {
                                p.fixed_deps.insert(n);
                            }
                            if let Some(prov) = provider.as_deref_mut() {
                                prov.ordered_replayed(n, psi_mark);
                            }
                        }
                        recorded_decls.push(record);
                    }
                    for &member_id in &members {
                        if let Some(reexps) = reexporters_of.get(&member_id) {
                            for (facade_idx, origin_mod, sym_name) in reexps {
                                self.names.publish_reexport_alias(
                                    &canon_names[*facade_idx],
                                    origin_mod,
                                    sym_name,
                                );
                            }
                        }
                    }
                    if generator {
                        self.propagate_scc_reexports(canon_names, &demand_ctx.index);
                    }
                    let psi_after = self.psi.bindings.len();
                    if let Some(map) = old_item_psi.as_mut() {
                        map.insert((mod_idx, rep), (psi_mark, psi_after));
                    }
                    if let Some(retry) = retry_plan.as_deref_mut() {
                        retry.record_item_committed(self, mod_idx, rep, psi_mark, psi_after);
                    }
                    demand_ctx.pop_active(&members, ItemStatus::Committed);
                    return Ok(());
                }
            }

            // Try the recorded dependencies in their original binding order.
            // A stale edge must never start a fresh body, run a generator,
            // or manufacture a cycle. Bound speculative recursion and try
            // at most once between real demands, even on a partial miss.
            let hint_depth = match attempt {
                Attempt::Demand | Attempt::Edited | Attempt::Isolated | Attempt::Registration(_) => 0,
                Attempt::Hint(depth) => depth,
                Attempt::Ordered(_) => {
                    demand_ctx.pop_active(&members, ItemStatus::Unvisited);
                    return Ok(());
                }
            };
            if !tried_hints && hint_depth < 64 && !missing.is_empty() {
                for key in &missing {
                    let Some(target) = demand_ctx.replay_target(mod_idx, key) else { continue };
                    tried_hints = true;
                    if let Err(e) = self.elab_item_demand_multi(
                        target, Attempt::Hint(hint_depth + 1), None, canon_names, files, modules, scopes, plans,
                        container_decls_per_mod, lint_sources, reexporters_of, demand_ctx,
                        provider, capture_records, recorded_decls, replayed_items, elaborated_items,
                        per_mod_warnings, per_mod_import_usage, deferred_leaves, old_item_psi,
                        retry_plan.as_deref_mut(), deferred_failed,
                    ) {
                        demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                        return Err(e);
                    }
                    if demand_ctx.status(target) != ItemStatus::Committed {
                        break;
                    }
                }
                if tried_hints {
                    // Restore the caller's scope and revalidate every slot.
                    continue;
                }
            }
            if hint_depth != 0 {
                demand_ctx.pop_active(&members, ItemStatus::Unvisited);
                return Ok(());
            }

            demand_ctx.take_pending();
            self.memos.omega_memo.borrow_mut().clear();
            self.pass.import_usage.borrow_mut().reset();
            let needs_checkpoint = *needs_checkpoint;
            let checkpoint = needs_checkpoint.then(|| self.module_pass_checkpoint());
            let simple_marks = (!needs_checkpoint).then(|| {
                (
                    self.pass.warnings.borrow().len(),
                    self.pass.omega_reports.borrow().len(),
                    self.pass.omega_failure_reports.borrow().len(),
                    crate::stats::rows_mark(),
                )
            });
            let _item_scope = stats::scope(stats::ScopeKind::Item, &canon_names[mod_idx], &name);
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(Some(std::sync::Arc::from(name.as_str())));
            }
            let warn_mark = self.pass.warnings.borrow().len();
            let omega_mark = self.pass.omega_reports.borrow().len();
            let psi_mark = self.psi.bindings.len();
            let ev_mark = self
                .pass
                .module_journal
                .borrow()
                .as_ref()
                .map_or(0, |j| j.events.len());
            let unsealing = capture_records.then(heather_kernel::unseal::Recording::start);
            let gluing = capture_records.then(heather_kernel::withheld::Recording::start);
            if let Some(retry) = retry_plan.as_deref_mut()
                && let Item::Decl(decl) = item
                && retry.has_preproved(mod_idx, rep)
            {
                self.pass.container_at.set(rep);
                if let Some((warns, mut mapped_unsealed, mut mapped_glued)) =
                    retry.try_commit_preproved_leaf(self, mod_idx, rep, item, decl, demand_ctx)
                {
                    #[cfg(feature = "value-metrics")]
                    if let Some(metrics) = &self.policy.value_metrics {
                        metrics.set_current_item(None);
                    }
                    drop(_item_scope);
                    per_mod_warnings[mod_idx].extend(warns.clone());
                    per_mod_import_usage[mod_idx].merge(&self.pass.import_usage.borrow());
                    *elaborated_items += 1;
                    if capture_records {
                        if let Some(u) = unsealing {
                            mapped_unsealed.extend(u.finish());
                            mapped_unsealed.sort_unstable();
                            mapped_unsealed.dedup();
                        }
                        if let Some(g) = gluing {
                            mapped_glued.extend(g.finish());
                            mapped_glued.sort_unstable();
                            mapped_glued.dedup();
                        }
                        let extension: Vec<_> = (psi_mark..self.psi.bindings.len())
                            .map(|p| self.psi.bindings[p].clone())
                            .collect();
                        let sealed: Vec<_> = (psi_mark..self.psi.bindings.len())
                            .filter_map(|p| {
                                self.psi
                                    .sealed_kept(p)
                                    .map(|s| (p - psi_mark, heather_kernel::rc::Rc::clone(s)))
                            })
                            .collect();
                        let opened_deps: Vec<_> = mapped_unsealed
                            .into_iter()
                            .filter(|&p| p < psi_mark)
                            .filter_map(|p| {
                                self.psi
                                    .sealed_kept(p)
                                    .map(|s| (p, heather_kernel::rc::Rc::clone(s)))
                            })
                            .collect();
                        let events = self.take_record_events(ev_mark);
                        let src_key = item_slice_src.expect("capture has a source");
                        let static_fp =
                            self.item_static_fingerprint(&canon_names[mod_idx], &src_key);
                        let (export_proofs, export_proofs_captured) =
                            self.collect_export_proofs_since(psi_mark);
                        recorded_decls.push(DeclRecord::capture(
                            canon_names[mod_idx].clone(),
                            name,
                            src_key,
                            span.start,
                            psi_mark,
                            extension,
                            sealed,
                            export_proofs,
                            export_proofs_captured,
                            opened_deps,
                            mapped_glued,
                            events,
                            static_fp,
                            self.pass.import_usage.borrow_mut().drain().collect(),
                            warns,
                        ));
                    } else {
                        if let Some(u) = unsealing {
                            let _ = u.finish();
                        }
                        if let Some(g) = gluing {
                            let _ = g.finish();
                        }
                    }
                    for &member_id in &members {
                        if let Some(reexps) = reexporters_of.get(&member_id) {
                            for (facade_idx, origin_mod, sym_name) in reexps {
                                self.names.publish_reexport_alias(
                                    &canon_names[*facade_idx],
                                    origin_mod,
                                    sym_name,
                                );
                            }
                        }
                    }
                    demand_ctx.pop_active(&members, ItemStatus::Committed);
                    return Ok(());
                }
            }
            let mut deferred_outcome = None;
            if crate::parallel_theorems::can_defer_leaf_theorems(self)
                && crate::parallel_theorems::is_leaf_theorem_item(item, rep, plan)
                && let Item::Decl(decl) = item
                && !crate::parallel_theorems::body_mentions_unvisited_item(
                    demand_ctx,
                    &canon_names[mod_idx],
                    decl,
                )
            {
                self.pass.container_at.set(rep);
                match crate::parallel_theorems::ParallelTheoremsMut(self).try_defer_leaf_theorem(
                    deferred_leaves.len(),
                    mod_idx,
                    &canon_names[mod_idx],
                    rep,
                    item,
                    decl,
                    demand_ctx,
                    per_mod_warnings[mod_idx].len(),
                ) {
                    crate::parallel_theorems::StmtDeferOutcome::Deferred(mut job) => {
                        #[cfg(feature = "value-metrics")]
                        if let Some(metrics) = &self.policy.value_metrics {
                            metrics.set_current_item(None);
                        }
                        drop(_item_scope);
                        per_mod_import_usage[mod_idx].merge(&self.pass.import_usage.borrow());
                        if let Some(map) = old_item_psi.as_mut() {
                            map.insert((mod_idx, rep), (psi_mark, self.psi.bindings.len()));
                        }
                        *elaborated_items += 1;
                        if capture_records {
                            let unsealed = unsealing.map(|u| u.finish()).unwrap_or_default();
                            let glued_deps = gluing.map(|g| g.finish()).unwrap_or_default();
                            let extension: Vec<_> = (psi_mark..self.psi.bindings.len())
                                .map(|p| self.psi.bindings[p].clone())
                                .collect();
                            let sealed: Vec<_> = (psi_mark..self.psi.bindings.len())
                                .filter_map(|p| {
                                    self.psi
                                        .sealed_kept(p)
                                        .map(|s| (p - psi_mark, heather_kernel::rc::Rc::clone(s)))
                                })
                                .collect();
                            let opened_deps: Vec<_> = unsealed
                                .into_iter()
                                .filter(|&p| p < psi_mark)
                                .filter_map(|p| {
                                    self.psi
                                        .sealed_kept(p)
                                        .map(|s| (p, heather_kernel::rc::Rc::clone(s)))
                                })
                                .collect();
                            let events = self.take_record_events(ev_mark);
                            let src_key = item_slice_src.expect("capture has a source");
                            let static_fp =
                                self.item_static_fingerprint(&canon_names[mod_idx], &src_key);
                            // The worker patches provenance on the record itself.
                            // The next item can now reuse this journal position.
                            job.event_idx = None;
                            job.record_idx = Some(recorded_decls.len());
                            let (export_proofs, export_proofs_captured) =
                                self.collect_export_proofs_since(psi_mark);
                            recorded_decls.push(DeclRecord::capture(
                                canon_names[mod_idx].clone(),
                                name,
                                src_key,
                                span.start,
                                psi_mark,
                                extension,
                                sealed,
                                export_proofs,
                                export_proofs_captured,
                                opened_deps,
                                glued_deps,
                                events,
                                static_fp,
                                self.pass.import_usage.borrow_mut().drain().collect(),
                                Vec::new(),
                            ));
                        } else {
                            if let Some(u) = unsealing {
                                let _ = u.finish();
                            }
                            if let Some(g) = gluing {
                                let _ = g.finish();
                            }
                        }
                        for &member_id in &members {
                            if let Some(reexps) = reexporters_of.get(&member_id) {
                                for (facade_idx, origin_mod, sym_name) in reexps {
                                    self.names.publish_reexport_alias(
                                        &canon_names[*facade_idx],
                                        origin_mod,
                                        sym_name,
                                    );
                                }
                            }
                        }
                        deferred_leaves.push(job);
                        demand_ctx.pop_active(&members, ItemStatus::Committed);
                        return Ok(());
                    }
                    crate::parallel_theorems::StmtDeferOutcome::NotDeferrable => {}
                    crate::parallel_theorems::StmtDeferOutcome::PendingDemand => {
                        deferred_outcome = Some(err("internal: pending demand", span));
                    }
                    crate::parallel_theorems::StmtDeferOutcome::Failed(e) => {
                        deferred_outcome = Some(Err(e));
                    }
                }
            }
            let reads = (capture_records && generator)
                .then(|| crate::generator_reads::Recording::start(self));
            let r = match deferred_outcome {
                Some(r) => r,
                None => self.elab_item_at(file, rep, item, plan),
            };
            if r.is_ok() && !demand_ctx.has_pending() {
                ResolutionMut(self).mint_pending();
            }
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(None);
            }
            drop(_item_scope);

            if let Some(need) = demand_ctx.take_pending_after(r.is_err()) {
                drop(reads);
                if !self.pass.kernel_pool.is_inline()
                    && let Some(e) = self.join_kernel_gate()
                {
                    *deferred_failed = true;
                    demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                    return Err((mod_idx, e));
                }
                if let Some(cp) = checkpoint {
                    stats::suspend_item(self.restore_demand_attempt(cp));
                } else if let Some((w, o, of, rows)) = simple_marks {
                    self.pass.warnings.borrow_mut().truncate(w);
                    self.pass.omega_reports.borrow_mut().truncate(o);
                    self.pass.omega_failure_reports.borrow_mut().truncate(of);
                    self.pass.pending_derived.borrow_mut().clear();
                    self.attempt = crate::attempt::DeclAttempt::default();
                    self.scope = crate::lifetimes::DynamicScope::default();
                    stats::suspend_item(rows);
                }
                if matches!(attempt, Attempt::Isolated) {
                    demand_ctx.pop_active(&members, ItemStatus::Unvisited);
                    return Ok(());
                }
                match need {
                    DemandNeed::Items(targets) => {
                        for target in targets {
                            if let Err(e) = self.elab_item_demand_multi(
                                target,
                                Attempt::Demand,
                                None,
                                canon_names,
                                files,
                                modules,
                                scopes,
                                plans,
                                container_decls_per_mod,
                                lint_sources,
                                reexporters_of,
                                demand_ctx,
                                provider,
                                capture_records,
                                recorded_decls,
                                replayed_items,
                                elaborated_items,
                                per_mod_warnings,
                                per_mod_import_usage,
                                deferred_leaves,
                                old_item_psi,
                                retry_plan.as_deref_mut(),
                                deferred_failed,
                            ) {
                                demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                                return Err(e);
                            }
                        }
                        tried_hints = false;
                        continue;
                    }
                    DemandNeed::Cycle { target, span: cyc_span } => {
                        let e = demand_ctx.format_cycle(target, cyc_span);
                        demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                        return Err((mod_idx, e));
                    }
                }
            }

            if let Err(e) = r {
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
                return Err((mod_idx, e));
            }

            stats::timed(stats::Timer::Lint, || {
                NameLookup(self).run_source_lints(item, &lint_sources[mod_idx], warn_mark)
            });
            let new_warns: Vec<Warning> =
                self.pass.warnings.borrow_mut().drain(warn_mark..).collect();
            per_mod_warnings[mod_idx].extend(new_warns.clone());
            per_mod_import_usage[mod_idx].merge(&self.pass.import_usage.borrow());
            *elaborated_items += 1;

            if capture_records {
                let unsealed = unsealing.map(|u| u.finish()).unwrap_or_default();
                let mut glued_deps = gluing.map(|g| g.finish()).unwrap_or_default();
                let generator_reads = reads.and_then(|r| r.finish(self, &canon_names[mod_idx], &mut glued_deps));
                let extension: Vec<_> = (psi_mark..self.psi.bindings.len())
                            .map(|p| self.psi.bindings[p].clone())
                            .collect();
                let sealed: Vec<_> = (psi_mark..self.psi.bindings.len())
                    .filter_map(|p| {
                        self.psi
                            .sealed_kept(p)
                            .map(|s| (p - psi_mark, heather_kernel::rc::Rc::clone(s)))
                    })
                    .collect();
                let opened_deps: Vec<_> = unsealed
                    .into_iter()
                    .filter(|&p| p < psi_mark)
                    .filter_map(|p| {
                        self.psi
                            .sealed_kept(p)
                            .map(|s| (p, heather_kernel::rc::Rc::clone(s)))
                    })
                    .collect();
                let events = self.take_record_events(ev_mark);
                let src_key = item_slice_src.expect("capture has a source");
                let static_fp = self.item_static_fingerprint(&canon_names[mod_idx], &src_key);
                let (export_proofs, export_proofs_captured) =
                    self.collect_export_proofs_since(psi_mark);
                let mut record = DeclRecord::capture(
                    canon_names[mod_idx].clone(),
                    name,
                    src_key,
                    span.start,
                    psi_mark,
                    extension,
                    sealed,
                    export_proofs,
                    export_proofs_captured,
                    opened_deps,
                    glued_deps,
                    events,
                    static_fp,
                    self.pass.import_usage.borrow_mut().drain().collect(),
                    new_warns,
                );
                record.generator_reads = generator_reads;
                recorded_decls.push(record);
            }

            // Publish re-export aliases for any SCC facade that re-exports this item.
            for &member_id in &members {
                if let Some(reexps) = reexporters_of.get(&member_id) {
                    for (facade_idx, origin_mod, sym_name) in reexps {
                        self.names.publish_reexport_alias(
                            &canon_names[*facade_idx],
                            origin_mod,
                            sym_name,
                        );
                    }
                }
            }
            if matches!(
                item,
                Item::Generate(_) | Item::Prefixed(_) | Item::PrefixedRecord(_)
            ) {
                self.propagate_scc_reexports(canon_names, &demand_ctx.index);
            }

            let psi_after_item = self.psi.bindings.len();
            if let Some(map) = old_item_psi.as_mut() {
                map.insert((mod_idx, rep), (psi_mark, psi_after_item));
            }
            if let Some(retry) = retry_plan.as_deref_mut() {
                retry.record_item_committed(self, mod_idx, rep, psi_mark, psi_after_item);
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
                    existing.hide_instances |= imp.hidden_registries.instances;
                    for cls in &imp.hidden_registries.hidden_classes {
                        if !existing.hide_instance_classes.contains(cls) {
                            existing.hide_instance_classes.push(cls.clone());
                        }
                    }
                    existing.hide_designations |= imp.hidden_registries.designations;
                    existing.hide_evidence |= imp.hidden_registries.evidence;
                }
                None => scope.imports.push(ImportSpec {
                    module: imp_module,
                    alias,
                    listed,
                    exported,
                    hide_instances: imp.hidden_registries.instances,
                    hide_instance_classes: imp.hidden_registries.hidden_classes.clone(),
                    hide_designations: imp.hidden_registries.designations,
                    hide_evidence: imp.hidden_registries.evidence,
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
                hide_instances: false,
                hide_instance_classes: Vec::new(),
                hide_designations: false,
                hide_evidence: false,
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
        if self.gate_is_inline() && self.theorem_workers() <= 1 {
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
        let retry_cp = crate::parallel_theorems::can_defer_leaf_theorems(self)
            .then(|| RetryRollbackState::capture(self));
        let mut old_item_psi: Option<HashMap<(usize, usize), (usize, usize)>> =
            retry_cp.as_ref().map(|_| HashMap::new());
        let ext_extends = self.traits.class_extends_edges();
        let demand_ctx =
            crate::demand::DemandContext::for_file_with_extends(module, &file, &ext_extends);
        let prev_demand = self
            .pass
            .demand
            .replace(heather_kernel::rc::Rc::clone(&demand_ctx));
        let mut out_of_order = false;
        let mut order_seq = 0usize;
        let mut deferred_leaves: Vec<crate::parallel_theorems::DeferredLeafTheorem> = Vec::new();
        let mut ordered_errs: Vec<(usize, ElabError)> = Vec::new();
        for idx in 0..file.items.len() {
            if self.policy.interrupted() {
                ordered_errs.push((
                    order_seq,
                    ElabError::Elab {
                        msg: "the check was interrupted".into(),
                        span: lint::item_span(&file.items[idx]),
                    },
                ));
                break;
            }
            self.check_item_demand(
                module,
                &file,
                src,
                idx,
                &plan,
                &lint_source,
                &demand_ctx,
                &mut out_of_order,
                &mut order_seq,
                &mut deferred_leaves,
                &mut old_item_psi,
                None,
                deferred_failed,
                &mut ordered_errs,
            );
            // The early abort (§5.1): this pass is already doomed to be
            // replayed serially, so stop elaborating declarations for it.
            if self.pass.kernel_pool.poll_failed() {
                break;
            }
        }
        self.pass.demand = prev_demand;
        self.pass.container_decls.take();

        if !deferred_leaves.is_empty() && !self.pass.kernel_pool.poll_failed() {
            let cfg = crate::parallel_theorems::WorkerConfig::capture(
                self,
                std::sync::Arc::clone(&demand_ctx.index),
            );
            let items: Vec<&Item> = deferred_leaves
                .iter()
                .map(|j| &file.items[j.item_idx])
                .collect();
            let lint_srcs: Vec<&lint::Source<'_>> = vec![&lint_source; deferred_leaves.len()];
            let frozen_world = heather_kernel::rc::Rc::clone(&self.committed);
            let outcomes = crate::parallel_theorems::run_leaf_theorems_parallel(
                &frozen_world,
                &deferred_leaves,
                &items,
                &lint_srcs,
                &cfg,
                self.theorem_workers(),
            );
            let any_failed = outcomes.iter().any(|o| {
                matches!(
                    o.status,
                    crate::parallel_theorems::LeafTheoremStatus::Failed(_)
                        | crate::parallel_theorems::LeafTheoremStatus::Panicked
                )
            });
            let any_fallback = outcomes.iter().any(|o| {
                matches!(
                    o.status,
                    crate::parallel_theorems::LeafTheoremStatus::NeedsSerialFallback(_)
                )
            });
            if any_failed {
                drop(frozen_world);
                let _ = self.join_kernel_gate();
                *deferred_failed = true;
                return Vec::new();
            }
            if any_fallback {
                if let Some(e) = self.join_kernel_gate() {
                    drop(frozen_world);
                    *deferred_failed = true;
                    return vec![e];
                }
                let Some(cp) = retry_cp else {
                    drop(frozen_world);
                    *deferred_failed = true;
                    return Vec::new();
                };
                let base_psi_len = cp.base_psi_len;
                let mut retry_plan = crate::parallel_theorems::RetryPlan::new(
                    frozen_world,
                    old_item_psi.unwrap_or_default(),
                    base_psi_len,
                    deferred_leaves,
                    outcomes,
                );
                cp.restore(self);
                let prev_thm = self.pass.theorem_workers;
                self.pass.theorem_workers = 1;
                let prev_kw = self.pass.kernel_pool.swap_width(1);
                self.pass.kernel_replay.arm();
                let retry_demand = crate::demand::DemandContext::for_file_with_extends(
                    module,
                    &file,
                    &ext_extends,
                );
                let retry_prev_demand = self
                    .pass
                    .demand
                    .replace(heather_kernel::rc::Rc::clone(&retry_demand));
                let mut retry_out_of_order = false;
                let mut retry_order_seq = 0usize;
                let mut no_deferred = Vec::new();
                let mut no_old_psi = None;
                ordered_errs.clear();
                for idx in 0..file.items.len() {
                    if self.policy.interrupted() {
                        ordered_errs.push((
                            retry_order_seq,
                            ElabError::Elab {
                                msg: "the check was interrupted".into(),
                                span: lint::item_span(&file.items[idx]),
                            },
                        ));
                        break;
                    }
                    self.check_item_demand(
                        module,
                        &file,
                        src,
                        idx,
                        &plan,
                        &lint_source,
                        &retry_demand,
                        &mut retry_out_of_order,
                        &mut retry_order_seq,
                        &mut no_deferred,
                        &mut no_old_psi,
                        Some(&mut retry_plan),
                        deferred_failed,
                        &mut ordered_errs,
                    );
                }
                self.pass.demand = retry_prev_demand;
                self.pass.container_decls.take();
                self.pass.kernel_replay.finish();
                self.pass.kernel_pool.swap_width(prev_kw);
                self.pass.theorem_workers = prev_thm;
                ordered_errs.sort_by_key(|(seq, _)| *seq);
                return ordered_errs.into_iter().map(|(_, e)| e).collect();
            }
            drop(frozen_world);
            drop(retry_cp);
            crate::parallel_theorems::commit_single_file_outcomes(
                self,
                &deferred_leaves,
                outcomes,
            );
        }

        ordered_errs.sort_by_key(|(seq, _)| *seq);
        let mut errs: Vec<ElabError> = ordered_errs.into_iter().map(|(_, e)| e).collect();
        // The join (`docs/kernel/parallel-kernel-gate-design.md` §5). This is the
        // path `check_module_delta` runs inside, so the semantic image, the
        // declaration cache and `heather check`'s verdict all sit behind it.
        if let Some(e) = self.join_kernel_gate() {
            *deferred_failed = true;
            errs.push(e);
        }
        errs
    }

    /// Error-collecting variant of [`Self::elab_item_demand`] for
    /// [`Self::check_module_pass`] (`heather check` & `--expectations`).
    #[allow(clippy::too_many_arguments)]
    fn check_item_demand(
        &mut self,
        module: &str,
        file: &heather_syntax::File,
        src: &str,
        idx: usize,
        plan: &ItemPlan,
        lint_source: &lint::Source<'_>,
        demand_ctx: &crate::demand::DemandContext,
        out_of_order: &mut bool,
        order_seq: &mut usize,
        deferred_leaves: &mut Vec<crate::parallel_theorems::DeferredLeafTheorem>,
        old_item_psi: &mut Option<HashMap<(usize, usize), (usize, usize)>>,
        mut retry_plan: Option<&mut crate::parallel_theorems::RetryPlan>,
        deferred_failed: &mut bool,
        errs: &mut Vec<(usize, ElabError)>,
    ) {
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
            ItemStatus::Committed | ItemStatus::Poisoned => {
                // Preserve 1-to-1 slice indexing for non-first mutual group
                // members when items elaborate in source order (`slice_replay`).
                if rep != idx && !*out_of_order {
                    let item = &file.items[idx];
                    let span = lint::item_span(item);
                    let src_slice = slice_source(file, src, idx, plan);
                    let forced = DeltasMut(self).slice_forced(&slice_names(file, idx, plan));
                    let slice_mark = Deltas(self).slice_begin();
                    let unsealing = heather_kernel::unseal::Recording::start();
                    let gluing = heather_kernel::withheld::Recording::start();
                    if !forced
                        && DeltasMut(self).try_replay_slice(
                            idx,
                            &src_slice,
                            span.start,
                            item_is_inert(item, idx, plan),
                        )
                    {
                        if let Some(mark) = slice_mark {
                            DeltasMut(self).slice_end(
                                mark,
                                src_slice,
                                span.start,
                                true,
                                unsealing.finish(),
                                gluing.finish(),
                            );
                        }
                    } else if let Some(mark) = slice_mark {
                        DeltasMut(self).slice_elaborated();
                        DeltasMut(self).slice_end(
                            mark,
                            src_slice,
                            span.start,
                            false,
                            unsealing.finish(),
                            gluing.finish(),
                        );
                    }
                }
                return;
            }
            ItemStatus::Active(_) => {
                let seq = *order_seq;
                *order_seq += 1;
                errs.push((
                    seq,
                    demand_ctx.format_cycle(rep_id, lint::item_span(&file.items[rep])),
                ));
                return;
            }
            ItemStatus::Unvisited => {}
        }

        let item = &file.items[rep];
        if self.policy.interrupted() {
            let seq = *order_seq;
            *order_seq += 1;
            errs.push((
                seq,
                ElabError::Elab {
                    msg: "the check was interrupted".into(),
                    span: lint::item_span(item),
                },
            ));
            return;
        }
        let name = item_timing_name(item);
        let span = lint::item_span(item);
        let slice_source = slice_source(file, src, rep, plan);
        let slice_start = span.start;
        let forced = DeltasMut(self).slice_forced(&slice_names(file, rep, plan));

        if !*out_of_order && !forced {
            let psi_before = self.psi.bindings.len();
            let slice_mark = Deltas(self).slice_begin();
            let unsealing = heather_kernel::unseal::Recording::start();
            let gluing = heather_kernel::withheld::Recording::start();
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
                        gluing.finish(),
                    );
                }
                let psi_after = self.psi.bindings.len();
                if let Some(map) = old_item_psi.as_mut() {
                    map.insert((0, rep), (psi_before, psi_after));
                }
                if let Some(retry) = retry_plan.as_deref_mut() {
                    retry.record_item_committed(self, 0, rep, psi_before, psi_after);
                }
                *order_seq += 1;
                demand_ctx.mark_committed(&members);
                return;
            }
        }

        let needs_checkpoint = needs_demand_checkpoint(item, rep, plan);

        demand_ctx.push_active(&members, name.clone(), span);
        loop {
            demand_ctx.take_pending();
            self.memos.omega_memo.borrow_mut().clear();
            // Import usage spans this whole module. Discard only events
            // from suspended attempts, just as the full checkpoint does.
            let checkpoint = needs_checkpoint.then(|| self.module_pass_checkpoint());
            let simple_marks = (!needs_checkpoint).then(|| {
                (
                    self.pass.warnings.borrow().len(),
                    self.pass.omega_reports.borrow().len(),
                    self.pass.omega_failure_reports.borrow().len(),
                    self.pass.import_usage.borrow().len(),
                    crate::stats::rows_mark(),
                )
            });
            let warn_mark = self.pass.warnings.borrow().len();
            let item_scope = stats::scope(stats::ScopeKind::Item, module, &name);
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(Some(std::sync::Arc::from(name.as_str())));
            }
            let psi_before_item = self.psi.bindings.len();
            let slice_mark = Deltas(self).slice_begin();
            let unsealing = heather_kernel::unseal::Recording::start();
            let gluing = heather_kernel::withheld::Recording::start();
            if let Some(retry) = retry_plan.as_deref_mut()
                && let Item::Decl(decl) = item
                && retry.has_preproved(0, rep)
            {
                self.pass.container_at.set(rep);
                if let Some((warns, mut mapped_unsealed, mut mapped_glued)) =
                    retry.try_commit_preproved_leaf(self, 0, rep, item, decl, demand_ctx)
                {
                    #[cfg(feature = "value-metrics")]
                    if let Some(metrics) = &self.policy.value_metrics {
                        metrics.set_current_item(None);
                    }
                    drop(item_scope);
                    self.pass.warnings.borrow_mut().extend(warns);
                    mapped_unsealed.extend(unsealing.finish());
                    mapped_unsealed.sort_unstable();
                    mapped_unsealed.dedup();
                    mapped_glued.extend(gluing.finish());
                    mapped_glued.sort_unstable();
                    mapped_glued.dedup();
                    if let Some(mark) = slice_mark {
                        DeltasMut(self).slice_elaborated();
                        DeltasMut(self).slice_end(
                            mark,
                            slice_source,
                            slice_start,
                            false,
                            mapped_unsealed,
                            mapped_glued,
                        );
                    }
                    *order_seq += 1;
                    demand_ctx.pop_active(&members, ItemStatus::Committed);
                    return;
                }
            }
            let mut deferred_outcome = None;
            if crate::parallel_theorems::can_defer_leaf_theorems(self)
                && crate::parallel_theorems::is_leaf_theorem_item(item, rep, plan)
                && let Item::Decl(decl) = item
                && !crate::parallel_theorems::body_mentions_unvisited_item(
                    demand_ctx, module, decl,
                )
            {
                self.pass.container_at.set(rep);
                let seq = *order_seq;
                match crate::parallel_theorems::ParallelTheoremsMut(self).try_defer_leaf_theorem(
                    seq,
                    0,
                    module,
                    rep,
                    item,
                    decl,
                    demand_ctx,
                    warn_mark,
                ) {
                    crate::parallel_theorems::StmtDeferOutcome::Deferred(mut job) => {
                        *order_seq += 1;
                        #[cfg(feature = "value-metrics")]
                        if let Some(metrics) = &self.policy.value_metrics {
                            metrics.set_current_item(None);
                        }
                        drop(item_scope);
                        if let Some(map) = old_item_psi.as_mut() {
                            map.insert((0, rep), (psi_before_item, self.psi.bindings.len()));
                        }
                        let unsealed_phase_a = unsealing.finish();
                        let glued_phase_a = gluing.finish();
                        if let Some(mark) = slice_mark {
                            DeltasMut(self).slice_elaborated();
                            DeltasMut(self).slice_end(
                                mark,
                                slice_source,
                                slice_start,
                                false,
                                unsealed_phase_a,
                                glued_phase_a,
                            );
                            job.slice_idx = self
                                .pass
                                .module_journal
                                .borrow()
                                .as_ref()
                                .and_then(|j| j.items.len().checked_sub(1));
                        }
                        deferred_leaves.push(job);
                        demand_ctx.pop_active(&members, ItemStatus::Committed);
                        return;
                    }
                    crate::parallel_theorems::StmtDeferOutcome::NotDeferrable => {}
                    crate::parallel_theorems::StmtDeferOutcome::PendingDemand => {
                        deferred_outcome = Some(err("internal: pending demand", span));
                    }
                    crate::parallel_theorems::StmtDeferOutcome::Failed(e) => {
                        deferred_outcome = Some(Err(e));
                    }
                }
            }
            let r = match deferred_outcome {
                Some(r) => r,
                None => self.elab_item_at(file, rep, item, plan),
            };
            #[cfg(feature = "value-metrics")]
            if let Some(metrics) = &self.policy.value_metrics {
                metrics.set_current_item(None);
            }
            drop(item_scope);

            if let Some(need) = demand_ctx.take_pending_after(r.is_err()) {
                if !self.pass.kernel_pool.is_inline()
                    && let Some(e) = self.join_kernel_gate()
                {
                    *deferred_failed = true;
                    demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                    let seq = *order_seq;
                    *order_seq += 1;
                    errs.push((seq, e));
                    return;
                }
                if let Some(cp) = checkpoint {
                    stats::suspend_item(self.restore_demand_attempt(cp));
                } else if let Some((w, o, of, imports, rows)) = simple_marks {
                    self.pass.warnings.borrow_mut().truncate(w);
                    self.pass.omega_reports.borrow_mut().truncate(o);
                    self.pass.omega_failure_reports.borrow_mut().truncate(of);
                    self.pass.import_usage.borrow_mut().truncate(imports);
                    self.pass.pending_derived.borrow_mut().clear();
                    self.attempt = crate::attempt::DeclAttempt::default();
                    self.scope = crate::lifetimes::DynamicScope::default();
                    stats::suspend_item(rows);
                }
                match need {
                    DemandNeed::Items(targets) => {
                        if !*out_of_order {
                            *out_of_order = true;
                            DeltasMut(self).slices_out_of_order();
                        }
                        for target in targets {
                            self.check_item_demand(
                                module,
                                file,
                                src,
                                target.item_idx,
                                plan,
                                lint_source,
                                demand_ctx,
                                out_of_order,
                                order_seq,
                                deferred_leaves,
                                old_item_psi,
                                retry_plan.as_deref_mut(),
                                deferred_failed,
                                errs,
                            );
                        }
                        continue;
                    }
                    DemandNeed::Cycle { target, span: cyc_span } => {
                        let seq = *order_seq;
                        *order_seq += 1;
                        errs.push((seq, demand_ctx.format_cycle(target, cyc_span)));
                        demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                        return;
                    }
                }
            }

            if let Err(e) = r {
                self.pass.pending_derived.borrow_mut().clear();
                self.pass.warnings.borrow_mut().truncate(warn_mark);
                DeltasMut(self).slice_failed(slice_mark, slice_source, slice_start);
                let seq = *order_seq;
                *order_seq += 1;
                errs.push((seq, e));
                if let Some(g) = self.policy.gate.as_ref() {
                    g.abandon(&self.psi);
                }
                demand_ctx.pop_active(&members, ItemStatus::Poisoned);
                return;
            }

            ResolutionMut(self).mint_pending();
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
                    gluing.finish(),
                );
            }
            let psi_after_item = self.psi.bindings.len();
            if let Some(map) = old_item_psi.as_mut() {
                map.insert((0, rep), (psi_before_item, psi_after_item));
            }
            if let Some(retry) = retry_plan.as_deref_mut() {
                retry.record_item_committed(self, 0, rep, psi_before_item, psi_after_item);
            }
            *order_seq += 1;
            demand_ctx.pop_active(&members, ItemStatus::Committed);
            return;
        }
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
        let gluing = heather_kernel::withheld::Recording::start();

        if allow_replay
            && let Some(src_slice) = slice_src.as_deref()
            && DeltasMut(self).try_replay_slice(idx, src_slice, slice_start, item_is_inert(item, idx, &pm.plan))
        {
            if let Some(mark) = slice_mark {
                DeltasMut(self).slice_end(mark, src_slice.to_string(), slice_start, true, unsealing.finish(), gluing.finish());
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
                DeltasMut(self).slice_end(mark, src_slice, slice_start, false, unsealing.finish(), gluing.finish());
            }
        }
        (r, elapsed, false)
    }

    /// Clean up per-container state after stepping through a [`ProbeModule`].
    pub fn finish_probe_module(&mut self) {
        self.pass.container_decls.take();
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
