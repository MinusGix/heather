//! Stage 3: parallel elaboration of ordinary proposition leaf theorem bodies
//! (`docs/language/package-order-independence-design.md` §7.3, §9 Stage 3).
//!
//! Ordinary proposition `theorem`s (`!sealing::carries_data(&psi, &stmt)`,
//! not `evidence`, not `csimp`, not `decreases`/`partial`/loop, not in a
//! mutual group) bind `body: None` in Ψ, so no downstream signature, `fn`
//! body, or registry ever unfolds them — referencing them needs only their
//! elaborated statement.
//!
//! When `theorem_workers > 1`:
//! - **Phase A (Spine):** elaborate signatures, `fn`s, inductives, classes,
//!   instances, registries, `carries_data` theorems, etc. For each eligible
//!   leaf theorem, elaborate and kernel-check its statement, confirm
//!   `!sealing::carries_data`, snapshot `Rc<CommittedWorld>` immediately
//!   *before* committing its opaque binding (preventing self-reference and
//!   circular proofs by construction), commit `body: None` at its canonical
//!   Ψ position, and enqueue the proof body.
//! - **Phase B (Parallel leaf proofs):** elaborate, kernel-check, and lint
//!   the queued leaf theorem proofs in parallel across `std::thread::scope`
//!   workers over their frozen `CommittedWorld` snapshots (or inline when
//!   only one leaf theorem is queued).
//! - **Phase C (Canonical commit):** iterate worker outcomes in strict
//!   canonical queue order — merging provenance (with transitive
//!   re-propagation across the pass so `--deny-axioms` is exact), warnings,
//!   omega reports, info items, emission findings, name lookups, stats,
//!   module-delta slices, and `DeclRecord` entries.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::subst::{GlobalPositionCollector, GlobalReindexer, ReindexConstMiss};
use heather_kernel::term::{
    GlobalBinding, GlobalCtx, GlobalRef, LocalCtx, LocalVar, Term, Type, Withheld,
};
use heather_syntax::{Decl, DeclKind, Expr, ExprKind, Item, Span, Visibility};

use crate::application::{ParamMeta, has_implicit_mark, skel_of_ty};
use crate::attempt::DeclAttempt;
use crate::context::{Cx, DictBinder, TyVar};
use crate::decl_record::DeclRecord;
use crate::declarations::DeclarationsMut;
use crate::defaults::Defaults;
use crate::demand::{DemandContext, ItemStatus};
use crate::demand_index::{DemandIndex, ItemId};
use crate::diagnostics::{ElabError, Warning};
use crate::dispatch::{Carriers, Operators};
use crate::interfaces::InterfaceDefs;
use crate::lifetimes::{ContainerDecls, DynamicScope, Memos, ModulePass, Policy};
use crate::module_delta::DeltaEvent;
use crate::name_lookup::NameLookup;
use crate::names::{GlobalRegistration, NameKind, Scope, qkey, split_qual};
use crate::recursion::SelfRef;
use crate::refusals::Refusals;
use crate::traits::Classes;
use crate::{
    CommittedWorld, Elaborator, EmissionFinding, IMPLICIT_MARK_REFUSED, InfoItem, ItemPlan,
    LintProfile, OmegaReport, PendingDecl, R, Shared, application, base_name, datarepr, err,
    gate, host, lint, loops, measure, names, pool, sealing, stats,
};

// Compile-time proof that the snapshot and worker payloads cross thread
// boundaries with zero `unsafe`.
const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<CommittedWorld>();
    assert_send_sync::<DeferredLeafTheorem>();
    assert_send_sync::<WorkerConfig>();
    assert_send_sync::<LeafTheoremOutcome>();
};

/// One leaf theorem deferred during Phase A for parallel proof elaboration in
/// Phase B.
pub(crate) struct DeferredLeafTheorem {
    /// Canonical order index across the pass.
    pub(crate) _order_seq: usize,
    /// Owning module index (`0` for single-module passes, `mod_idx` for cyclic SCCs).
    pub(crate) mod_idx: usize,
    /// Canonical owning module name.
    pub(crate) module: String,
    /// Owning item index (`rep`) in its file.
    pub(crate) item_idx: usize,
    /// Absolute Ψ index where this theorem's opaque binding landed in Phase A.
    pub(crate) abs: u32,
    /// Surface declaration name (for diagnostics and dependency checks).
    pub(crate) name: String,
    /// Item span in its source file.
    pub(crate) span: Span,
    /// Opaque `GlobalBinding` committed at `abs` in Phase A (checked against
    /// the worker's binding to catch any unexpected deviation).
    pub(crate) expected_binding: GlobalBinding,
    /// Owning module `Scope` active when this theorem was deferred.
    pub(crate) scope: Scope,
    /// Snapshot of `DemandContext` item statuses at deferral time.
    pub(crate) demand_statuses: Vec<Vec<ItemStatus>>,
    /// Snapshot of `container_decls` for forward-reference diagnostics.
    pub(crate) container_decls: ContainerDecls,
    /// Container item cursor for forward-reference diagnostics.
    pub(crate) container_at: usize,
    /// Snapshot of `unfold_refusals` at `world_before`.
    pub(crate) unfold_refusals: HashMap<String, String>,
    /// Item visibility (`priv`/`pkg`/`pub`).
    pub(crate) decl_visibility: Visibility,
    /// Module lint profile.
    pub(crate) lint_profile: LintProfile,
    /// Canonical warning insertion index in `self.pass.warnings` (single-file)
    /// or `per_mod_warnings[mod_idx]` (cyclic SCC).
    pub(crate) warn_slot: usize,
    /// Canonical insertion slots for pass-level side buffers.
    pub(crate) omega_slot: usize,
    pub(crate) omega_failure_slot: usize,
    pub(crate) info_slot: usize,
    pub(crate) emission_slot: usize,
    /// Journal `DeltaEvent::Global` index (when `module_journal` is active).
    pub(crate) event_idx: Option<usize>,
    /// Journal `ItemSlice` index (when `module_journal` is active in single-file passes).
    pub(crate) slice_idx: Option<usize>,
    /// `DeclRecord` index in `recorded_decls` (when `capture_records` is active).
    pub(crate) record_idx: Option<usize>,
    /// Sealed proofs opened while checking the statement in Phase A.
    pub(crate) stmt_unsealed: Vec<usize>,
    /// Withheld `interface fn` bodies observed while checking the statement in Phase A.
    pub(crate) stmt_glued: Vec<usize>,
    /// O(1) `Shared` snapshots of ambient registries at `world_before` (`abs`).
    /// None of these mutate on deferred `theorem` commits, so cloning their
    /// `Shared` handles is a refcount bump in Phase A and guarantees workers
    /// never observe future `instance`, `designation`, `datarepr`, `evidence`,
    /// `register`, or `interface` declarations committed later in Phase A.
    pub(crate) traits: Shared<crate::traits::Traits>,
    pub(crate) representations: Shared<crate::Representations>,
    pub(crate) meta_programs: Shared<crate::MetaPrograms>,
    pub(crate) interfaces: Shared<crate::interfaces::Interfaces>,
    /// O(1) snapshot of active withheld `interface fn` boundary at `world_before`.
    pub(crate) withheld: Option<Rc<Withheld>>,
}

/// Read-only policy & environment snapshot shared across all Phase B workers.
pub(crate) struct WorkerConfig {
    pub(crate) gate: Option<Arc<dyn gate::KernelGate>>,
    pub(crate) fuel: u64,
    pub(crate) review_lints: bool,
    pub(crate) meaning_check: bool,
    pub(crate) native_tactics: HashMap<String, fn() -> Box<dyn host::NativeTactic>>,
    pub(crate) collect_emission_findings: bool,
    pub(crate) owed_checks_forgotten: bool,
    pub(crate) recursion_plan_skipped: bool,
    pub(crate) tactics_on_kernel: bool,
    pub(crate) probe_deadline: Option<std::time::Instant>,
    pub(crate) probe_max_requests: Option<usize>,
    pub(crate) probe_requests_made: Option<Arc<AtomicUsize>>,
    pub(crate) collect_info: bool,
    pub(crate) record_name_lookups: bool,
    pub(crate) collect_stats: bool,
    pub(crate) demand_index: Arc<DemandIndex>,
}

impl WorkerConfig {
    pub(crate) fn capture(elab: &Elaborator, demand_index: Arc<DemandIndex>) -> Self {
        Self {
            gate: elab.policy.gate.clone(),
            fuel: elab.policy.fuel,
            review_lints: elab.policy.review_lints,
            meaning_check: elab.policy.meaning_check,
            native_tactics: elab.policy.native_tactics.borrow().clone(),
            collect_emission_findings: elab.policy.emission_findings.is_some(),
            owed_checks_forgotten: elab.policy.owed_checks_forgotten,
            recursion_plan_skipped: elab.policy.recursion_plan_skipped,
            tactics_on_kernel: elab.policy.tactics_on_kernel,
            probe_deadline: elab.policy.probe_deadline,
            probe_max_requests: elab.policy.probe_max_requests,
            probe_requests_made: elab.policy.probe_requests_made.clone(),
            collect_info: elab.policy.info.is_some(),
            record_name_lookups: names::is_recording_name_lookups(),
            collect_stats: stats::collecting(),
            demand_index,
        }
    }
}

/// Result of attempting to defer an item during Phase A.
pub(crate) enum StmtDeferOutcome {
    /// Statement checked and committed opaque; proof body queued for Phase B.
    Deferred(DeferredLeafTheorem),
    /// Item is not an eligible pure leaf theorem (e.g., `carries_data`, or the
    /// statement itself allocated goals/derived instances); run serially.
    NotDeferrable,
    /// Statement elaboration recorded a pending demand in `demand_ctx`.
    PendingDemand,
    /// Statement itself failed elaboration or `kernel_check_type`.
    Failed(ElabError),
}

/// Verified side-channel outputs produced by a Phase B worker checking one
/// deferred leaf theorem.
pub(crate) struct LeafTheoremOk {
    pub(crate) direct_dependencies: Vec<String>,
    pub(crate) warnings: Vec<Warning>,
    pub(crate) omega_reports: Vec<OmegaReport>,
    pub(crate) info: Vec<InfoItem>,
    pub(crate) emission_findings: Vec<EmissionFinding>,
    pub(crate) unsealed: Vec<usize>,
    pub(crate) glued: Vec<usize>,
    pub(crate) import_usage: crate::import_usage::ImportUsage,
    /// Sorted unique Ψ positions `< job.abs` referenced by the gated proof and
    /// statement (`None` if an out-of-scope reference occurred, conservatively
    /// disabling reuse across Ψ shifts).
    pub(crate) proof_deps: Option<Vec<usize>>,
}

/// Verified parallel proof payload for a theorem whose only reason for
/// `NeedsSerialFallback` was queueing `pending_derived` entries. If an earlier
/// retried theorem mints all of those derived instances before the retry pass
/// reaches this theorem, its already-verified proof can be reused directly.
pub(crate) struct PendingDerivedReuse {
    pub(crate) ok: LeafTheoremOk,
    pub(crate) pending_derived: Vec<crate::lifetimes::PendingDerived>,
}

/// Outcome of one Phase B worker checking one deferred leaf theorem.
pub(crate) enum LeafTheoremStatus {
    Ok(LeafTheoremOk),
    Failed(ElabError),
    /// The proof body hit an unfulfilled forward demand, wanted to mint a new
    /// derived instance, or lowered to extra Ψ bindings (e.g. recursion-at-top
    /// or measure inference) — retry serially without discarding sibling
    /// parallel leaf theorems.
    NeedsSerialFallback(Option<Box<PendingDerivedReuse>>),
    /// Worker panicked while checking this theorem.
    Panicked,
}

/// Structured Phase B result for one deferred theorem.
pub(crate) struct LeafTheoremOutcome {
    pub(crate) status: LeafTheoremStatus,
    pub(crate) omega_failure_reports: Vec<OmegaReport>,
    pub(crate) name_lookups: Option<BTreeSet<String>>,
    pub(crate) thread_stats: Option<stats::ThreadStats>,
}

/// Whether this elaborator's current configuration permits Stage 3 leaf
/// theorem deferral.
pub(crate) fn can_defer_leaf_theorems(elab: &Elaborator) -> bool {
    if cfg!(target_family = "wasm") || elab.theorem_workers() <= 1 {
        return false;
    }
    // Non-Send or exact-proof-index collectors stay on the serial path.
    if elab.policy.interrupt.is_some()
        || elab.policy.value_metrics.is_some()
        || elab.pass.export_proofs.is_some()
    {
        return false;
    }
    // Only parallelize when any installed `KernelGate` supports worker forking
    // (true for `None`, `NoGate`, `heather-cache::Cache`, and `gate::Except`).
    if let Some(g) = elab.policy.gate.as_ref()
        && g.fork_for_worker().is_none()
    {
        return false;
    }
    elab.scope.member_owner.is_none()
        && elab.scope.instance_scope.is_empty()
        && elab.scope.unfolded.is_empty()
        && elab.scope.generated_depth.get() == 0
}

/// Fast syntactic check: whether `item` at `idx` can be a Stage 3 leaf theorem.
pub(crate) fn is_leaf_theorem_item(item: &Item, idx: usize, plan: &ItemPlan) -> bool {
    if plan.in_group.contains_key(&idx) {
        return false;
    }
    let Item::Decl(decl) = item else {
        return false;
    };
    if decl.kind != DeclKind::Theorem
        || decl.is_evidence
        || decl.is_csimp
        || decl.is_meta
        || decl.is_interface
        || decl.decreases.is_some()
        || decl.partial.is_some()
        || loops::has_loop(decl)
    {
        return false;
    }
    // Declarations with 2+ op-indexed constraint parameters may synthesize a
    // merged class in `merge_linked_constraints`; let those few run serially.
    let constraint_params = decl
        .params
        .iter()
        .filter(|p| p.solver.is_some() && p.name.starts_with("#constraint"))
        .count();
    if constraint_params >= 2 {
        return false;
    }
    true
}

/// Fast syntactic pre-filter: returns `true` if `decl.body` names any symbol
/// currently `Unvisited` in `demand_ctx` (excluding `decl` itself), so
/// forward-referencing theorems in out-of-order files go straight to the
/// demand driver instead of triggering a Phase B fallback.
pub(crate) fn body_mentions_unvisited_item(
    demand_ctx: &DemandContext,
    active_module: &str,
    decl: &Decl,
) -> bool {
    let self_full = decl.name.as_str();
    let self_base = base_name(&decl.name);
    let mut found = false;
    let mut check = |e: &Expr| {
        if found {
            return;
        }
        if let ExprKind::Var(n) = &e.kind {
            if n == self_full || n == self_base {
                return;
            }
            if demand_ctx.name_is_unvisited(active_module, n) {
                found = true;
            }
        }
    };
    for st in &decl.body.stmts {
        match st {
            heather_syntax::ast::Stmt::Let { expr, .. }
            | heather_syntax::ast::Stmt::LetRecord { expr, .. }
            | heather_syntax::ast::Stmt::LetCode { expr, .. } => {
                crate::surface::walk_expr(expr, &mut check);
            }
        }
    }
    crate::surface::walk_expr(&decl.body.result, &mut check);
    for on in &decl.body.ons {
        crate::surface::walk_expr(&on.expr, &mut check);
    }
    found
}

/// Phase A view for statement-only elaboration and deferral of leaf theorems.
pub(crate) struct ParallelTheoremsMut<'e>(pub(crate) &'e mut Elaborator);

impl std::ops::Deref for ParallelTheoremsMut<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl std::ops::DerefMut for ParallelTheoremsMut<'_> {
    fn deref_mut(&mut self) -> &mut Elaborator {
        self.0
    }
}

impl ParallelTheoremsMut<'_> {
    /// Attempt to elaborate only the statement of `decl` (at `(mod_idx, item_idx)`),
    /// confirm `!sealing::carries_data`, commit its opaque binding (`body: None`)
    /// at its canonical Ψ position, and return a [`DeferredLeafTheorem`] for
    /// Phase B.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_defer_leaf_theorem(
        &mut self,
        order_seq: usize,
        mod_idx: usize,
        module: &str,
        item_idx: usize,
        item: &Item,
        decl: &Decl,
        demand_ctx: &DemandContext,
        warn_slot: usize,
    ) -> StmtDeferOutcome {
        let prev_vis = self.pass.decl_visibility.replace(item.visibility());
        let owner = decl.name.rsplit_once("::").map(|(o, _)| o.to_string());
        let stmt_warn_mark = self.pass.warnings.borrow().len();
        let stmt_j_mark = self.pass.j_rewrite_plans.borrow().len();
        let stmt_omega_mark = self.pass.omega_reports.borrow().len();
        let stmt_omega_fail_mark = self.pass.omega_failure_reports.borrow().len();

        let res = self.scoped(
            |s| &mut s.member_owner,
            owner,
            |me| ParallelTheoremsMut(me).check_leaf_theorem_stmt(decl),
        );

        // Discard statement-phase side buffers: Phase B elaborates the full
        // declaration cleanly over `world_before` and produces the canonical
        // warnings / reports / info items in exact order.
        self.pass.warnings.borrow_mut().truncate(stmt_warn_mark);
        self.pass.j_rewrite_plans.borrow_mut().truncate(stmt_j_mark);
        self.pass.omega_reports.borrow_mut().truncate(stmt_omega_mark);
        self.pass.omega_failure_reports.borrow_mut().truncate(stmt_omega_fail_mark);
        self.pass.pending_derived.borrow_mut().clear();

        let (pending, stmt_unsealed, stmt_glued) = match res {
            Ok(Some(triple)) => triple,
            Ok(None) => {
                self.pass.decl_visibility.set(prev_vis);
                return StmtDeferOutcome::NotDeferrable;
            }
            Err(e) => {
                self.pass.decl_visibility.set(prev_vis);
                if demand_ctx.has_pending() || demand_ctx.has_pending_generators() {
                    return StmtDeferOutcome::PendingDemand;
                }
                return StmtDeferOutcome::Failed(e);
            }
        };

        // Run `demand_principles` before recording `abs`, matching
        // `DeclarationsMut::elab_decl_as` so any on-demand `f::induct` lands at
        // its exact serial Ψ position before this theorem.
        if let Err(e) = DeclarationsMut(self.0).demand_principles(decl) {
            self.pass.decl_visibility.set(prev_vis);
            if demand_ctx.has_pending() || demand_ctx.has_pending_generators() {
                return StmtDeferOutcome::PendingDemand;
            }
            return StmtDeferOutcome::Failed(e);
        }

        let scope = self.names.scope().clone();
        let demand_statuses = demand_ctx.statuses_snapshot();
        let container_decls = self.pass.container_decls.borrow().clone();
        let container_at = self.pass.container_at.get();
        let unfold_refusals = self.pass.unfold_refusals.borrow().clone();
        let decl_visibility = self.pass.decl_visibility.get();
        let lint_profile = self.policy.lint_profile;
        let omega_slot = self.pass.omega_reports.borrow().len();
        let omega_failure_slot = self.pass.omega_failure_reports.borrow().len();
        let info_slot = self.policy.info.as_ref().map_or(0, |v| v.borrow().len());
        let emission_slot = self
            .policy
            .emission_findings
            .as_ref()
            .map_or(0, |v| v.borrow().len());

        let abs = self.psi.bindings.len() as u32;
        let traits = self.traits.clone();
        let representations = self.representations.clone();
        let meta_programs = self.meta_programs.clone();
        let interfaces = self.interfaces.clone();
        let withheld = self.delta_psi.withheld.clone();
        let expected_binding = pending.binding.clone();
        let event_idx = self
            .pass
            .module_journal
            .borrow()
            .as_ref()
            .map(|j| j.events.len());

        DeclarationsMut(self.0).commit_decl(pending);
        self.pass.decl_visibility.set(prev_vis);

        StmtDeferOutcome::Deferred(DeferredLeafTheorem {
            _order_seq: order_seq,
            mod_idx,
            module: module.to_string(),
            item_idx,
            abs,
            name: decl.name.clone(),
            span: decl.span,
            expected_binding,
            scope,
            demand_statuses,
            container_decls,
            container_at,
            unfold_refusals,
            decl_visibility,
            lint_profile,
            warn_slot,
            omega_slot,
            omega_failure_slot,
            info_slot,
            emission_slot,
            event_idx,
            slice_idx: None,
            record_idx: None,
            stmt_unsealed,
            stmt_glued,
            traits,
            representations,
            meta_programs,
            interfaces,
            withheld,
        })
    }

    /// Elaborate and kernel-check only the statement of `decl`.
    /// Returns `Ok(Some((PendingDecl, stmt_unsealed)))` if `decl` is a pure
    /// non-`carries_data` leaf theorem, `Ok(None)` if it should run serially,
    /// or `Err(e)` if the statement itself is ill-typed or hit a demand.
    fn check_leaf_theorem_stmt(&mut self, decl: &Decl) -> R<Option<(PendingDecl, Vec<usize>, Vec<usize>)>> {
        if !decl.unfolding.is_empty() {
            let keys = InterfaceDefs(self).unfolding_keys(decl)?;
            InterfaceDefs(self).observe_unfolded(&keys);
            let mut inner = decl.clone();
            inner.unfolding.clear();
            self.scope.unfolded.extend(keys.iter().cloned());
            self.refresh_delta_psi();
            let out = self.check_leaf_theorem_stmt(&inner);
            let keep = self.scope.unfolded.len() - keys.len();
            self.scope.unfolded.truncate(keep);
            self.refresh_delta_psi();
            return out;
        }

        self.attempt.prepare();
        self.pass.pending_derived.borrow_mut().clear();
        let res = self.check_leaf_theorem_stmt_inner(decl);
        self.attempt.op_fallback_uses.borrow_mut().clear();
        self.attempt.finish();
        self.refresh_delta_psi();
        res
    }

    fn check_leaf_theorem_stmt_inner(&mut self, decl: &Decl) -> R<Option<(PendingDecl, Vec<usize>, Vec<usize>)>> {
        let zero = Span { start: 0, end: 0 };
        let empty_body = || heather_syntax::Block {
            stmts: Vec::new(),
            result: Box::new(heather_syntax::Expr {
                kind: heather_syntax::ExprKind::Hole(None),
                span: zero,
            }),
            ons: Vec::new(),
            span: zero,
        };
        let surface_orig = Decl {
            visibility: decl.visibility,
            kind: decl.kind,
            is_meta: decl.is_meta,
            is_evidence: decl.is_evidence,
            is_csimp: decl.is_csimp,
            is_interface: decl.is_interface,
            is_spec: decl.is_spec,
            value: decl.value,
            name: decl.name.clone(),
            tyvars: decl.tyvars.clone(),
            params: decl.params.clone(),
            result: decl.result.clone(),
            return_view: decl.return_view.clone(),
            decreases: decl.decreases.clone(),
            depth: decl.depth.clone(),
            partial: decl.partial.clone(),
            unfolding: decl.unfolding.clone(),
            elaborates: decl.elaborates.clone(),
            body: empty_body(),
            span: decl.span,
        };
        let expanded;
        let (decl, ambiguous, symbols) = match Classes(self).expand_constraints(decl)? {
            None => (decl, Vec::new(), Vec::new()),
            Some(x) => {
                expanded = Decl {
                    params: x.params,
                    ..surface_orig.clone()
                };
                (&expanded, x.ambiguous, x.symbols)
            }
        };
        if NameLookup(self).own_declares(&decl.name, &[NameKind::Global]) {
            return err(format!("duplicate name `{}`", decl.name), decl.span);
        }
        NameLookup(self).check_declarable(&decl.name, decl.span)?;
        let member = match decl.name.rsplit_once("::") {
            Some((owner, base))
                if owner.contains("::")
                    && NameLookup(self)
                        .key_of_kinds(owner, &[NameKind::Inductive])
                        .is_some() =>
            {
                Some((owner, base))
            }
            _ => split_qual(&decl.name),
        };
        if let Some((owner, base)) = member {
            if !Carriers(self).names_a_carrier(owner) {
                if Carriers(self).names_a_function(owner) {
                    let scope = self.names.scope();
                    if owner == scope.module
                        || scope.imports_module(owner)
                        || scope.imports.iter().any(|i| i.short_qualifier() == owner)
                        || owner == names::PRELUDE_MODULE
                    {
                        return err(
                            format!(
                                "`{}` would read as `{base}` in the module `{owner}`, not \
                                 as a member of the function `{owner}` — rename the \
                                 function or the module",
                                decl.name
                            ),
                            decl.span,
                        );
                    }
                } else if self.lookup_global(owner).is_some() {
                    return err(
                        format!(
                            "`{owner}` is a theorem, so `{}` attaches to nothing — \
                             members belong to types and functions; name a lemma \
                             about it on its own",
                            decl.name
                        ),
                        decl.span,
                    );
                } else {
                    return err(
                        format!(
                            "`{owner}` is not a type, a type former or a function in \
                             scope, so `{}` attaches to nothing — a member declaration \
                             is `fn <Type>::{base}(…)` or `theorem <function>::{base}(…)`, \
                             and the owner must be declared (or be a kernel type) \
                             before it",
                            decl.name
                        ),
                        decl.span,
                    );
                }
            }
            if base.is_empty() {
                return err("a member needs a name after `::`", decl.span);
            }
        }
        if let Some(rv) = &decl.return_view {
            match rv {
                heather_syntax::ReturnView::Elided => {
                    if !decl.params.iter().any(|p| !p.implicit) {
                        return err(
                            format!(
                                "elided returned view `→ &T` on `{}` needs an explicit parameter to borrow from",
                                decl.name
                            ),
                            decl.result.span,
                        );
                    }
                }
                heather_syntax::ReturnView::Components(components) => {
                    crate::return_tuples::check_component_views(decl, components)?;
                }
                heather_syntax::ReturnView::Places(places) => {
                    if places.is_empty() {
                        return err(
                            "returned-view region `&{…}` must name at least one parameter or place",
                            decl.result.span,
                        );
                    }
                    for place in places {
                        let Some(root) = heather_syntax::place_root(place) else {
                            return err(
                                "a returned-view region `&{…}` names a parameter or a place of one (`x`, `x.f`, `x[lo..hi]`)",
                                place.span,
                            );
                        };
                        if !decl.params.iter().any(|p| p.name == root) {
                            return err(
                                format!(
                                    "returned-view region `&{{…}}` names `{root}`, which is not a parameter of `{}`",
                                    decl.name
                                ),
                                place.span,
                            );
                        }
                    }
                }
            }
        }
        self.attempt.goal_arena.configure(0, 0);
        self.refresh_delta_psi();
        for (i, p) in decl.params.iter().enumerate() {
            let Some(default) = p.default.as_deref() else { continue };
            let mentions = |n: &String| {
                datarepr::mentions_free(default, std::slice::from_ref(n), &mut Vec::new())
            };
            if let Some(t) = decl
                .tyvars
                .iter()
                .map(|t| &t.name)
                .find(|n| measure::mentions_context(default, n))
            {
                return err(
                    format!(
                        "`{}`'s default mentions the type parameter `{t}`, and a default cannot \
                         mention a type parameter yet (issues/parameter-defaults-mention-type-parameters.md): \
                         its expected type already says what `{t}` is at each call",
                        p.name
                    ),
                    default.span,
                );
            }
            if let Some(later) = decl.params[i..].iter().map(|q| &q.name).find(|n| mentions(n)) {
                let whose = if *later == p.name {
                    "its own parameter".to_string()
                } else {
                    format!("the later parameter `{later}`")
                };
                return err(
                    format!(
                        "`{}`'s default mentions {whose}: a default reads only the parameters \
                         before it, whose arguments the call has already given",
                        p.name
                    ),
                    default.span,
                );
            }
        }

        let mut cx = Cx::empty();
        cx.index_ambiguity = ambiguous.into();
        for s in symbols {
            Operators::check_symbol_free(&cx.op_locals, &s.0, decl.span)?;
            cx.op_locals.push(s);
        }
        let mut param_info: Vec<(Type, Level)> = Vec::new();
        for (i, tv) in decl.tyvars.iter().enumerate() {
            let name = &tv.name;
            if decl.tyvars[..i].iter().any(|o| o.name == *name) {
                return err(format!("duplicate type parameter `{name}`"), decl.span);
            }
            if decl.params.iter().any(|p| p.name == *name) {
                return err(
                    format!(
                        "`{name}` is both a type parameter and a parameter of `{}`",
                        decl.name
                    ),
                    decl.span,
                );
            }
            let level = Level::constant(tv.level);
            let (ty, lvl) = (Type::Ty(level.clone()), Level::constant(tv.level + 1));
            cx.push(name.clone(), ty.clone(), lvl.clone());
            cx.tyvars.push(TyVar {
                name: name.clone(),
                ty: Type::El {
                    level: level.clone(),
                    tm: Rc::new(Term::Var(LocalVar(0))),
                },
                level,
                depth: cx.names.len(),
            });
            param_info.push((ty, lvl));
        }
        for p in &decl.params {
            Classes(self).check_constraint_param(p)?;
            let (ty, lvl) = self.elab_ty(&cx, &p.ty)?;
            if let Some(default) = p.default.as_deref() {
                Defaults(self).check_default_at_declaration(
                    &cx,
                    &decl.name,
                    &p.name,
                    default,
                    &ty,
                    &lvl,
                )?;
            }
            if let Some(r) = Classes(self).class_ref_of_ty(&p.ty)
                && !r.args.is_empty()
            {
                cx.dicts.push(Rc::new(DictBinder {
                    name: p.name.clone(),
                    class: r.name,
                    carrier: r.args[0].clone(),
                    index: r.index,
                }));
            }
            cx.push_skel(p.name.clone(), ty.clone(), lvl.clone(), skel_of_ty(&p.ty));
            if let Some(sym) = &p.symbol {
                Operators::check_symbol_free(&cx.op_locals, sym, p.span)?;
                cx.op_locals.push((sym.clone(), p.name.clone()));
            }
            if let Type::Ty(level) = &ty {
                cx.tyvars.push(TyVar {
                    name: p.name.clone(),
                    ty: Type::El {
                        level: level.clone(),
                        tm: Rc::new(Term::Var(LocalVar(0))),
                    },
                    level: level.clone(),
                    depth: cx.names.len(),
                });
            }
            param_info.push((ty, lvl));
        }
        if has_implicit_mark(&decl.result) {
            return err(IMPLICIT_MARK_REFUSED, decl.result.span);
        }
        let (res_ty, res_lvl) = self.elab_ty(&cx, &decl.result)?;

        if self.pass.demand.as_ref().is_some_and(|d| d.has_pending()) {
            return err("internal: restarting statement for pending demand", decl.span);
        }
        // If the statement itself allocated goals, lifted proofs, or derived
        // instances, let the normal serial declaration pipeline handle it.
        if self.attempt.goal_arena.mark() > 0
            || self.attempt.goal_arena.restart_requested()
            || !self.pass.pending_derived.borrow().is_empty()
            || !self.attempt.op_fallback_uses.borrow().is_empty()
        {
            return Ok(None);
        }

        let empty_cx = Cx::empty();
        let n_params = param_info.len() as u32;
        let mut stmt = match self.emit_ty(&empty_cx, &res_ty, n_params) {
            Some(r) => r,
            None => res_ty,
        };
        let mut stmt_lvl = res_lvl;
        for (i, (dom, dom_lvl)) in param_info.into_iter().enumerate().rev() {
            let dom = match self.emit_ty(&empty_cx, &dom, i as u32) {
                Some(r) => r,
                None => dom,
            };
            stmt = Type::Pi {
                dom_level: dom_lvl.clone(),
                cod_level: stmt_lvl.clone(),
                dom: Rc::new(dom),
                cod: Rc::new(stmt),
            };
            stmt_lvl = Level::max(dom_lvl, stmt_lvl);
        }

        // Data-carrying theorems (`Decidable`, `Sigma`, witness records) keep a
        // sealed proof that downstream items may open — never defer them.
        if sealing::carries_data(&self.psi, &stmt) {
            return Ok(None);
        }

        let gated;
        let check_psi = match self.delta_psi.withheld.clone() {
            Some(withheld) => {
                gated = Rc::new(self.psi.withholding(Some(withheld)));
                &gated
            }
            None => &self.psi.0,
        };
        let empty = LocalCtx::nil();
        let recording = heather_kernel::unseal::Recording::start();
        let glued_recording = heather_kernel::withheld::Recording::start();
        stats::time_kernel(|| self.kernel_check_type(check_psi, Layer::Prog, &empty, &stmt, &stmt_lvl))
            .map_err(|e| {
                Refusals(self).kernel_refusal(
                    &decl.name,
                    decl.span,
                    e,
                    check_psi,
                    Layer::Prog,
                    &empty,
                    None,
                    &stmt,
                    &stmt_lvl,
                )
            })?;
        let stmt_unsealed = recording.finish();
        let stmt_glued = glued_recording.finish();

        let default_scope = Rc::new(self.names.scope().clone());
        let params = Rc::new(
            decl.tyvars
                .iter()
                .map(|t| ParamMeta {
                    name: t.name.clone(),
                    implicit: true,
                    is_type: true,
                    is_self: false,
                    mode: Default::default(),
                    skel: None,
                    solver: None,
                    default: None,
                })
                .chain(decl.params.iter().enumerate().map(|(i, p)| ParamMeta {
                    name: p.name.clone(),
                    implicit: p.implicit,
                    is_type: false,
                    is_self: p.is_self,
                    mode: p.mode,
                    skel: skel_of_ty(&p.ty),
                    solver: p.solver.map(|_| Rc::new(p.ty.clone())),
                    default: p.default.as_ref().map(|e| {
                        Rc::new(application::ParamDefault {
                            expr: (**e).clone(),
                            scope: Rc::clone(&default_scope),
                            owner: qkey(self.names.module(), &decl.name),
                            index: decl.tyvars.len() + i,
                        })
                    }),
                }))
                .collect::<Vec<_>>(),
        );
        let binding = GlobalBinding::Tm {
            ctx: LocalCtx::nil(),
            layer: Layer::Code,
            ty: Rc::new(stmt),
            level: stmt_lvl,
            body: None,
        };
        let surface = surface_orig;
        let pending = PendingDecl {
            aux: Vec::new(),
            binding,
            sealed: None,
            export_proof: None,
            is_axiom: false,
            direct_dependencies: Vec::new(),
            registration: GlobalRegistration {
                name: decl.name.clone(),
                key: qkey(self.names.module(), &decl.name),
                params,
                member_base: member.map(|(_, base)| base.to_string()),
                surface: Rc::new(crate::module_image::LazyDecl::from_decl(surface)),
                vis: if decl.visibility != Visibility::Public {
                    decl.visibility
                } else {
                    self.pass.decl_visibility.get()
                },
            },
        };
        Ok(Some((pending, stmt_unsealed, stmt_glued)))
    }
}

/// Build an isolated worker [`Elaborator`] around the shared frozen
/// `CommittedWorld`, truncated in O(1) to `job.abs` via `GlobalCtx::prefix`
/// and `ModulePass::psi_limit = Some(job.abs)` so the worker sees the exact
/// Ψ prefix before `job` without per-theorem CoW copies in Phase A.
fn build_worker_elaborator(
    frozen_world: &Rc<CommittedWorld>,
    job: &DeferredLeafTheorem,
    cfg: &WorkerConfig,
    worker_gate: Option<Arc<dyn gate::KernelGate>>,
) -> Elaborator {
    let mut pass = ModulePass::new();
    pass.kernel_pool = pool::KernelPool::inline();
    pass.theorem_workers = 1;
    pass.psi_limit = Some(job.abs);
    *pass.container_decls.borrow_mut() = job.container_decls.clone();
    pass.container_at.set(job.container_at);
    *pass.unfold_refusals.borrow_mut() = job.unfold_refusals.clone();
    pass.decl_visibility.set(job.decl_visibility);
    let label = format!("{}::{}", names::surface_module_name(&job.module), job.name);
    pass.demand = Some(DemandContext::from_snapshot(
        Arc::clone(&cfg.demand_index),
        job.demand_statuses.clone(),
        ItemId {
            module_idx: job.mod_idx,
            item_idx: job.item_idx,
        },
        label,
        job.span,
    ));

    let mut policy = Policy::new();
    policy.gate = worker_gate;
    policy.fuel = cfg.fuel;
    policy.lint_profile = job.lint_profile;
    policy.review_lints = cfg.review_lints;
    policy.meaning_check = cfg.meaning_check;
    *policy.native_tactics.borrow_mut() = cfg.native_tactics.clone();
    policy.emission_findings = cfg
        .collect_emission_findings
        .then(|| Rc::new(RefCell::new(Vec::new())));
    policy.owed_checks_forgotten = cfg.owed_checks_forgotten;
    policy.recursion_plan_skipped = cfg.recursion_plan_skipped;
    policy.tactics_on_kernel = cfg.tactics_on_kernel;
    policy.probe_deadline = cfg.probe_deadline;
    policy.probe_max_requests = cfg.probe_max_requests;
    policy.probe_requests_made = cfg.probe_requests_made.clone();
    policy.info = cfg.collect_info.then(|| Rc::new(RefCell::new(Vec::new())));

    let prefix_psi = Shared::new(frozen_world.psi.prefix(job.abs as usize));
    let mut committed = (**frozen_world).clone();
    committed.psi = prefix_psi.clone();
    committed.delta_psi = prefix_psi;
    committed.traits = job.traits.clone();
    committed.representations = job.representations.clone();
    committed.meta_programs = job.meta_programs.clone();
    committed.interfaces = job.interfaces.clone();
    if committed.names.module() != job.module {
        committed.names.switch_scope(job.scope.clone());
    }

    let mut worker = Elaborator {
        committed: Rc::new(committed),
        pass,
        attempt: DeclAttempt::default(),
        scope: DynamicScope::default(),
        policy,
        memos: Memos::default(),
    };
    worker.refresh_delta_psi();
    worker
}

fn check_worker_leaf_decl(worker: &mut Elaborator, decl: &Decl) -> R<PendingDecl> {
    let owner = decl.name.rsplit_once("::").map(|(o, _)| o.to_string());
    worker.scoped(|s| &mut s.member_owner, owner, |me| {
        if !decl.unfolding.is_empty() {
            let keys = InterfaceDefs(me).unfolding_keys(decl)?;
            InterfaceDefs(me).observe_unfolded(&keys);
            let mut inner = decl.clone();
            inner.unfolding.clear();
            me.scope.unfolded.extend(keys.iter().cloned());
            me.refresh_delta_psi();
            let out = me.elab_leaf_decl_no_commit(&inner);
            let keep = me.scope.unfolded.len() - keys.len();
            me.scope.unfolded.truncate(keep);
            me.refresh_delta_psi();
            return out;
        }
        me.elab_leaf_decl_no_commit(decl)
    })
}

/// Worker-local `KernelGate` wrapper that records every Ψ position `< psi_limit`
/// referenced by any gated statement or proof body (including lifted aux lemmas)
/// while delegating all gate calls transparently to `inner`.
struct DepRecordingGate {
    inner: Option<Arc<dyn gate::KernelGate>>,
    psi_limit: usize,
    deps: Mutex<Option<Vec<usize>>>,
}

impl DepRecordingGate {
    fn new(inner: Option<Arc<dyn gate::KernelGate>>, psi_limit: usize) -> Self {
        Self {
            inner,
            psi_limit,
            deps: Mutex::new(Some(Vec::new())),
        }
    }

    fn take_deps(&self) -> Option<Vec<usize>> {
        let mut guard = self.deps.lock().unwrap();
        let mut out = guard.take()?;
        out.sort_unstable();
        out.dedup();
        Some(out)
    }
}

impl gate::KernelGate for DepRecordingGate {
    fn admits(&self, psi: &GlobalCtx, item: &gate::GateItem<'_>) -> bool {
        if item.lands_in_psi {
            let scope = psi.bindings.len();
            let ctx_binding = (item.ctx.len() > 0
                || !matches!(item.ctx.base, heather_kernel::term::CtxBase::Nil))
                .then(|| GlobalBinding::Ty {
                    ctx: item.ctx.clone(),
                    layer: item.layer,
                    level: item.level.clone(),
                });
            let mut collector = GlobalPositionCollector::new();
            let mut ok = collector.collect_ty(scope, item.ty).is_ok()
                && collector.collect_tm(scope, item.body).is_ok();
            if ok && let Some(ctx_b) = ctx_binding.as_ref() {
                ok = collector.collect_binding(scope, ctx_b).is_ok();
            }
            let mut guard = self.deps.lock().unwrap();
            if ok {
                if let Some(deps) = guard.as_mut() {
                    deps.extend(collector.into_positions_below(self.psi_limit));
                }
            } else {
                *guard = None;
            }
        }
        self.inner.as_ref().is_some_and(|g| g.admits(psi, item))
    }

    fn accepted(
        &self,
        psi: &GlobalCtx,
        item: &gate::GateItem<'_>,
        unsealed: &[usize],
        glued: &[usize],
    ) {
        if let Some(g) = self.inner.as_ref() {
            g.accepted(psi, item, unsealed, glued);
        }
    }

    fn assumption(&self, psi: &GlobalCtx, name: &str, binding: &GlobalBinding) {
        if let Some(g) = self.inner.as_ref() {
            g.assumption(psi, name, binding);
        }
    }

    fn abandon(&self, psi: &GlobalCtx) {
        if let Some(g) = self.inner.as_ref() {
            g.abandon(psi);
        }
    }

    fn admits_replay(&self, key: &[u8; 32]) -> bool {
        self.inner.as_ref().is_some_and(|g| g.admits_replay(key))
    }

    fn replay_accepted(&self, key: &[u8; 32]) {
        if let Some(g) = self.inner.as_ref() {
            g.replay_accepted(key);
        }
    }

    fn admits_statement(&self, psi: &GlobalCtx, binding: &GlobalBinding) -> bool {
        self.inner.as_ref().is_some_and(|g| g.admits_statement(psi, binding))
    }

    fn statement_accepted(&self, psi: &GlobalCtx, binding: &GlobalBinding, unsealed: &[usize]) {
        if let Some(g) = self.inner.as_ref() {
            g.statement_accepted(psi, binding, unsealed);
        }
    }
}

/// Elaborate, kernel-check, and lint one deferred leaf theorem on a worker.
fn run_one_leaf_theorem(
    frozen_world: &Rc<CommittedWorld>,
    job: &DeferredLeafTheorem,
    item: &Item,
    lint_source: &lint::Source<'_>,
    cfg: &WorkerConfig,
    worker_gate: Option<Arc<dyn gate::KernelGate>>,
) -> LeafTheoremOutcome {
    let Item::Decl(decl) = item else {
        return LeafTheoremOutcome {
            status: LeafTheoremStatus::NeedsSerialFallback(None),
            omega_failure_reports: Vec::new(),
            name_lookups: None,
            thread_stats: None,
        };
    };

    let checked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let dep_gate = Arc::new(DepRecordingGate::new(worker_gate, job.abs as usize));
        let gate_handle: Arc<dyn gate::KernelGate> = Arc::clone(&dep_gate) as Arc<dyn gate::KernelGate>;
        let mut worker = build_worker_elaborator(frozen_world, job, cfg, Some(gate_handle));
        if cfg.record_name_lookups {
            names::record_name_lookups();
        }
        let stats_mark = cfg
            .collect_stats
            .then(|| stats::collect_worker_start(true));
        let item_scope = stats::scope(stats::ScopeKind::Item, &job.module, &job.name);
        let unsealing = heather_kernel::unseal::Recording::start();
        let gluing = heather_kernel::withheld::Recording::start();
        let res = {
            let _checked_item = crate::counterexample::CheckedItem::enter(decl);
            check_worker_leaf_decl(&mut worker, decl)
        };
        drop(item_scope);

        let hit_demand = worker
            .pass
            .demand
            .as_ref()
            .is_some_and(|d| d.has_pending() || (res.is_err() && d.has_pending_generators()));
        let has_pending_derived = !worker.pass.pending_derived.borrow().is_empty();
        let unsealed_body = unsealing.finish();
        let glued_body = gluing.finish();
        let omega_failure_reports =
            std::mem::take(&mut *worker.pass.omega_failure_reports.borrow_mut());

        let status = if hit_demand {
            LeafTheoremStatus::NeedsSerialFallback(None)
        } else {
            match res {
                Ok(pending) => {
                    let same_binding = pending.aux.is_empty()
                        && pending.sealed.is_none()
                        && pending.binding == job.expected_binding;
                    if !same_binding {
                        LeafTheoremStatus::NeedsSerialFallback(None)
                    } else {
                        stats::timed(stats::Timer::Lint, || {
                            NameLookup(&worker).run_source_lints(item, lint_source, 0)
                        });
                        let mut direct_dependencies = pending.direct_dependencies;
                        direct_dependencies.sort();
                        direct_dependencies.dedup();
                        let warnings = std::mem::take(&mut *worker.pass.warnings.borrow_mut());
                        let omega_reports =
                            std::mem::take(&mut *worker.pass.omega_reports.borrow_mut());
                        let info = worker
                            .policy
                            .info
                            .as_ref()
                            .map(|v| std::mem::take(&mut *v.borrow_mut()))
                            .unwrap_or_default();
                        let emission_findings = worker
                            .policy
                            .emission_findings
                            .as_ref()
                            .map(|v| std::mem::take(&mut *v.borrow_mut()))
                            .unwrap_or_default();
                        let mut unsealed = job.stmt_unsealed.clone();
                        unsealed.extend(unsealed_body);
                        unsealed.sort_unstable();
                        unsealed.dedup();
                        let mut glued = job.stmt_glued.clone();
                        glued.extend(glued_body);
                        glued.sort_unstable();
                        glued.dedup();
                        let import_usage =
                            std::mem::take(&mut *worker.pass.import_usage.borrow_mut());
                        let ok = LeafTheoremOk {
                            direct_dependencies,
                            warnings,
                            omega_reports,
                            info,
                            emission_findings,
                            unsealed,
                            glued,
                            import_usage,
                            proof_deps: dep_gate.take_deps(),
                        };
                        if has_pending_derived {
                            let pending_derived =
                                std::mem::take(&mut *worker.pass.pending_derived.borrow_mut());
                            LeafTheoremStatus::NeedsSerialFallback(Some(Box::new(
                                PendingDerivedReuse {
                                    ok,
                                    pending_derived,
                                },
                            )))
                        } else {
                            LeafTheoremStatus::Ok(ok)
                        }
                    }
                }
                Err(e) => {
                    // A structural self-call refusal on a recursive theorem
                    // triggers `elab_at_top_on_refusal` / `infer_measure` in
                    // serial elaboration; hand it back to the serial path.
                    let refused_self_call = matches!(
                        &e,
                        ElabError::Elab { msg, .. }
                            if msg.starts_with(&format!(
                                "recursive call to `{}`",
                                SelfRef::of_decl(decl).name
                            ))
                    );
                    if refused_self_call {
                        LeafTheoremStatus::NeedsSerialFallback(None)
                    } else {
                        LeafTheoremStatus::Failed(e)
                    }
                }
            }
        };

        let name_lookups = if cfg.record_name_lookups {
            names::take_name_lookups()
        } else {
            None
        };
        let thread_stats = stats_mark.map(stats::collect_worker_finish);
        LeafTheoremOutcome {
            status,
            omega_failure_reports,
            name_lookups,
            thread_stats,
        }
    }));

    match checked {
        Ok(outcome) => outcome,
        Err(_) => {
            if cfg.record_name_lookups {
                let _ = names::take_name_lookups();
            }
            LeafTheoremOutcome {
                status: LeafTheoremStatus::Panicked,
                omega_failure_reports: Vec::new(),
                name_lookups: None,
                thread_stats: None,
            }
        }
    }
}

/// Phase B: elaborate all queued leaf theorems concurrently across up to
/// `workers` threads (inline with zero thread spawns when `jobs.len() <= 1`
/// or `workers <= 1` or on WebAssembly), returning outcomes in strict
/// canonical order matching `jobs`.
pub(crate) fn run_leaf_theorems_parallel<'a>(
    frozen_world: &Rc<CommittedWorld>,
    jobs: &[DeferredLeafTheorem],
    items: &[&'a Item],
    lint_sources: &[&'a lint::Source<'a>],
    cfg: &WorkerConfig,
    workers: usize,
) -> Vec<LeafTheoremOutcome> {
    if jobs.is_empty() {
        return Vec::new();
    }
    let pool_size = if cfg!(target_family = "wasm") {
        1
    } else {
        workers.max(1).min(jobs.len())
    };
    if pool_size <= 1 {
        return jobs
            .iter()
            .enumerate()
            .map(|(i, job)| {
                let gate = cfg.gate.as_ref().and_then(|g| g.fork_for_worker());
                run_one_leaf_theorem(frozen_world, job, items[i], lint_sources[i], cfg, gate)
            })
            .collect();
    }

    // Longest-Processing-Time-First (LPT) work-stealing schedule: start heavy
    // end-of-file proofs first while shorter lemmas fill the tail across
    // sibling workers. Outcomes are still indexed by canonical job index `i`.
    let mut schedule: Vec<usize> = (0..jobs.len()).collect();
    schedule.sort_by(|&a, &b| {
        let len_a = match items[a] {
            Item::Decl(d) => d.body.span.end.saturating_sub(d.body.span.start),
            _ => 0,
        };
        let len_b = match items[b] {
            Item::Decl(d) => d.body.span.end.saturating_sub(d.body.span.start),
            _ => 0,
        };
        len_b.cmp(&len_a).then_with(|| a.cmp(&b))
    });
    let schedule_ref: &[usize] = &schedule;
    let next_idx = AtomicUsize::new(0);
    // Only genuine errors/panics trigger a full serial rollback in the caller;
    // `NeedsSerialFallback` is retried per theorem in Phase C while reusing
    // every sibling worker's verified parallel proof.
    let abort = AtomicBool::new(false);
    let mut all_chunks: Vec<Vec<(usize, LeafTheoremOutcome)>> = Vec::with_capacity(pool_size);

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(pool_size - 1);
        for tid in 1..pool_size {
            let next_ref = &next_idx;
            let abort_ref = &abort;
            let builder = std::thread::Builder::new()
                .name(format!("heather-thm-{tid}"))
                .stack_size(heather_kernel::reduce::NATIVE_STACK_BYTES);
            if let Ok(handle) = builder.spawn_scoped(scope, move || {
                let mut local = Vec::new();
                // Each worker forks its own gate view once and reuses it across
                // the theorems it claims, sharing the underlying verdict store.
                let worker_gate = cfg.gate.as_ref().and_then(|g| g.fork_for_worker());
                loop {
                    if abort_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    let k = next_ref.fetch_add(1, Ordering::Relaxed);
                    if k >= schedule_ref.len() {
                        break;
                    }
                    let i = schedule_ref[k];
                    let outcome = run_one_leaf_theorem(
                        frozen_world,
                        &jobs[i],
                        items[i],
                        lint_sources[i],
                        cfg,
                        worker_gate.clone(),
                    );
                    if matches!(
                        outcome.status,
                        LeafTheoremStatus::Failed(_) | LeafTheoremStatus::Panicked
                    ) {
                        abort_ref.store(true, Ordering::Relaxed);
                    }
                    local.push((i, outcome));
                }
                crate::clear_probe_caches();
                local
            }) {
                handles.push(handle);
            }
        }

        // Calling thread participates in the same work queue so a 4-worker pool
        // uses 3 spawned threads + the caller (and degrades gracefully if
        // spawning fails under tight OS thread limits).
        let mut main_local = Vec::new();
        let main_gate = cfg.gate.as_ref().and_then(|g| g.fork_for_worker());
        loop {
            if abort.load(Ordering::Relaxed) {
                break;
            }
            let k = next_idx.fetch_add(1, Ordering::Relaxed);
            if k >= schedule_ref.len() {
                break;
            }
            let i = schedule_ref[k];
            let outcome = run_one_leaf_theorem(
                frozen_world,
                &jobs[i],
                items[i],
                lint_sources[i],
                cfg,
                main_gate.clone(),
            );
            if matches!(
                outcome.status,
                LeafTheoremStatus::Failed(_) | LeafTheoremStatus::Panicked
            ) {
                abort.store(true, Ordering::Relaxed);
            }
            main_local.push((i, outcome));
        }
        all_chunks.push(main_local);

        for handle in handles {
            if let Ok(chunk) = handle.join() {
                all_chunks.push(chunk);
            }
        }
    });

    let aborted = abort.load(Ordering::Relaxed);
    let mut ordered: Vec<Option<LeafTheoremOutcome>> = (0..jobs.len()).map(|_| None).collect();
    for chunk in all_chunks {
        for (i, outcome) in chunk {
            ordered[i] = Some(outcome);
        }
    }
    ordered
        .into_iter()
        .map(|o| {
            o.unwrap_or_else(|| LeafTheoremOutcome {
                status: if aborted {
                    LeafTheoremStatus::NeedsSerialFallback(None)
                } else {
                    LeafTheoremStatus::Panicked
                },
                omega_failure_reports: Vec::new(),
                name_lookups: None,
                thread_stats: None,
            })
        })
        .collect()
}

/// Splice per-job items into `buf` at each job's canonical `slot` (ascending
/// `slot`s), returning for each job its final half-open range in `buf`.
fn splice_canonical<T>(buf: &mut Vec<T>, insertions: Vec<(usize, Vec<T>)>) -> Vec<std::ops::Range<usize>> {
    if insertions.iter().all(|(_, items)| items.is_empty()) {
        return insertions
            .into_iter()
            .map(|(slot, _)| slot..slot)
            .collect();
    }
    let old = std::mem::take(buf);
    let extra: usize = insertions.iter().map(|(_, items)| items.len()).sum();
    buf.reserve(old.len() + extra);
    let mut ranges = Vec::with_capacity(insertions.len());
    let mut old_iter = old.into_iter();
    let mut cursor = 0usize;
    for (slot, items) in insertions {
        while cursor < slot {
            if let Some(x) = old_iter.next() {
                buf.push(x);
            }
            cursor += 1;
        }
        let start = buf.len();
        buf.extend(items);
        let end = buf.len();
        ranges.push(start..end);
    }
    buf.extend(old_iter);
    ranges
}

/// Phase C: re-propagate transitive axiom provenance in canonical Ψ order
/// starting from the earliest deferred theorem's Ψ index.
pub(crate) fn commit_provenance_updates(
    elab: &mut Elaborator,
    first_abs: usize,
    mut updates: BTreeMap<u32, Vec<String>>,
) {
    let psi_len = elab.psi.bindings.len();
    for p in first_abs..psi_len {
        let Some(key) = elab.names.global_name_at(p as u32).map(str::to_string) else {
            continue;
        };
        if let Some((is_axiom, old_direct)) = elab.provenance.entry_raw(&key) {
            let direct = updates.remove(&(p as u32)).unwrap_or(old_direct);
            elab.provenance.commit(key, is_axiom, direct);
        }
    }
}

/// Phase C canonical commit for single-file passes (`elab_module_pass` /
/// `check_module_pass`) when all `jobs[..count]` succeeded.
pub(crate) fn commit_single_file_outcomes(
    elab: &mut Elaborator,
    jobs: &[DeferredLeafTheorem],
    outcomes: Vec<LeafTheoremOutcome>,
) {
    if jobs.is_empty() {
        return;
    }
    let mut prov_updates: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    let mut warn_ins: Vec<(usize, Vec<Warning>)> = Vec::with_capacity(jobs.len());
    let mut omega_ins: Vec<(usize, Vec<OmegaReport>)> = Vec::with_capacity(jobs.len());
    let mut omega_fail_ins: Vec<(usize, Vec<OmegaReport>)> = Vec::with_capacity(jobs.len());
    let mut info_ins: Vec<(usize, Vec<InfoItem>)> = Vec::with_capacity(jobs.len());
    let mut emission_ins: Vec<(usize, Vec<EmissionFinding>)> = Vec::with_capacity(jobs.len());
    let mut unsealed_by_slice: Vec<(usize, Vec<usize>)> = Vec::new();
    let mut glued_by_slice: Vec<(usize, Vec<usize>)> = Vec::new();
    let mut direct_by_event: Vec<(usize, Vec<String>)> = Vec::new();

    for (job, outcome) in jobs.iter().zip(outcomes) {
        if let Some(lookups) = outcome.name_lookups.as_ref() {
            names::merge_name_lookups(lookups);
        }
        if let Some(ts) = outcome.thread_stats {
            stats::merge_worker(ts);
        }
        omega_fail_ins.push((job.omega_failure_slot, outcome.omega_failure_reports));
        if let LeafTheoremStatus::Ok(LeafTheoremOk {
            direct_dependencies,
            warnings,
            omega_reports,
            info,
            emission_findings,
            unsealed,
            glued,
            import_usage,
            proof_deps: _,
        }) = outcome.status
        {
            elab.pass.import_usage.borrow_mut().merge(&import_usage);
            prov_updates.insert(job.abs, direct_dependencies.clone());
            if let Some(ev_idx) = job.event_idx {
                direct_by_event.push((ev_idx, direct_dependencies));
            }
            if let Some(slice_idx) = job.slice_idx {
                if !unsealed.is_empty() {
                    unsealed_by_slice.push((slice_idx, unsealed));
                }
                if !glued.is_empty() {
                    glued_by_slice.push((slice_idx, glued));
                }
            }
            warn_ins.push((job.warn_slot, warnings));
            omega_ins.push((job.omega_slot, omega_reports));
            info_ins.push((job.info_slot, info));
            emission_ins.push((job.emission_slot, emission_findings));
        }
    }

    let first_abs = jobs.iter().map(|j| j.abs as usize).min().unwrap_or(0);
    commit_provenance_updates(elab, first_abs, prov_updates);

    let warn_counts: Vec<(Option<usize>, usize)> = jobs
        .iter()
        .zip(&warn_ins)
        .map(|(j, (_, ws))| (j.slice_idx, ws.len()))
        .collect();
    let warn_ranges = splice_canonical(&mut elab.pass.warnings.borrow_mut(), warn_ins);
    let _ = splice_canonical(&mut elab.pass.omega_reports.borrow_mut(), omega_ins);
    let _ = splice_canonical(
        &mut elab.pass.omega_failure_reports.borrow_mut(),
        omega_fail_ins,
    );
    if let Some(info_sink) = elab.policy.info.as_ref() {
        let _ = splice_canonical(&mut info_sink.borrow_mut(), info_ins);
    }
    if let Some(em_sink) = elab.policy.emission_findings.as_ref() {
        let _ = splice_canonical(&mut em_sink.borrow_mut(), emission_ins);
    }

    if let Some(journal) = elab.pass.module_journal.borrow_mut().as_mut() {
        for (ev_idx, direct) in direct_by_event {
            if let Some(DeltaEvent::Global {
                direct_dependencies,
                ..
            }) = journal.events.get_mut(ev_idx)
            {
                *direct_dependencies = direct;
            }
        }
        for (slice_idx, unsealed) in unsealed_by_slice {
            if let Some(slice) = journal.items.get_mut(slice_idx) {
                slice.unsealed.extend(unsealed);
                slice.unsealed.sort_unstable();
                slice.unsealed.dedup();
            }
        }
        for (slice_idx, glued) in glued_by_slice {
            if let Some(slice) = journal.items.get_mut(slice_idx) {
                slice.glued.extend(glued);
                slice.glued.sort_unstable();
                slice.glued.dedup();
            }
        }
        // Shift `ItemSlice.warnings` ranges cleanly when any deferred theorem
        // emitted warnings.
        let any_warns = warn_counts.iter().any(|&(_, n)| n > 0);
        if any_warns {
            let base_w = journal.base_warnings;
            let mut deferred_by_slice: BTreeMap<usize, std::ops::Range<usize>> = BTreeMap::new();
            for ((slice_idx, _), range) in warn_counts.iter().zip(&warn_ranges) {
                if let Some(si) = *slice_idx {
                    deferred_by_slice.insert(si, range.clone());
                }
            }
            let mut shift = 0usize;
            for (si, slice) in journal.items.iter_mut().enumerate() {
                if let Some(range) = deferred_by_slice.get(&si) {
                    slice.warnings = (range.start - base_w)..(range.end - base_w);
                    shift += range.end - range.start;
                } else if shift > 0 {
                    slice.warnings = (slice.warnings.start + shift)..(slice.warnings.end + shift);
                }
            }
        }
    }
}

/// Phase C canonical commit for multi-file cyclic SCC passes
/// (`elab_cyclic_modules_pass`) when all deferred leaf theorems succeeded.
pub(crate) fn commit_cyclic_outcomes(
    elab: &mut Elaborator,
    jobs: &[DeferredLeafTheorem],
    outcomes: Vec<LeafTheoremOutcome>,
    per_mod_warnings: &mut [Vec<Warning>],
    per_mod_import_usage: &mut [crate::import_usage::ImportUsage],
    recorded_decls: &mut [DeclRecord],
) {
    if jobs.is_empty() {
        return;
    }
    let mut prov_updates: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    let mut warn_ins_per_mod: Vec<Vec<(usize, Vec<Warning>)>> =
        vec![Vec::new(); per_mod_warnings.len()];
    let mut omega_ins: Vec<(usize, Vec<OmegaReport>)> = Vec::with_capacity(jobs.len());
    let mut omega_fail_ins: Vec<(usize, Vec<OmegaReport>)> = Vec::with_capacity(jobs.len());
    let mut info_ins: Vec<(usize, Vec<InfoItem>)> = Vec::with_capacity(jobs.len());
    let mut emission_ins: Vec<(usize, Vec<EmissionFinding>)> = Vec::with_capacity(jobs.len());
    let mut direct_by_event: Vec<(usize, Vec<String>)> = Vec::new();
    let mut record_patches: Vec<(usize, Vec<String>, Vec<Warning>, Vec<usize>, Vec<usize>)> =
        Vec::new();

    for (job, outcome) in jobs.iter().zip(outcomes) {
        if let Some(lookups) = outcome.name_lookups.as_ref() {
            names::merge_name_lookups(lookups);
        }
        if let Some(ts) = outcome.thread_stats {
            stats::merge_worker(ts);
        }
        omega_fail_ins.push((job.omega_failure_slot, outcome.omega_failure_reports));
        if let LeafTheoremStatus::Ok(LeafTheoremOk {
            direct_dependencies,
            warnings,
            omega_reports,
            info,
            emission_findings,
            unsealed,
            glued,
            import_usage,
            proof_deps: _,
        }) = outcome.status
        {
            if let Some(slot) = per_mod_import_usage.get_mut(job.mod_idx) {
                slot.merge(&import_usage);
            }
            prov_updates.insert(job.abs, direct_dependencies.clone());
            if let Some(ev_idx) = job.event_idx {
                direct_by_event.push((ev_idx, direct_dependencies.clone()));
            }
            if let Some(rec_idx) = job.record_idx {
                // The worker checks the statement again alongside the proof.
                // Include proof-only uses without duplicating the statement.
                if import_usage.len() != 0 {
                    let mut combined = import_usage;
                    let rec = &mut recorded_decls[rec_idx];
                    combined.replay(&rec.imports);
                    rec.imports = combined.drain().collect();
                }
                record_patches.push((rec_idx, direct_dependencies, warnings.clone(), unsealed, glued));
            }
            warn_ins_per_mod[job.mod_idx].push((job.warn_slot, warnings));
            omega_ins.push((job.omega_slot, omega_reports));
            info_ins.push((job.info_slot, info));
            emission_ins.push((job.emission_slot, emission_findings));
        }
    }

    let first_abs = jobs.iter().map(|j| j.abs as usize).min().unwrap_or(0);
    commit_provenance_updates(elab, first_abs, prov_updates);

    for (mod_idx, ins) in warn_ins_per_mod.into_iter().enumerate() {
        if !ins.is_empty() {
            let _ = splice_canonical(&mut per_mod_warnings[mod_idx], ins);
        }
    }
    let _ = splice_canonical(&mut elab.pass.omega_reports.borrow_mut(), omega_ins);
    let _ = splice_canonical(
        &mut elab.pass.omega_failure_reports.borrow_mut(),
        omega_fail_ins,
    );
    if let Some(info_sink) = elab.policy.info.as_ref() {
        let _ = splice_canonical(&mut info_sink.borrow_mut(), info_ins);
    }
    if let Some(em_sink) = elab.policy.emission_findings.as_ref() {
        let _ = splice_canonical(&mut em_sink.borrow_mut(), emission_ins);
    }
    if let Some(journal) = elab.pass.module_journal.borrow_mut().as_mut() {
        for (ev_idx, direct) in direct_by_event {
            if let Some(DeltaEvent::Global {
                direct_dependencies,
                ..
            }) = journal.events.get_mut(ev_idx)
            {
                *direct_dependencies = direct;
            }
        }
    }

    for (rec_idx, direct, warnings, unsealed, glued) in record_patches {
        if let Some(rec) = recorded_decls.get_mut(rec_idx) {
            for ev in &mut rec.events {
                if let DeltaEvent::Global {
                    direct_dependencies,
                    ..
                } = ev
                {
                    *direct_dependencies = direct.clone();
                }
            }
            rec.warnings = warnings;
            let mut changed = false;
            for pos in unsealed {
                if pos < rec.base_psi_len
                    && let Some(proof) = elab.psi.sealed_kept(pos)
                    && !rec.opened_deps.iter().any(|(p, _)| *p == pos)
                {
                    rec.opened_deps.push((pos, Rc::clone(proof)));
                    changed = true;
                }
            }
            for pos in glued {
                if pos < rec.base_psi_len && !rec.glued_deps.contains(&pos) {
                    rec.glued_deps.push(pos);
                    changed = true;
                }
            }
            if changed {
                rec.opened_deps.sort_by_key(|(p, _)| *p);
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

/// One Phase B leaf theorem result that may be reused during a per-theorem
/// serial retry pass without re-elaborating or re-checking its proof body.
pub(crate) struct PreprovedLeaf {
    pub(crate) job: DeferredLeafTheorem,
    pub(crate) ok: LeafTheoremOk,
    /// Non-empty only when the worker returned `NeedsSerialFallback(Some(_))`
    /// (proof succeeded with identical binding, only queued `pending_derived`).
    /// Reuse is permitted iff every entry here is already present in
    /// `elab.traits.derived()` after reindexing through `old_to_new`.
    pub(crate) pending_derived: Vec<crate::lifetimes::PendingDerived>,
    pub(crate) omega_failure_reports: Vec<OmegaReport>,
    pub(crate) name_lookups: Option<BTreeSet<String>>,
    pub(crate) thread_stats: Option<stats::ThreadStats>,
}

/// Per-theorem serial retry coordinator used when one or more Phase B leaf
/// theorems returned `NeedsSerialFallback` (and none failed/panicked).
///
/// Tracks a binding- and sealed-proof-preserving injection `old_to_new` from
/// Phase A's `old_world.psi` into the retry pass's `self.psi`. Whenever a
/// pre-proved Phase B leaf theorem is reached and all of its dependencies,
/// scope/demand status, and elaborated statement match through `old_to_new`,
/// its already-verified parallel proof is committed in O(1) without re-running
/// the proof body. Any leaf whose dependencies or statement changed (or that
/// actually needed serial fallback) falls through seamlessly to serial
/// elaboration.
pub(crate) struct RetryPlan {
    old_world: Rc<CommittedWorld>,
    old_item_psi: HashMap<(usize, usize), (usize, usize)>,
    old_to_new: Vec<Option<usize>>,
    preproved: HashMap<(usize, usize), PreprovedLeaf>,
}

impl RetryPlan {
    pub(crate) fn new(
        old_world: Rc<CommittedWorld>,
        old_item_psi: HashMap<(usize, usize), (usize, usize)>,
        base_psi_len: usize,
        jobs: Vec<DeferredLeafTheorem>,
        outcomes: Vec<LeafTheoremOutcome>,
    ) -> Self {
        let old_psi_len = old_world.psi.bindings.len();
        let old_to_new: Vec<Option<usize>> = (0..old_psi_len)
            .map(|p| (p < base_psi_len).then_some(p))
            .collect();
        let mut preproved = HashMap::new();
        for (job, outcome) in jobs.into_iter().zip(outcomes) {
            let key = (job.mod_idx, job.item_idx);
            match outcome.status {
                LeafTheoremStatus::Ok(ok) => {
                    preproved.insert(
                        key,
                        PreprovedLeaf {
                            job,
                            ok,
                            pending_derived: Vec::new(),
                            omega_failure_reports: outcome.omega_failure_reports,
                            name_lookups: outcome.name_lookups,
                            thread_stats: outcome.thread_stats,
                        },
                    );
                }
                LeafTheoremStatus::NeedsSerialFallback(Some(reuse)) => {
                    preproved.insert(
                        key,
                        PreprovedLeaf {
                            job,
                            ok: reuse.ok,
                            pending_derived: reuse.pending_derived,
                            omega_failure_reports: outcome.omega_failure_reports,
                            name_lookups: outcome.name_lookups,
                            thread_stats: outcome.thread_stats,
                        },
                    );
                }
                LeafTheoremStatus::NeedsSerialFallback(None)
                | LeafTheoremStatus::Failed(_)
                | LeafTheoremStatus::Panicked => {}
            }
        }
        Self {
            old_world,
            old_item_psi,
            old_to_new,
            preproved,
        }
    }

    pub(crate) fn has_preproved(&self, mod_idx: usize, rep: usize) -> bool {
        self.preproved.contains_key(&(mod_idx, rep))
    }

    fn reindex_binding(
        &self,
        old_scope: usize,
        new_scope: usize,
        b: &GlobalBinding,
    ) -> Option<GlobalBinding> {
        let mut reindexer = GlobalReindexer::new();
        let old_to_new = &self.old_to_new;
        let map_const = |a: u32| -> Option<u32> {
            let new_p = (*old_to_new.get(a as usize)?)?;
            u32::try_from(new_p).ok()
        };
        match reindexer.try_reindex_binding(b, &mut |a| map_const(a)) {
            Ok(out) => Some(out),
            Err(ReindexConstMiss::NoCounterpart) => None,
            Err(ReindexConstMiss::FreeVar) => b.reindex_global(&mut |r| match r {
                GlobalRef::Var(i) => {
                    let old_a = old_scope.checked_sub(1)?.checked_sub(i as usize)?;
                    let new_a = (*old_to_new.get(old_a)?)?;
                    u32::try_from(new_scope.checked_sub(1)?.checked_sub(new_a)?)
                        .ok()
                        .map(GlobalRef::Var)
                }
                GlobalRef::Const(a) => map_const(a).map(GlobalRef::Const),
            }),
        }
    }

    fn reindex_ty(&self, old_scope: usize, new_scope: usize, t: &Type) -> Option<Type> {
        let mut reindexer = GlobalReindexer::new();
        let old_to_new = &self.old_to_new;
        let map_const = |a: u32| -> Option<u32> {
            let new_p = (*old_to_new.get(a as usize)?)?;
            u32::try_from(new_p).ok()
        };
        match reindexer.try_reindex_ty(t, &mut |a| map_const(a)) {
            Ok(out) => Some(out),
            Err(ReindexConstMiss::NoCounterpart) => None,
            Err(ReindexConstMiss::FreeVar) => t.reindex_global(&mut |r| match r {
                GlobalRef::Var(i) => {
                    let old_a = old_scope.checked_sub(1)?.checked_sub(i as usize)?;
                    let new_a = (*old_to_new.get(old_a)?)?;
                    u32::try_from(new_scope.checked_sub(1)?.checked_sub(new_a)?)
                        .ok()
                        .map(GlobalRef::Var)
                }
                GlobalRef::Const(a) => map_const(a).map(GlobalRef::Const),
            }),
        }
    }

    fn reindex_tm_rc(
        &self,
        old_scope: usize,
        new_scope: usize,
        t: &Rc<Term>,
    ) -> Option<Rc<Term>> {
        let mut reindexer = GlobalReindexer::new();
        let old_to_new = &self.old_to_new;
        let map_const = |a: u32| -> Option<u32> {
            let new_p = (*old_to_new.get(a as usize)?)?;
            u32::try_from(new_p).ok()
        };
        match reindexer.try_reindex_tm_rc(t, &mut |a| map_const(a)) {
            Ok(out) => Some(out),
            Err(ReindexConstMiss::NoCounterpart) => None,
            Err(ReindexConstMiss::FreeVar) => t
                .reindex_global(&mut |r| match r {
                    GlobalRef::Var(i) => {
                        let old_a = old_scope.checked_sub(1)?.checked_sub(i as usize)?;
                        let new_a = (*old_to_new.get(old_a)?)?;
                        u32::try_from(new_scope.checked_sub(1)?.checked_sub(new_a)?)
                            .ok()
                            .map(GlobalRef::Var)
                    }
                    GlobalRef::Const(a) => map_const(a).map(GlobalRef::Const),
                })
                .map(Rc::new),
        }
    }

    fn bindings_match(&self, elab: &Elaborator, old_p: usize, new_p: usize) -> bool {
        let Some(old_b) = self.old_world.psi.bindings.get(old_p) else {
            return false;
        };
        let Some(new_b) = elab.psi.bindings.get(new_p) else {
            return false;
        };
        let Some(moved_b) = self.reindex_binding(old_p, new_p, old_b) else {
            return false;
        };
        if moved_b != *new_b {
            return false;
        }
        match (
            self.old_world.psi.sealed_kept(old_p),
            elab.psi.sealed_kept(new_p),
        ) {
            (None, None) => true,
            (Some(old_s), Some(new_s)) => self
                .reindex_tm_rc(old_p, new_p, old_s.term())
                .is_some_and(|moved| moved == *new_s.term()),
            _ => false,
        }
    }

    fn record_range_match(
        &mut self,
        elab: &Elaborator,
        old_start: usize,
        old_end: usize,
        new_start: usize,
        new_end: usize,
    ) {
        let old_len = old_end.saturating_sub(old_start);
        let new_len = new_end.saturating_sub(new_start);
        if old_len == 0 {
            return;
        }
        if new_len < old_len {
            // An interleaved item may emit fewer bindings in the retry pass
            // when a `#derived` instance it minted in Phase A was already
            // minted earlier by a retried fallback theorem. Match any leading
            // bindings in place and redirect trailing anonymous `#derived`
            // bindings to their already-minted counterpart in `elab.traits`.
            for k in 0..new_len {
                let old_p = old_start + k;
                let new_p = new_start + k;
                if self.bindings_match(elab, old_p, new_p) {
                    self.old_to_new[old_p] = Some(new_p);
                }
            }
            for old_p in (old_start + new_len)..old_end {
                if self.old_world.names.global_name_at(old_p as u32).is_none() {
                    if let Some(d) = elab
                        .traits
                        .derived()
                        .iter()
                        .find(|d| self.bindings_match(elab, old_p, d.abs as usize))
                    {
                        self.old_to_new[old_p] = Some(d.abs as usize);
                    }
                }
            }
            return;
        }
        if old_len == 1 && new_len > 1 {
            // Common fallback case: a leaf theorem committed its exact binding
            // at `new_start` followed by `#derived` bindings, OR committed aux
            // helpers before itself. Match by binding identity (and name when
            // scanning past `new_start`).
            if self.bindings_match(elab, old_start, new_start) {
                self.old_to_new[old_start] = Some(new_start);
                return;
            }
            let old_name = self.old_world.names.global_name_at(old_start as u32);
            if let Some(old_name) = old_name {
                for new_p in (new_start + 1)..new_end {
                    if elab.names.global_name_at(new_p as u32) == Some(old_name)
                        && self.bindings_match(elab, old_start, new_p)
                    {
                        self.old_to_new[old_start] = Some(new_p);
                        return;
                    }
                }
            }
            return;
        }
        for k in 0..old_len {
            let old_p = old_start + k;
            let new_p = new_start + k;
            if self.bindings_match(elab, old_p, new_p) {
                self.old_to_new[old_p] = Some(new_p);
            } else {
                break;
            }
        }
    }

    /// Record the Ψ range `[new_start, new_end)` just committed by item
    /// `(mod_idx, rep)` during the retry pass, updating `old_to_new` for every
    /// binding whose reindexed Phase A counterpart matches identically.
    pub(crate) fn record_item_committed(
        &mut self,
        elab: &Elaborator,
        mod_idx: usize,
        rep: usize,
        new_start: usize,
        new_end: usize,
    ) {
        let Some(&(old_start, old_end)) = self.old_item_psi.get(&(mod_idx, rep)) else {
            return;
        };
        self.record_range_match(elab, old_start, old_end, new_start, new_end);
    }

    /// Attempt to commit a pre-proved Phase B leaf theorem at `(mod_idx, rep)`
    /// in O(1) without re-elaborating or re-checking its proof body.
    ///
    /// Returns `Some((warnings, mapped_unsealed, mapped_glued))` on reuse, or
    /// `None` if any precondition fails (caller falls through to serial
    /// elaboration for exact parity).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_commit_preproved_leaf(
        &mut self,
        elab: &mut Elaborator,
        mod_idx: usize,
        rep: usize,
        item: &Item,
        decl: &Decl,
        demand_ctx: &DemandContext,
    ) -> Option<(Vec<Warning>, Vec<usize>, Vec<usize>)> {
        // Keep the entry in `self.preproved` if `scope` or `demand_statuses` do
        // not match yet: an item whose statement triggers a forward demand will
        // suspend, elaborate its dependencies, and retry this loop with the
        // exact matching `demand_statuses`!
        let job_abs = {
            let preproved = self.preproved.get(&(mod_idx, rep))?;
            if elab.names.scope() != &preproved.job.scope {
                return None;
            }
            if demand_ctx.statuses_snapshot() != preproved.job.demand_statuses {
                return None;
            }
            if preproved.ok.proof_deps.is_none() {
                return None;
            }
            if !preproved.pending_derived.is_empty()
                && (!preproved.ok.unsealed.is_empty() || !preproved.ok.glued.is_empty())
            {
                return None;
            }
            preproved.job.abs as usize
        };

        // Materialize any on-demand induction principles (`f::induct`) that
        // landed before `job.abs` in Phase A, and map them into `old_to_new`.
        let psi_before_principles = elab.psi.bindings.len();
        DeclarationsMut(elab).demand_principles(decl).ok()?;
        let psi_after_principles = elab.psi.bindings.len();
        if psi_after_principles > psi_before_principles
            && let Some(&(old_start, _)) = self.old_item_psi.get(&(mod_idx, rep))
        {
            self.record_range_match(
                elab,
                old_start,
                job_abs,
                psi_before_principles,
                psi_after_principles,
            );
        }

        let preproved = self.preproved.remove(&(mod_idx, rep))?;
        let proof_deps = preproved.ok.proof_deps.as_ref()?;

        // Soundness check: every Ψ position referenced by the verified proof
        // (and every opened/glued dependency) must have an identical reindexed
        // counterpart in `elab.psi` with the same withheld interface arity.
        let check_pos = |p: usize| -> Option<usize> {
            let new_p = (*self.old_to_new.get(p)?)?;
            let old_arity = preproved.job.withheld.as_ref().and_then(|w| w.arity(p));
            let new_arity = elab.delta_psi.withheld.as_ref().and_then(|w| w.arity(new_p));
            if old_arity != new_arity {
                return None;
            }
            Some(new_p)
        };
        for &p in proof_deps {
            check_pos(p)?;
        }
        let mut mapped_unsealed = Vec::with_capacity(preproved.ok.unsealed.len());
        for &p in &preproved.ok.unsealed {
            mapped_unsealed.push(check_pos(p)?);
        }
        let mut mapped_glued = Vec::with_capacity(preproved.ok.glued.len());
        for &p in &preproved.ok.glued {
            mapped_glued.push(check_pos(p)?);
        }

        let cur_abs = elab.psi.bindings.len();
        if !preproved.pending_derived.is_empty() {
            for (goal, _lvl, prefer, _open) in &preproved.pending_derived {
                let moved_goal = self.reindex_ty(preproved.job.abs as usize, cur_abs, goal)?;
                let already_minted = elab
                    .traits
                    .derived()
                    .iter()
                    .any(|d| d.head.as_deref() == prefer.as_deref() && d.ty == moved_goal);
                if !already_minted {
                    return None;
                }
            }
        }

        // Re-check only the cheap statement in the current world to confirm
        // that `pending.binding` equals the reindexed Phase A statement
        // identically (catching any case where a newly minted `#derived` would
        // change the statement's syntactic spelling).
        let prev_vis = elab.pass.decl_visibility.replace(item.visibility());
        let owner = decl.name.rsplit_once("::").map(|(o, _)| o.to_string());
        let stmt_warn_mark = elab.pass.warnings.borrow().len();
        let stmt_j_mark = elab.pass.j_rewrite_plans.borrow().len();
        let stmt_omega_mark = elab.pass.omega_reports.borrow().len();
        let stmt_omega_fail_mark = elab.pass.omega_failure_reports.borrow().len();
        let stmt_import_mark = elab.pass.import_usage.borrow().len();

        let stmt_res = elab.scoped(
            |s| &mut s.member_owner,
            owner,
            |me| ParallelTheoremsMut(me).check_leaf_theorem_stmt(decl),
        );

        elab.pass.warnings.borrow_mut().truncate(stmt_warn_mark);
        elab.pass.j_rewrite_plans.borrow_mut().truncate(stmt_j_mark);
        elab.pass.omega_reports.borrow_mut().truncate(stmt_omega_mark);
        elab.pass
            .omega_failure_reports
            .borrow_mut()
            .truncate(stmt_omega_fail_mark);
        elab.pass.pending_derived.borrow_mut().clear();
        elab.pass.import_usage.borrow_mut().truncate(stmt_import_mark);
        elab.pass.decl_visibility.set(prev_vis);

        let (mut pending, stmt_unsealed, stmt_glued) = match stmt_res {
            Ok(Some(triple)) => triple,
            Ok(None) => return None,
            Err(_) => {
                let _ = demand_ctx.take_pending();
                return None;
            }
        };

        let new_abs = elab.psi.bindings.len();
        let expected_moved = self.reindex_binding(
            preproved.job.abs as usize,
            new_abs,
            &preproved.job.expected_binding,
        )?;
        if pending.binding != expected_moved {
            return None;
        }

        // Commit the reused leaf theorem at its canonical Ψ position and merge
        // all side-channel outputs in exact canonical order.
        let LeafTheoremOk {
            direct_dependencies,
            warnings,
            omega_reports,
            info,
            emission_findings,
            unsealed: _,
            glued: _,
            import_usage,
            proof_deps: _,
        } = preproved.ok;
        pending.direct_dependencies = direct_dependencies;
        DeclarationsMut(elab).commit_decl(pending);
        if let Some(slot) = self.old_to_new.get_mut(preproved.job.abs as usize) {
            *slot = Some(new_abs);
        }

        if let Some(lookups) = preproved.name_lookups.as_ref() {
            names::merge_name_lookups(lookups);
        }
        if let Some(ts) = preproved.thread_stats {
            stats::merge_worker(ts);
        }
        elab.pass.import_usage.borrow_mut().merge(&import_usage);
        elab.pass.omega_reports.borrow_mut().extend(omega_reports);
        elab.pass
            .omega_failure_reports
            .borrow_mut()
            .extend(preproved.omega_failure_reports);
        if let Some(info_sink) = elab.policy.info.as_ref() {
            info_sink.borrow_mut().extend(info);
        }
        if let Some(em_sink) = elab.policy.emission_findings.as_ref() {
            em_sink.borrow_mut().extend(emission_findings);
        }

        mapped_unsealed.extend(stmt_unsealed);
        mapped_unsealed.sort_unstable();
        mapped_unsealed.dedup();
        mapped_glued.extend(stmt_glued);
        mapped_glued.sort_unstable();
        mapped_glued.dedup();

        Some((warnings, mapped_unsealed, mapped_glued))
    }
}
