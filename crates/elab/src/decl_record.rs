//! Relocatable per-declaration / mutual-group cache records
//! (`docs/language/package-order-independence-design.md` §8, Stage 2).
//!
//! A [`DeclRecord`] captures the exact Ψ suffix, sealed proofs, opened
//! dependency proofs, logical `DeltaEvent`s, and warnings produced by one
//! top-level AST item (or mutual group) together with the sorted list of
//! upstream Ψ positions it references (`dep_positions`).
//!
//! Because every Ψ reference is checked through [`crate::module_relocate`]
//! and every kernel binding is rechecked or vouched through the installed
//! [`crate::gate::KernelGate`] (verdict store) on replay, a `DeclRecord` can
//! be replayed at any Ψ position in any cyclic or acyclic closure without
//! trusting disk bytes.

use std::collections::BTreeMap;
use std::sync::Arc;

use heather_kernel::rc::Rc;
use heather_kernel::term::{GlobalBinding, SealedProof};

use crate::diagnostics::Warning;
use crate::import_usage::UsageEvent;
use crate::module_delta::{DeltaEvent, Deltas, DeltasMut, ModuleReplayError};
use crate::module_image::same_proof;
use crate::module_relocate;
use crate::names::Scope;
use crate::Elaborator;

/// One self-contained, relocatable elaborated item (or mutual group).
#[derive(Clone)]
pub struct DeclRecord {
    /// In-memory provenance only. A lookup alone does not imply successful replay.
    pub(crate) replayed: bool,
    /// None on legacy records or when some generator read could not be tracked.
    pub(crate) generator_reads: Option<Arc<crate::generator_reads::Reads>>,
    /// Ordinal in a verified proof-edit base. Never persisted.
    pub(crate) replay_ordinal: Option<usize>,
    /// Canonical module name where this item lives.
    pub module: String,
    /// Primary item name (for diagnostics/observability).
    pub item_name: String,
    /// Canonical source slice key (names, text and optional dispatch tag).
    pub source: String,
    /// Starting byte offset of the item in its source file (for shifting
    /// warning and event spans on replay).
    pub span_start: usize,
    /// Ψ length immediately before this item was elaborated (`old_base`).
    pub base_psi_len: usize,
    /// Sorted unique Ψ positions `< base_psi_len` referenced by `extension`,
    /// proofs, `glued_deps` (including generator reads), or `events`.
    pub dep_positions: Vec<usize>,
    /// Kernel bindings appended by this item (in order).
    pub extension: Vec<GlobalBinding>,
    /// Sealed proofs of `extension` (by relative index into `extension`, ascending).
    pub sealed: Vec<(usize, Rc<SealedProof>)>,
    /// Proposition-only theorem proofs retained when `keep_proofs_for_export`
    /// was enabled during elaboration, indexed by relative index into `extension`.
    /// Empty for normal `heather check` runs (zero overhead).
    pub export_proofs: Vec<(usize, Rc<SealedProof>)>,
    /// Whether `keep_proofs_for_export` was enabled when this record was captured.
    /// Prevents a check-mode record from being replayed into an export-mode session.
    pub export_proofs_captured: bool,
    /// Dependency sealed proofs opened during this item's elaboration (by
    /// absolute Ψ position `< base_psi_len`, ascending).
    pub opened_deps: Vec<(usize, Rc<SealedProof>)>,
    /// Full-body dependencies, including generator reads and
    /// upstream withheld `interface fn` Ψ positions (`< base_psi_len`,
    /// ascending) whose bodies were observed by this item — either via closed
    /// gluing (`heather_kernel::withheld`) or an explicit `unfolding` clause.
    /// Any other-module `interface fn` not in this set was observed by its
    /// type alone (`issues/interface-body-early-cutoff.md`).
    pub glued_deps: Vec<usize>,
    /// Logical `DeltaEvent`s emitted by this item.
    pub(crate) events: Vec<DeltaEvent>,
    /// Deterministic fingerprint of the item's entry `Scope`, static symbol
    /// resolutions for identifiers in `source`, and visible ambient registry
    /// heads at elaboration time (for sound incremental replay across edits).
    pub static_fingerprint: Vec<u8>,
    /// Semantic import contributions, independent of source offsets. Shared
    /// by provider lookups and recapture after successful replay.
    pub(crate) imports: Arc<[UsageEvent]>,
    /// Warnings raised by this item (with spans in its original source file).
    pub warnings: Vec<Warning>,
}

/// Outcome of elaborating a cyclic SCC with optional `DeclRecord` replay and
/// capture (`Elaborator::elab_cyclic_modules_cached`).
pub struct CyclicElabOutcome {
    /// Per-module warnings (each span indexes into that module's `src`).
    pub warnings: Vec<Vec<Warning>>,
    /// Constructed `Scope` for each SCC module, in input order.
    pub scopes: Vec<Scope>,
    /// Cross-module re-export aliases `(facade_mod, origin_mod, name)` published
    /// across the SCC (needed when replaying the SCC from cached records).
    pub reexport_aliases: Vec<(String, String, String)>,
    /// Captured `DeclRecord`s in exact elaboration order (empty unless
    /// `capture_records` was `true`).
    pub records: Vec<DeclRecord>,
    /// Number of items replayed from `DeclReplayProvider`.
    pub replayed_items: usize,
    /// Number of items elaborated from source.
    pub elaborated_items: usize,
    /// A whole-group replay across a changed import must leave dynamic
    /// lookup and local instance directives to the demand driver.
    pub has_dynamic_items: bool,
}

pub use crate::module_pass::ProofPrefix;

/// Lookup hook supplying cached [`DeclRecord`]s during demand-driven
/// elaboration (`docs/language/package-order-independence-design.md` §8).
///
/// The elaborator itself performs no hashing or filesystem I/O: the caller
/// (e.g. `heather-cache` / `heather-cli`) validates content hashes and builds
/// the position map `old_abs -> new_abs` for every slot in
/// `record.dep_positions`.
pub trait DeclReplayProvider {
    /// Ordinary incremental SCC replay validates every full dependency
    /// slot. Partial and ordered proof schedules keep their own policy.
    fn tracks_generators(&self) -> bool { false }

    /// Look up a cached [`DeclRecord`] for `(module, source_slice)` that is
    /// valid in `elab`'s current world. Returns `(record, dep_map)` where
    /// `dep_map` maps every `old_abs` in `record.dep_positions` to its
    /// matching `new_abs` in `elab.psi()`. The provider retains the record
    /// for retries and subsequent cache publication.
    fn lookup(
        &mut self,
        elab: &Elaborator,
        module: &str,
        source_slice: &str,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)>;

    /// A prior successful single-target check differing only inside one
    /// theorem body. Returns its commit order, the changed record's index,
    /// and the byte shift after the proof. The provider must verify both
    /// sources and the upstream world before offering this schedule.
    fn proof_edit(&self) -> Option<(&[DeclRecord], usize, isize)> {
        None
    }

    /// Optional single-entry resident cache, scoped to the exact same
    /// verified base bundle and edited theorem as `proof_edit`.
    fn proof_prefix(&mut self) -> Option<&mut Option<ProofPrefix>> { None }

    /// A daemon publishing a new full snapshot can keep a bounded set
    /// of isolated theorem checkpoints from this same successful pass.
    fn prime_proofs(&mut self) -> Option<&mut Option<ProofPrefix>> { None }

    /// An exact publisher may persist the static tables needed to recover
    /// isolated proof checkpoints on another process's first request.
    fn proof_index(&mut self, _records: &[DeclRecord]) -> Option<&mut Option<Vec<u8>>> { None }

    /// Save or restore the provider's binding index in lockstep with the
    /// elaborator's committed world. A new ordered pass always starts empty.
    fn checkpoint_bindings(&mut self, _restore: bool) {}

    /// Validate a scheduled record against the live binding identities.
    fn lookup_ordered(
        &mut self,
        _elab: &Elaborator,
        _ordinal: usize,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
        None
    }

    /// Record the location of a committed producer, including one whose
    /// dependencies were already validated in a resident prefix.
    fn ordered_replayed(&mut self, _ordinal: usize, _base: usize) {}

    /// On a miss, a provider may suggest canonical keys whose bindings
    /// are still absent. The driver can try cache-only replay of those
    /// declarations, then must repeat the full lookup in the new world.
    fn lookup_with_hints(
        &mut self,
        elab: &Elaborator,
        module: &str,
        source_slice: &str,
        _missing: &mut Vec<String>,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
        self.lookup(elab, module, source_slice)
    }
}

impl DeclRecord {
    /// Before publishing an exact proof index, run the real relocator
    /// at the original base. This checks that the dependency list covers
    /// all references (including event scopes and opened proof terms).
    pub(crate) fn check_identity_relocation(&self) -> Option<()> {
        if self.dep_positions.last().is_some_and(|&p| p >= self.base_psi_len)
            || self.dep_positions.windows(2).any(|w| w[0] >= w[1])
        {
            return None;
        }
        module_relocate::relocate_decl_record_parts(self, self.base_psi_len, &mut |p|
            self.dep_positions.binary_search(&p).ok().map(|_| p)).ok()?;
        Some(())
    }

    /// Only for a checksummed original whose references passed the
    /// identity walk above and whose dependencies still occupy their
    /// original slots. Borrow the kernel DAGs and take ownership only
    /// of the events that will be installed in the live world.
    pub(crate) fn replay_in_place(&self, elab: &mut Elaborator) -> Result<(), ModuleReplayError> {
        let relocation = crate::stats::guard(crate::stats::Timer::DeclRelocate);
        if self.base_psi_len != elab.psi.bindings.len() {
            return Err(ModuleReplayError::DependencyIdentity);
        }
        if elab.pass.export_proofs.is_some() && !self.export_proofs_captured {
            return Err(ModuleReplayError::MetadataConflict("decl record without export proofs"));
        }
        let events = self.events.clone();
        drop(relocation);
        self.install_checked(elab, &self.extension, &self.sealed, &self.export_proofs, &self.opened_deps, events)?;
        elab.refresh_delta_psi();
        elab.memos.clear_positional();
        Ok(())
    }

    // Both relocated and in-place records go through the same gate.
    fn install_checked(
        &self, elab: &mut Elaborator, extension: &[GlobalBinding],
        sealed: &[(usize, Rc<SealedProof>)], export_proofs: &[(usize, Rc<SealedProof>)],
        opened_deps: &[(usize, Rc<SealedProof>)], events: Vec<DeltaEvent>,
    ) -> Result<(), ModuleReplayError> {
        let new_base = elab.psi.bindings.len();
        let _restore = crate::stats::guard(crate::stats::Timer::DeclRestore);
        for (dep_pos, expected) in opened_deps {
            if !elab
                .psi
                .sealed_kept(*dep_pos)
                .is_some_and(|current| same_proof(current, expected))
            {
                return Err(ModuleReplayError::OpenedProofChanged);
            }
        }

        for event in &events {
            Deltas(elab).preflight_module_event(event)?;
        }

        let mut clean = true;
        let checked = DeltasMut(elab).recheck_extension(
            &self.module,
            extension,
            sealed,
            false,
            &mut clean,
        )?;

        elab.psi = checked;
        if let Some(kept) = &mut elab.pass.export_proofs {
            for (k, proof) in export_proofs {
                if let Some(GlobalBinding::Tm { ty, body: None, .. }) = extension.get(*k) {
                    kept.insert(new_base + *k, (Rc::clone(ty), Rc::clone(proof)));
                }
            }
        }
        for event in events {
            DeltasMut(elab).apply_module_event(event);
        }

        Ok(())
    }

    pub fn replay_ordinal(&self) -> Option<usize> {
        self.replay_ordinal
    }

    pub fn was_replayed(&self) -> bool {
        self.replayed
    }

    /// An incremental store may retain a payload at its original source
    /// position. Restore current spans for full-module and editor readers.
    pub fn move_to_span(&mut self, start: usize) -> Option<()> {
        if start != self.span_start {
            let offset = i64::try_from(start).ok()? - i64::try_from(self.span_start).ok()?;
            let events = crate::module_image::relocate_events(&self.events, offset).ok()?;
            self.warnings = self.shifted_warnings(offset)?;
            self.events = events;
            self.span_start = start;
        }
        Some(())
    }

    pub fn shifted_warnings(&self, offset: i64) -> Option<Vec<Warning>> {
        let shift = |at: usize| at.checked_add_signed(isize::try_from(offset).ok()?);
        let mut warnings = self.warnings.clone();
        if offset != 0 {
            for w in &mut warnings {
                w.span.start = shift(w.span.start)?;
                w.span.end = shift(w.span.end)?;
                if let Some(fix) = w.fix.as_mut() {
                    fix.span.start = shift(fix.span.start)?;
                    fix.span.end = shift(fix.span.end)?;
                }
            }
        }
        Some(warnings)
    }

    /// Build a [`DeclRecord`] from freshly committed item outputs, collecting
    /// `dep_positions` exhaustively via [`module_relocate`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn capture(
        module: String,
        item_name: String,
        source: String,
        span_start: usize,
        base_psi_len: usize,
        extension: Vec<GlobalBinding>,
        sealed: Vec<(usize, Rc<SealedProof>)>,
        export_proofs: Vec<(usize, Rc<SealedProof>)>,
        export_proofs_captured: bool,
        opened_deps: Vec<(usize, Rc<SealedProof>)>,
        mut glued_deps: Vec<usize>,
        events: Vec<DeltaEvent>,
        static_fingerprint: Vec<u8>,
        imports: Arc<[UsageEvent]>,
        warnings: Vec<Warning>,
    ) -> Self {
        glued_deps.retain(|&p| p < base_psi_len);
        glued_deps.sort_unstable();
        glued_deps.dedup();
        let dep_positions = module_relocate::collect_decl_dep_positions(
            base_psi_len,
            &extension,
            &sealed,
            &export_proofs,
            &opened_deps,
            &glued_deps,
            &events,
        );
        Self {
            replayed: false,
            generator_reads: None,
            replay_ordinal: None,
            module,
            item_name,
            source,
            span_start,
            base_psi_len,
            dep_positions,
            extension,
            sealed,
            export_proofs,
            export_proofs_captured,
            opened_deps,
            glued_deps,
            events,
            static_fingerprint,
            imports,
            warnings,
        }
    }
}

/// The two module-wide pieces surrounding an item's name resolutions.
/// External candidates still consult the current name tables on every lookup.
pub(crate) struct ModuleFingerprint {
    scope: Vec<u8>,
    registries: Vec<u8>,
    has_tactic_imports: bool,
}

fn put_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}

fn fingerprint_scope(scope: Option<&Scope>) -> Vec<u8> {
    let mut out = Vec::new();
    if let Some(scope) = scope {
        let sb = crate::module_image::encode_interface_scope(scope);
        out.extend_from_slice(&(sb.len() as u32).to_le_bytes());
        out.extend_from_slice(&sb);
        // Qualified-only paths are local to this module and deliberately
        // absent from its public interface.
        out.extend_from_slice(&(scope.paths.len() as u32).to_le_bytes());
        for path in &scope.paths {
            put_str(&mut out, path);
        }
    } else {
        out.extend_from_slice(&0u32.to_le_bytes());
    }
    out
}

fn put_resolution(out: &mut Vec<u8>, outcome: crate::demand_index::LookupOutcome) {
    use crate::demand_index::LookupOutcome;
    match outcome {
        LookupOutcome::Found(e) => {
            out.push(1);
            put_str(out, &e.origin.origin_module);
            out.push(e.origin.kind as u8);
        }
        LookupOutcome::Ambiguous(es) => {
            out.push(2);
            out.extend_from_slice(&(es.len() as u32).to_le_bytes());
            for e in es {
                put_str(out, &e.origin.origin_module);
                out.push(e.origin.kind as u8);
            }
        }
        LookupOutcome::NeedsPrefixed(ids) => {
            out.push(3);
            out.extend_from_slice(&(ids.len() as u32).to_le_bytes());
        }
        LookupOutcome::NeedsGenerators(mods) => {
            out.push(4);
            out.extend_from_slice(&(mods.len() as u32).to_le_bytes());
        }
        LookupOutcome::NotFound => out.push(0),
    }
}

fn fingerprint_registries(index: &crate::demand_index::DemandIndex, in_mod: usize) -> Vec<u8> {
    use crate::demand_index::HeadKey;
    let m = &index.modules[in_mod];
    let mut out = Vec::new();
    // Adding an induction proof can change which companions a measured
    // function generates even when that function's own source is unchanged.
    out.extend_from_slice(&(m.induction_heads.len() as u32).to_le_bytes());
    for head in &m.induction_heads {
        put_str(&mut out, head);
    }
    // Scoped dictionaries override ambient instances, last one wins.
    // Their order can change without changing any registry head or
    // the bindings of the previously selected dictionary.
    out.extend_from_slice(&(m.use_instances.len() as u32).to_le_bytes());
    for id in &m.use_instances {
        put_str(&mut out, &index.registries.use_instance_targets[id]);
    }
    // Ambient registry head counts in the ordinary and tactic closures.
    let in_closure = |midx: usize| {
        m.ordinary_closure.contains(&midx) || m.tactic_closure.contains(&midx)
    };
    let put_head = |buf: &mut Vec<u8>, hk: &HeadKey| match hk {
        HeadKey::Named(s) => {
            buf.push(1);
            put_str(buf, s);
        }
        HeadKey::Wildcard => buf.push(0),
    };
    out.push(0xF1);
    for ((fk, sym, hk), ids) in &index.registries.designations {
        let cnt = ids.iter().filter(|id| in_closure(id.module_idx)).count() as u32;
        if cnt > 0 {
            out.push(*fk);
            put_str(&mut out, sym);
            put_head(&mut out, hk);
            out.extend_from_slice(&cnt.to_le_bytes());
        }
    }
    out.push(0xF2);
    for ((cls, hk), ids) in &index.registries.instances {
        let cnt = ids.iter().filter(|id| in_closure(id.module_idx)).count() as u32;
        if cnt > 0 {
            put_str(&mut out, cls);
            put_head(&mut out, hk);
            out.extend_from_slice(&cnt.to_le_bytes());
        }
    }
    out.push(0xF3);
    for (hk, ids) in &index.registries.evidence {
        let cnt = ids.iter().filter(|id| in_closure(id.module_idx)).count() as u32;
        if cnt > 0 {
            put_head(&mut out, hk);
            out.extend_from_slice(&cnt.to_le_bytes());
        }
    }
    out.push(0xF4);
    for (hk, ids) in &index.registries.registered {
        let cnt = ids.iter().filter(|id| in_closure(id.module_idx)).count() as u32;
        if cnt > 0 {
            put_head(&mut out, hk);
            out.extend_from_slice(&cnt.to_le_bytes());
        }
    }
    out
}

impl Elaborator {
    /// Collect proposition-only theorem proofs committed at Ψ positions
    /// `>= base_psi` when `keep_proofs_for_export` is active, paired with a
    /// flag recording whether export-proof capture was enabled.
    pub(crate) fn collect_export_proofs_since(
        &self,
        base_psi: usize,
    ) -> (Vec<(usize, Rc<SealedProof>)>, bool) {
        let Some(map) = &self.pass.export_proofs else {
            return (Vec::new(), false);
        };
        let proofs = map
            .range(base_psi..)
            .filter_map(|(i, (stmt, proof))| match self.psi.bindings.get(*i) {
                Some(GlobalBinding::Tm { ty, body: None, .. }) if ty == stmt => {
                    Some((i - base_psi, Rc::clone(proof)))
                }
                _ => None,
            })
            .collect();
        (proofs, true)
    }

    /// The call-site contract that the kernel binding erases. In particular,
    /// changing a parameter name or default can change an unchanged caller.
    /// Keep spans and bodies out so moving a declaration or changing an
    /// opaque proof does not invalidate its clients.
    pub fn decl_call_signature(&self, key: &str) -> Vec<u8> {
        let mut bytes = self.names.global_unnoted(key)
            .map(|info| crate::module_image::encode_interface_signature(&info.params, None))
            .unwrap_or_default();
        if let Some((module, name)) = crate::names::split_qual(key)
            && let Some((_, vis)) = self.names.visibility_in(module, name)
        {
            bytes.push(vis as u8);
        } else {
            bytes.push(0xff);
        }
        bytes
    }

    /// A facade can change which declarations are visible without adding
    /// any bindings to Ψ. Exact SCC hits depend on these interfaces too.
    pub fn decl_scope_interfaces(&self) -> impl Iterator<Item = Vec<u8>> + '_ {
        self.names.replay_scopes().map(crate::module_image::encode_interface_scope)
    }

    /// Deterministic fingerprint of the static name/registry environment seen
    /// by an item `source_slice` in `module` during demand-driven elaboration:
    /// covers `module`'s entry `Scope`, how every identifier in `source_slice`
    /// resolves in the active `DemandIndex`, and the ambient registry heads in
    /// `module`'s closure (independent of line numbers or item indices).
    pub fn item_static_fingerprint(&self, module: &str, source_slice: &str) -> Vec<u8> {
        let scope = self.names.module_scope(module);
        let Some((demand, in_mod)) = self.pass.demand.as_ref()
            .and_then(|d| Some((d, *d.index.by_name.get(module)?)))
        else {
            return fingerprint_scope(scope);
        };
        let mut cache = demand.fingerprints.borrow_mut();
        let fixed = cache.entry(in_mod).or_insert_with(|| ModuleFingerprint {
            scope: fingerprint_scope(scope),
            registries: fingerprint_registries(&demand.index, in_mod),
            has_tactic_imports: demand.index.modules[in_mod].imports.iter().any(|imp| imp.tactic),
        });
        // Preserve the exact wire order while borrowing the spelling of each
        // identifier. Sorting and deduplicating matches source_identifiers.
        let mut idents: Vec<_> = module_relocate::identifier_runs(source_slice).collect();
        idents.sort_unstable();
        idents.dedup();
        let mut out = Vec::with_capacity(fixed.scope.len() + fixed.registries.len() + 16 * idents.len());
        out.extend_from_slice(&fixed.scope);
        // An imported facade inside this SCC can pass on aliases from
        // outside it, even when this module has no external qualifiers.
        let external = scope.filter(|s| !s.imports.is_empty()
            || !s.paths.is_empty() || !s.tactics.is_empty());
        // A bare lookup can still resolve to the same local or imported
        // name after a facade stops exporting it. Record the route for
        // qualified references too, using the converged export tables
        // so this is independent of which items have committed so far.
        if source_slice.contains("::") && let Some(s) = scope {
            for via in s.imports.iter().map(|imp| &imp.module)
                .chain(&s.paths)
                .chain(&s.tactics)
            {
                let Some(&idx) = demand.index.by_name.get(via) else { continue };
                let exported = &demand.index.modules[idx].exported;
                for &ident in &idents {
                    if let Some(entry) = exported.get(ident) {
                        put_str(&mut out, via);
                        put_str(&mut out, ident);
                        put_str(&mut out, &entry.origin.origin_module);
                        out.extend_from_slice(&[entry.origin.kind as u8, entry.vis as u8]);
                    }
                }
            }
            put_str(&mut out, "");
        }
        for &ident in &idents {
            put_str(&mut out, ident);
            let candidates = external.map(|s| self.names.external_candidates(ident, s, &demand.index))
                .unwrap_or_default();
            out.extend_from_slice(&(candidates.len() as u32).to_le_bytes());
            for (via, origin, kind, vis) in candidates {
                put_str(&mut out, via);
                put_str(&mut out, origin);
                out.extend_from_slice(&[kind, vis]);
            }
            let start = out.len();
            put_resolution(&mut out, demand.index.resolve_bare_in_mode(in_mod, ident, false));
            if fixed.has_tactic_imports {
                put_resolution(&mut out, demand.index.resolve_bare_in_mode(in_mod, ident, true));
            } else {
                // The mode only changes which in-graph imports participate.
                out.extend_from_within(start..);
            }
        }
        out.extend_from_slice(&fixed.registries);
        out
    }

    /// Relocate and replay one [`DeclRecord`] onto `self` (assuming `self.names`
    /// is already switched to `record.module`'s scope).
    ///
    /// Every kernel binding in `record.extension` is rechecked or vouched
    /// through the installed [`crate::gate::KernelGate`]; every event faces
    /// preflight before commit. On success, returns the record's warnings with
    /// spans shifted to `new_span_start`.
    pub fn replay_decl_record(
        &mut self,
        record: &DeclRecord,
        new_span_start: usize,
        dep_map: &mut dyn FnMut(usize) -> Option<usize>,
    ) -> Result<Vec<Warning>, ModuleReplayError> {
        let warnings = self.replay_record_into_prefix(record, new_span_start, dep_map)?;
        self.refresh_delta_psi();
        self.memos.clear_positional();
        Ok(warnings)
    }

    /// Extend the live gate prefix and registries. The caller publishes the
    /// elaboration world before returning to source elaboration.
    fn replay_record_into_prefix(
        &mut self,
        record: &DeclRecord,
        new_span_start: usize,
        dep_map: &mut dyn FnMut(usize) -> Option<usize>,
    ) -> Result<Vec<Warning>, ModuleReplayError> {
        if self.pass.export_proofs.is_some() && !record.export_proofs_captured {
            return Err(ModuleReplayError::MetadataConflict(
                "decl record captured without export proofs",
            ));
        }

        let new_base = self.psi.bindings.len();
        let relocation = crate::stats::guard(crate::stats::Timer::DeclRelocate);
        let relocated = module_relocate::relocate_decl_record_parts(record, new_base, dep_map)
            .map_err(|_| ModuleReplayError::DependencyIdentity)?;

        let offset = i64::try_from(new_span_start).ok()
            .zip(i64::try_from(record.span_start).ok())
            .map(|(to, from)| to - from)
            .ok_or(ModuleReplayError::MetadataConflict("decl record span"))?;
        let warnings = record.shifted_warnings(offset)
            .ok_or(ModuleReplayError::MetadataConflict("decl warning span"))?;
        let events = if offset == 0 {
            relocated.events
        } else {
            crate::module_image::relocate_events(&relocated.events, offset)
                .map_err(|_| ModuleReplayError::MetadataConflict("relocated decl record"))?
        };

        drop(relocation);
        record.install_checked(
            self, &relocated.extension, &relocated.sealed, &relocated.export_proofs,
            &relocated.opened_deps, events,
        )?;
        Ok(warnings)
    }

    fn finish_scc_replay(
        &mut self,
        records: &[DeclRecord],
        reexport_aliases: &[(String, String, String)],
    ) {
        // Relocation, event preflight and the gate use the live Ψ and names.
        // No source is elaborated inside either SCC replay loop. Rebuild the
        // elaborator's interface withholding policy just once, in the final
        // scope, instead of scanning every visible interface for every item.
        if !records.is_empty() {
            self.refresh_delta_psi();
            self.memos.clear_positional();
        }
        for (facade, origin, name) in reexport_aliases {
            self.names.publish_reexport_alias(facade, origin, name);
        }
        self.names.finish_layer();
    }

    /// Replay a complete cached cyclic SCC (`scopes` + ordered `records`) onto
    /// `self` with zero source parsing or elaboration, relocating each record
    /// through `dep_map(record_idx, old_abs) -> Option<new_abs>` and vouching
    /// every kernel binding through the installed gate.
    ///
    /// `dep_map` may inspect the live gate Ψ and committed names to resolve
    /// dependencies. The source elaboration world is refreshed only at SCC
    /// commit, so the callback must not start elaboration from this prefix.
    /// `reexport_aliases` lists `(facade_mod, origin_mod, name)` aliases to
    /// publish across SCC facades at the end of the SCC.
    pub fn replay_scc_records(
        &mut self,
        scopes: &[Scope],
        records: &[DeclRecord],
        reexport_aliases: &[(String, String, String)],
        mut dep_map: impl FnMut(usize, usize, &Elaborator) -> Option<usize>,
    ) -> Result<Vec<Vec<Warning>>, ModuleReplayError> {
        let mut by_mod: BTreeMap<&str, usize> = BTreeMap::new();
        for (i, s) in scopes.iter().enumerate() {
            by_mod.insert(s.module.as_str(), i);
        }

        let checkpoint = self.module_pass_checkpoint();
        self.names.finish_layer();
        for s in scopes {
            self.names.register_module_scope(s.clone());
        }

        let mut per_mod_warnings: Vec<Vec<Warning>> = vec![Vec::new(); scopes.len()];
        let mut active = None;
        let mut mapped = Vec::new();
        for (rec_idx, record) in records.iter().enumerate() {
            let Some(&mod_idx) = by_mod.get(record.module.as_str()) else {
                self.restore_module_pass(checkpoint);
                return Err(ModuleReplayError::MetadataConflict("record module not in SCC"));
            };
            if active != Some(mod_idx) {
                self.names.switch_scope(scopes[mod_idx].clone());
                active = Some(mod_idx);
            }
            // The record already supplies sorted keys. Reuse a parallel
            // value buffer, keeping lookup restricted to this record's
            // validated dependencies even for an identity relocation.
            mapped.clear();
            let deps = &record.dep_positions;
            for (i, &old_abs) in deps.iter().enumerate() {
                if old_abs >= record.base_psi_len || (i > 0 && deps[i - 1] >= old_abs) {
                    self.restore_module_pass(checkpoint);
                    return Err(ModuleReplayError::DependencyIdentity);
                }
                let Some(new_abs) = dep_map(rec_idx, old_abs, self) else {
                    self.restore_module_pass(checkpoint);
                    return Err(ModuleReplayError::DependencyIdentity);
                };
                mapped.push(new_abs);
            }
            match self.replay_record_into_prefix(record, record.span_start, &mut |a| {
                deps.binary_search(&a).ok().map(|i| mapped[i])
            }) {
                Ok(ws) => per_mod_warnings[mod_idx].extend(ws),
                Err(e) => {
                    self.restore_module_pass(checkpoint);
                    return Err(e);
                }
            }
        }

        self.finish_scc_replay(records, reexport_aliases);
        Ok(per_mod_warnings)
    }

    /// Replay a freshly elaborated [`CyclicElabOutcome`] produced by a parallel
    /// worker thread forked from this elaborator at `base_psi_len` (`0..base_psi_len`
    /// is an exact prefix of `self.psi`).
    ///
    /// External dependencies (`old_abs < base_psi_len`) map by identity; intra-SCC
    /// dependencies (`old_abs >= base_psi_len`) are remapped incrementally as each
    /// record commits to `self`. Returns the relocated [`DeclRecord`]s aligned to
    /// `self`'s Ψ positions so cache writers can persist them directly against `self`.
    pub fn replay_scc_from_prefix(
        &mut self,
        base_psi_len: usize,
        outcome: &CyclicElabOutcome,
    ) -> Result<Vec<DeclRecord>, ModuleReplayError> {
        let mut by_mod: BTreeMap<&str, usize> = BTreeMap::new();
        for (i, s) in outcome.scopes.iter().enumerate() {
            by_mod.insert(s.module.as_str(), i);
        }

        let checkpoint = self.module_pass_checkpoint();
        self.names.finish_layer();
        for s in &outcome.scopes {
            self.names.register_module_scope(s.clone());
        }

        let mut intra_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut relocated_records: Vec<DeclRecord> = Vec::with_capacity(outcome.records.len());

        let mut active = None;
        for record in &outcome.records {
            if self.pass.export_proofs.is_some() && !record.export_proofs_captured {
                self.restore_module_pass(checkpoint);
                return Err(ModuleReplayError::MetadataConflict(
                    "declaration record lacks export proofs",
                ));
            }
            let Some(&mod_idx) = by_mod.get(record.module.as_str()) else {
                self.restore_module_pass(checkpoint);
                return Err(ModuleReplayError::MetadataConflict("record module not in SCC"));
            };
            if active != Some(mod_idx) {
                self.names.switch_scope(outcome.scopes[mod_idx].clone());
                active = Some(mod_idx);
            }
            let new_base = self.psi.bindings.len();
            let relocated = match module_relocate::relocate_decl_record_parts(
                record,
                new_base,
                &mut |old_abs| {
                    if old_abs < base_psi_len {
                        Some(old_abs)
                    } else {
                        intra_map.get(&old_abs).copied()
                    }
                },
            ) {
                Ok(r) => r,
                Err(_) => {
                    self.restore_module_pass(checkpoint);
                    return Err(ModuleReplayError::DependencyIdentity);
                }
            };

            for (dep_pos, expected) in &relocated.opened_deps {
                if !self
                    .psi
                    .sealed_kept(*dep_pos)
                    .is_some_and(|current| same_proof(current, expected))
                {
                    self.restore_module_pass(checkpoint);
                    return Err(ModuleReplayError::OpenedProofChanged);
                }
            }
            for event in &relocated.events {
                if let Err(e) = Deltas(self).preflight_module_event(event) {
                    self.restore_module_pass(checkpoint);
                    return Err(e);
                }
            }
            let mut clean = true;
            let checked = match DeltasMut(self).recheck_extension(
                &record.module,
                &relocated.extension,
                &relocated.sealed,
                false,
                &mut clean,
            ) {
                Ok(checked) => checked,
                Err(e) => {
                    self.restore_module_pass(checkpoint);
                    return Err(e);
                }
            };

            self.psi = checked;
            if let Some(kept) = &mut self.pass.export_proofs {
                for (k, proof) in &relocated.export_proofs {
                    if let Some(GlobalBinding::Tm { ty, body: None, .. }) =
                        relocated.extension.get(*k)
                    {
                        kept.insert(new_base + *k, (Rc::clone(ty), Rc::clone(proof)));
                    }
                }
            }
            for event in &relocated.events {
                DeltasMut(self).apply_module_event(event.clone());
            }

            let glued_deps: Vec<usize> = record
                .glued_deps
                .iter()
                .filter_map(|&old_a| {
                    if old_a < base_psi_len {
                        Some(old_a)
                    } else {
                        intra_map.get(&old_a).copied()
                    }
                })
                .collect();

            for k in 0..record.extension.len() {
                intra_map.insert(record.base_psi_len + k, new_base + k);
            }

            let mut relocated_record = DeclRecord::capture(
                record.module.clone(),
                record.item_name.clone(),
                record.source.clone(),
                record.span_start,
                new_base,
                relocated.extension,
                relocated.sealed,
                relocated.export_proofs,
                record.export_proofs_captured,
                relocated.opened_deps,
                glued_deps,
                relocated.events,
                record.static_fingerprint.clone(),
                record.imports.clone(),
                record.warnings.clone(),
            );
            relocated_record.generator_reads = record.generator_reads.clone();
            relocated_records.push(relocated_record);
        }

        self.finish_scc_replay(&outcome.records, &outcome.reexport_aliases);
        Ok(relocated_records)
    }
}

const _: fn() = || {
    fn assert_send<T: Send>() {}
    assert_send::<DeclRecord>();
    assert_send::<CyclicElabOutcome>();
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::demand::DemandContext;
    use crate::demand_index::DemandIndex;
    use heather_syntax::parse_file;

    #[test]
    fn scc_replay_rolls_back_incomplete_maps_and_publishes_the_final_world() {
        let mut original = Elaborator::with_prelude().unwrap();
        let mut replay = original.fork();
        let mut worker = original.fork();
        let base = original.psi().bindings.len();
        let outcome = original.elab_cyclic_modules_cached(&[
            ("a", "import b;
                fn first_step(n: Nat) -> Nat { Succ(n) }
                fn last_step(n: Nat) -> Nat { middle_step(n) }", crate::LintProfile::Default),
            ("b", "import a;
                fn second_step(n: Nat) -> Nat { first_step(n) }
                fn middle_step(n: Nat) -> Nat { second_step(n) }", crate::LintProfile::Default),
        ], None, true).unwrap();

        // Refuse a missing upstream position even on an identity replay,
        // after earlier records have already extended Ψ and published names.
        let mut broken = outcome.records.clone();
        let last = broken.last_mut().unwrap();
        assert!(last.base_psi_len > base && !last.dep_positions.is_empty());
        last.dep_positions.clear();
        assert!(matches!(
            replay.replay_scc_records(&outcome.scopes, &broken, &outcome.reexport_aliases,
                |_, pos, _| Some(pos)),
            Err(ModuleReplayError::DependencyIdentity)
        ));
        assert_eq!(replay.psi().bindings.len(), base);
        assert_eq!(replay.delta_psi.bindings.len(), base);
        assert!(!replay.has_global("a::first_step"));

        replay.replay_scc_records(&outcome.scopes, &outcome.records, &outcome.reexport_aliases,
            |i, pos, live| {
                assert_eq!(live.psi().bindings.len(), outcome.records[i].base_psi_len);
                assert_eq!(live.names.module(), outcome.records[i].module.as_str());
                Some(pos)
            }).unwrap();
        worker.replay_scc_from_prefix(base, &outcome).unwrap();
        for loaded in [&mut replay, &mut worker] {
            assert_eq!(loaded.psi(), original.psi());
            assert_eq!(loaded.delta_psi.bindings.len(), loaded.psi().bindings.len());
            loaded.elab_module_source("client",
                "import a; theorem after_replay(): last_step(1) = 2 { refl }").unwrap();
        }
    }

    #[test]
    fn cached_fingerprints_match_both_lookup_modes_across_module_switches() {
        let helper = parse_file("fn helper() -> Nat { 1 }").unwrap();
        let ordinary = parse_file("import support;").unwrap();
        let tactic = parse_file("import support for tactics;").unwrap();
        let index = DemandIndex::build(
            &[("support", &helper), ("ordinary", &ordinary), ("tactic_only", &tactic)], &[],
        ).unwrap();
        let mut elab = Elaborator::with_prelude().unwrap();
        let demand = DemandContext::for_modules(index, &[1, 1, 1]);
        elab.pass.demand = Some(Rc::clone(&demand));
        let src = "helper α' helper\0β_1 α' 23";
        let mut results = Vec::new();
        for i in [1, 2, 1] {
            let module = &demand.index.modules[i].name;
            let mut expected = fingerprint_scope(None);
            for ident in module_relocate::source_identifiers(src) {
                put_str(&mut expected, &ident);
                expected.extend_from_slice(&0u32.to_le_bytes()); // no external candidates
                for mode in [false, true] {
                    put_resolution(&mut expected, demand.index.resolve_bare_in_mode(i, &ident, mode));
                }
            }
            expected.extend_from_slice(&fingerprint_registries(&demand.index, i));
            let actual = elab.item_static_fingerprint(module, src);
            assert_eq!(actual, expected);
            results.push(actual);
        }
        assert_ne!(results[0], results[1]);
        assert_eq!(results[0], results[2]);
    }
}
