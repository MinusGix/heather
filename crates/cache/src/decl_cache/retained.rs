//! A successful ordered check can leave just one hole in an exact bundle.
//! Keep the proof that the remaining records are copyable, not a second
//! copy of the checked world. All offsets are relative to the full base.
use super::*;

// A daemon that checked the original file knows both the complete commit
// order and the binding hashes. Only isolated checks can use this index.
// A resumed demand pass needs its own index truncated to the prefix.
pub(super) struct Prime {
    pub(super) prefix: heather_elab::decl_record::ProofPrefix,
    warnings: Vec<Vec<Warning>>,
    identities: Option<Vec<ReplayIdentity>>,
}

impl DeclRecordCache {
    pub(super) fn read_original(&self, base: exact_edit::Base) -> Option<Arc<LoadedSccBundle>> {
        let bytes = read_bounded(&self.exact_path(base.key), self.limits.max_bytes)?;
        if !bytes.ends_with(&base.checksum) { return None; }
        let bundle = decode_bundle(&bytes, self.limits)?;
        (bundle.semantics == SemanticsIdentity::current()).then(|| Arc::new(bundle))
    }
}

impl ResidentProof {
    /// An exact open from disk can seed the same checkpoints as a complete
    /// demand pass. Only the original full snapshot qualifies, never a delta.
    pub fn open_original(
        &mut self, cache: &DeclRecordCache, key: SccCacheKey, initial: &Elaborator,
        modules: &[(&str, &str, LintProfile)], target: usize, tactic_only: &[usize],
    ) -> Option<RetainedCheck> {
        let (module, src, _) = modules[target];
        let load = stats::guard(Timer::DeclLoad);
        let hint = read_bounded(&cache.module_path(module).with_extension("proof"), (4 << 20) + 64)?;
        let mut reader = Reader(&hint);
        let base = exact_edit::Base::read(&mut reader)?;
        if base.key != key || reader.0 != src.as_bytes() { return None; }
        let meta = cache.exact_path(key).metadata().ok()?;
        let stamp = Some((meta.modified().ok()?, meta.len()));
        let bundle = cache.read_original(base)?;
        drop(load);
        let changed = bundle.records.iter().position(|r| r.module == module && r.can_retain_suffix(&[]))?;
        let edit = ProofEdit { base, stamp, bundle, changed, shift: 0, moved: BTreeMap::new() };
        let warnings = self.prime_disk(cache, initial, modules, target, &edit, None)?;
        let deferred_tactic_modules = tactic_only.iter().filter(|&&ord|
            !edit.bundle.records.iter().any(|r| r.module == modules[ord].0)).count();
        Some(RetainedCheck { warnings, replayed_items: 0, deferred_tactic_modules })
    }

    fn prime_disk(
        &mut self, cache: &DeclRecordCache, initial: &Elaborator, modules: &[(&str, &str, LintProfile)], target: usize,
        edit: &ProofEdit, edited: Option<&str>,
    ) -> Option<Vec<Vec<Warning>>> {
        let full = &edit.bundle;
        // One replaceable sidecar per module. A missing file, concurrent
        // replacement or corrupt image costs only a normal preparation.
        let image = full.proof_index.and_then(|expected| {
            let _load = stats::guard(Timer::DeclLoad);
            let path = cache.module_path(modules[target].0).with_extension("demand");
            let mut bytes = read_bounded(&path, MAX_PROOF_INDEX)?;
            let payload = bytes.strip_suffix(&edit.base.checksum[..])?;
            if proof_index_hash(modules, payload) != expected { return None; }
            bytes.truncate(payload.len());
            Some(bytes)
        });
        let mut bindings = PsiHashIndex::new();
        let (image, mut positions) = image.as_deref().and_then(|bytes| {
            let _validate = stats::guard(Timer::DeclValidate);
            identity::decode(bytes, &full.records, initial, &mut bindings)
        }).unzip();
        let prefix = heather_elab::decl_record::ProofPrefix::replay_original(
            initial, modules, target, &full.records, &full.scopes, edited.map(|src| (edit.changed, src)),
            image, |i, live| {
                let _validate = stats::guard(Timer::DeclValidate);
                if let Some(ids) = &mut positions {
                    return ids.validate(live, &full.records[i], &full.dep_slots[i]);
                }
                bindings.sync(live);
                full.dep_slots[i].iter().all(|slot| bindings.find_counterpart(slot) == Some(slot.old_abs))
            },
        )?;
        let by_name: BTreeMap<_, _> = modules.iter().enumerate().map(|(i, m)| (m.0, i)).collect();
        let mut warnings = vec![Vec::new(); modules.len()];
        for r in &full.records {
            warnings[*by_name.get(r.module.as_str())?].extend_from_slice(&r.warnings);
        }
        for (ws, imports) in warnings.iter_mut().zip(&full.import_warnings) {
            ws.extend_from_slice(imports);
        }
        *self = Self {
            prime: Some(Prime { prefix, warnings: warnings.clone(), identities: positions.map(|p| p.hashes) }),
            edit: Some(edit.clone()), bindings, ..Self::default()
        };
        Some(warnings)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn install_prime(
        &mut self, cache: &DeclRecordCache, base: exact_edit::Base, module: &str, src: &str,
        prefix: heather_elab::decl_record::ProofPrefix, outcome: &CyclicElabOutcome,
        elab: &Elaborator, bindings: PsiHashIndex,
    ) -> Option<()> {
        let target = outcome.scopes.iter().position(|s| s.module == module)?;
        let start = prefix.local_start(target, src)?;
        let changed = outcome.records.iter().position(|r| r.module == module && r.span_start == start)?;
        let meta = cache.exact_path(base.key).metadata().ok()?;
        let stamp = Some((meta.modified().ok()?, meta.len()));
        let bundle = Arc::new(LoadedSccBundle {
            semantics: SemanticsIdentity::current(),
            scopes: outcome.scopes.clone(),
            reexport_aliases: outcome.reexport_aliases.clone(),
            records: outcome.records.clone(),
            dep_slots: compute_dep_slots(&outcome.records, elab, &bindings)?,
            import_warnings: Vec::new(), proof_index: None, environment: None,
        });
        *self = Self {
            prime: Some(Prime { prefix, warnings: outcome.warnings.clone(), identities: None }),
            edit: Some(ProofEdit { base, stamp, bundle, changed, shift: 0, moved: BTreeMap::new() }),
            bindings,
            ..Self::default()
        };
        Some(())
    }
}

pub(super) struct Retained {
    previous: DeclRecord,
    // Keep the checked scopes. Disk scopes omit source-only qualified paths.
    scopes: Vec<Scope>,
    demanded: BTreeSet<String>,
    warnings: Vec<Vec<Warning>>,
    diagnostics: Vec<usize>,
    shifted: Vec<bool>,
}

impl Retained {
    pub(super) fn capture(
        edit: &ProofEdit, outcome: &CyclicElabOutcome, slots: &[Vec<DepSlot>], index: &PsiHashIndex,
    ) -> Option<Self> {
        let full = &edit.bundle;
        let at = edit.changed;
        let previous = outcome.records.get(at)?;
        if outcome.records.len() != full.records.len()
            || outcome.reexport_aliases != full.reexport_aliases
            || previous.replay_ordinal().is_some()
            || !previous.can_retain_suffix(&outcome.records[at + 1..])
        {
            return None;
        }
        for (i, (rec, old)) in outcome.records.iter().zip(&full.records).enumerate() {
            let moves = old.module == previous.module && old.span_start > previous.span_start;
            let shift = if moves { edit.shift as i64 } else { 0 };
            if old.base_psi_len != rec.base_psi_len || old.module != rec.module
                || (i == at && old.span_start != previous.span_start)
                || (i != at && exact_edit::proof_reference(full, rec, &slots[i], index) != Some((i, shift)))
            {
                return None;
            }
        }
        Some(Self::new(edit, previous, &outcome.scopes, &outcome.warnings))
    }

    fn new(edit: &ProofEdit, previous: &DeclRecord, scopes: &[Scope], warnings: &[Vec<Warning>]) -> Self {
        let at = edit.changed;
        let mut shifted = Vec::new();
        let mut diagnostics = Vec::new();
        for (i, old) in edit.bundle.records.iter().enumerate() {
            let moves = old.module == previous.module && old.span_start > previous.span_start;
            shifted.push(moves);
            if i == at || (old.module == previous.module && !old.warnings.is_empty()) {
                diagnostics.push(i);
            }
        }
        Self {
            previous: previous.clone(), scopes: scopes.to_vec(), shifted, diagnostics,
            warnings: warnings.to_vec(),
            demanded: edit.bundle.records.iter().map(|r| r.module.clone()).collect(),
        }
    }

    fn warnings(&self, edit: &ProofEdit, target: usize, rec: &DeclRecord) -> Option<Vec<Vec<Warning>>> {
        let mut warnings = self.warnings.clone();
        let mut local = Vec::new();
        for &i in &self.diagnostics {
            if i == edit.changed {
                local.extend_from_slice(&rec.warnings);
            } else {
                let shift = if self.shifted[i] { edit.shift as i64 } else { 0 };
                local.extend(edit.bundle.records[i].shifted_warnings(shift)?);
            }
        }
        local.extend(warnings[target].iter().filter(|w| w.lint == Lint::UnusedImport).cloned());
        warnings[target] = local;
        Some(warnings)
    }

    fn encode(
        &self, cache: &DeclRecordCache, key: SccCacheKey, edit: &ProofEdit,
        rec: DeclRecord, slots: Vec<DepSlot>, warnings: &[Vec<Warning>],
    ) -> Option<Vec<u8>> {
        let full = &edit.bundle;
        let mut runs = edit_runs::Runs::default();
        for (i, &moves) in self.shifted.iter().enumerate() {
            if i == edit.changed {
                runs.inline();
            } else {
                runs.copy(i, if moves { edit.shift as i64 } else { 0 })?;
            }
        }
        let n = full.records.len();
        let inline = encode_bundle(
            SemanticsIdentity::current(), &self.scopes, &full.reexport_aliases,
            warnings, &[rec], &[slots], None, cache.limits,
        )?;
        exact_edit::finish(cache, key, edit.base, "", n, n, runs, inline)
    }
}

pub struct RetainedCheck {
    pub warnings: Vec<Vec<Warning>>,
    pub replayed_items: usize,
    pub deferred_tactic_modules: usize,
}

impl DemandDeclProvider<'_> {
    /// Only for a daemon check that consumes diagnostics, never a caller
    /// requiring a populated elaborator. The normal provider has already
    /// validated the base, upstream digest and single-body edit.
    pub fn recheck_opaque(
        &mut self, initial: &Elaborator, modules: &[(&str, &str, LintProfile)],
        target: usize, key: SccCacheKey, tactic_only: &[usize],
    ) -> Option<Result<RetainedCheck, heather_elab::ElabError>> {
        let edit = self.proof_edit.as_ref()?;
        let saved = self.resident.as_deref_mut()?;
        if let Some(original) = self.original.take() {
            if !edit.bundle.records[edit.changed].can_retain_suffix(&edit.bundle.records[edit.changed + 1..]) {
                return None;
            }
            let mut base = modules.to_vec();
            base[target].1 = &original;
            saved.prime_disk(self.cache, initial, &base, target, edit, Some(modules[target].1))?;
        }
        let prefix = if let Some(prime) = &mut saved.prime {
            let old = &edit.bundle.records[edit.changed];
            if prime.prefix.local_start(target, modules[target].1)? != old.span_start { return None; }
            if saved.retained.as_ref().is_none_or(|tail| tail.previous.span_start != old.span_start) {
                if !old.can_retain_suffix(&edit.bundle.records[edit.changed + 1..]) { return None; }
                saved.retained = Some(Retained::new(edit, old, &edit.bundle.scopes, &prime.warnings));
            }
            &mut prime.prefix
        } else {
            saved.prefix.as_mut()?
        };
        let tail = saved.retained.as_ref()?;
        let rec = match prefix.recheck_opaque(initial, modules, target, &tail.previous)? {
            Ok(rec) => rec,
            Err(error) => return Some(Err(error)),
        };
        let warnings = tail.warnings(edit, target, &rec)?;
        let _store = stats::guard(Timer::DeclStore);
        let elab = prefix.prefix_elaborator();
        if saved.prime.is_none() { saved.bindings.sync(&elab); }
        let hashes = saved.prime.as_ref().and_then(|p| p.identities.as_deref())
            .unwrap_or(&saved.bindings.replay_hashes);
        if let Some(slots) = compute_dep_slots_with(&rec, &elab, hashes)
            && let Some(bytes) = tail.encode(self.cache, key, edit, rec, slots, &warnings)
        {
            let _ = write_atomic(&self.cache.exact_path(key), &bytes);
        }
        let deferred = tactic_only.iter().filter(|&&ord| !tail.demanded.contains(modules[ord].0)).count();
        Some(Ok(RetainedCheck {
            warnings, replayed_items: edit.bundle.records.len() - 1, deferred_tactic_modules: deferred,
        }))
    }
}
