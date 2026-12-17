//! A successful ordered check can leave just one hole in an exact bundle.
//! Keep the proof that the remaining records are copyable, not a second
//! copy of the checked world. All offsets are relative to the full base.
use super::*;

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
        let mut shifted = Vec::new();
        let mut diagnostics = Vec::new();
        for (i, (rec, old)) in outcome.records.iter().zip(&full.records).enumerate() {
            let moves = old.module == previous.module && old.span_start > previous.span_start;
            let shift = if moves { edit.shift as i64 } else { 0 };
            if old.base_psi_len != rec.base_psi_len || old.module != rec.module
                || (i == at && old.span_start != previous.span_start)
                || (i != at && exact_edit::proof_reference(full, rec, &slots[i], index) != Some((i, shift)))
            {
                return None;
            }
            shifted.push(moves);
            if i == at || (old.module == previous.module && !old.warnings.is_empty()) {
                diagnostics.push(i);
            }
        }
        Some(Self {
            previous: previous.clone(), scopes: outcome.scopes.clone(), shifted, diagnostics,
            warnings: outcome.warnings.clone(),
            demanded: outcome.records.iter().map(|r| r.module.clone()).collect(),
        })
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
            warnings, &[rec], &[slots], cache.limits,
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
        let tail = saved.retained.as_ref()?;
        let prefix = saved.prefix.as_mut()?;
        let rec = match prefix.recheck_opaque(initial, modules, target, &tail.previous)? {
            Ok(rec) => rec,
            Err(error) => return Some(Err(error)),
        };
        let warnings = tail.warnings(edit, target, &rec)?;
        let _store = stats::guard(Timer::DeclStore);
        let elab = prefix.prefix_elaborator();
        saved.bindings.sync(&elab);
        if let Some(slots) = compute_dep_slots_one(&rec, &elab, &saved.bindings)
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
