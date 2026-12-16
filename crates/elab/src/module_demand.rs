//! Project already checked, acyclic imports onto the bindings an importer
//! observes. Keep module scopes (including package visibility) and every
//! registry contribution. Only plain globals are candidates for omission.
//! As in interface cutoff, names are compared by final segment across ALL
//! origins. The caller must check the actual lookup trace before publication.

use std::collections::BTreeSet;
use crate::{
    DeclRecord, Elaborator, ModuleDelta, ModuleDependencyIdentity, ModuleReplayError, Scope,
    module_delta::DeltaEvent, module_relocate::relocate_decl_record_parts,
};

fn plain_name(event: &DeltaEvent) -> Option<&str> {
    match event {
        DeltaEvent::Global { registration, .. } => Some(crate::names::last_segment(&registration.name)),
        _ => None,
    }
}

/// The scope and complete set of lookup keys of a registry-free module.
/// This is enough to skip decoding the delta if no key or position is needed.
pub struct DemandSummary {
    pub(crate) scope: Scope,
    pub(crate) names: Vec<String>,
}

impl DemandSummary {
    pub fn skip(&self, module: &str, wanted: &BTreeSet<String>, omitted: &mut BTreeSet<String>) -> Option<DemandSlice> {
        if self.scope.module != module || self.names.iter().any(|n| wanted.contains(n)) {
            return None;
        }
        omitted.extend(self.names.iter().cloned());
        Some(DemandSlice { scope: self.scope.clone(), records: vec![], base: 0 })
    }
}

/// A subset of an image in original commit order. Ranges always refer to
/// the original, unprojected image, never to the importing client's world.
pub struct DemandSlice {
    scope: Scope,
    records: Vec<DeclRecord>,
    base: usize,
}

impl ModuleDelta {
    pub fn demand_summary(&self) -> Option<DemandSummary> {
        let names = self.events.iter().map(|e| plain_name(e).map(str::to_owned)).collect::<Option<_>>()?;
        Some(DemandSummary { scope: self.scope.clone(), names })
    }

    /// Walk backwards so every chosen item's references are known by the
    /// time we reach its predecessors. Missing item boundaries (e.g. a file
    /// with forward references) conservatively make the file one group.
    pub fn demand_slice(
        &self, wanted: &BTreeSet<String>, mut needed: BTreeSet<usize>, omitted: &mut BTreeSet<String>,
    ) -> Option<DemandSlice> {
        let base = self.dependency_psi.bindings.len();
        let mut records = Vec::new();
        let mut group = |psi: std::ops::Range<usize>, events: std::ops::Range<usize>| {
            let events = self.events.get(events)?;
            let start = base + psi.start;
            let plain = !events.is_empty() && events.iter().all(|e| plain_name(e).is_some_and(|n| !wanted.contains(n)));
            if plain && needed.range(psi.clone()).next().is_none() {
                omitted.extend(events.iter().filter_map(plain_name).map(str::to_owned));
                return Some(());
            }
            let record = DeclRecord::capture(
                self.module.clone(), String::new(), String::new(), 0, start,
                self.extension.get(psi.clone())?.to_vec(), self.sealed_in(psi),
                vec![], events.to_vec(), vec![], vec![],
            );
            needed.extend(record.dep_positions.iter().filter_map(|p| p.checked_sub(base)));
            records.push(record);
            Some(())
        };
        if self.items.is_empty() {
            group(0..self.extension.len(), 0..self.events.len())?;
        } else {
            let mut end = (self.extension.len(), self.events.len());
            for item in self.items.iter().rev() {
                if (item.psi.end, item.events.end) != end {
                    return None;
                }
                group(item.psi.clone(), item.events.clone())?;
                end = (item.psi.start, item.events.start);
            }
            if end != (0, 0) {
                return None;
            }
        }
        records.reverse();
        Some(DemandSlice { scope: self.scope.clone(), records, base })
    }
}

impl DemandSlice {
    pub fn dependencies(&self) -> impl Iterator<Item = usize> + '_ {
        self.records.iter().flat_map(|r| r.dep_positions.iter().copied()).filter(|p| *p < self.base)
    }

    pub fn positions(&self) -> impl Iterator<Item = usize> + '_ {
        self.records.iter().flat_map(|r| {
            let start = r.base_psi_len - self.base;
            start..start + r.extension.len()
        })
    }

    /// Relocate one group at a time, then preflight and gate the resulting
    /// module as a unit. A sparse import is never a publishable module image.
    pub fn replay(
        self, world: &mut Elaborator, map: &mut dyn FnMut(usize) -> Option<usize>,
    ) -> Result<(), ModuleReplayError> {
        let mut scope = self.scope;
        for import in &mut scope.imports {
            // Keep aliases of everything present (including transitive
            // helpers). Missing names are covered by the lookup guard.
            import.exported.retain(|n| world.names.declares(&import.module, n));
        }
        let mut delta = ModuleDelta {
            module: scope.module.clone(), dependencies: ModuleDependencyIdentity::default(),
            dependency_psi: world.psi().clone(),
            extension: vec![], sealed: vec![], export_proofs: vec![], opened_dependencies: vec![],
            scope, events: vec![], items: vec![], warnings: vec![], scope_at_entry: None,
        };
        let new_base = delta.dependency_psi.bindings.len();
        for record in self.records {
            let offset = delta.extension.len();
            let moved = relocate_decl_record_parts(&record, new_base + offset, map)
                .map_err(|_| ModuleReplayError::DependencyIdentity)?;
            delta.extension.extend(moved.extension);
            delta.sealed.extend(moved.sealed.into_iter().map(|(i, proof)| (offset + i, proof)));
            delta.events.extend(moved.events);
        }
        world.replay_module_delta(&delta, delta.dependencies())
    }
}
