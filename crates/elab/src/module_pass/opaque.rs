//! A check-only continuation for edits to an ordinary theorem. The caller
//! keeps the complete previous result for publication. Never return a
//! partially populated Elaborator as the world of the checked module.

use super::*;
use crate::decl_record::DeclRecord;
use crate::demand::{DemandContext, ItemStatus};
use crate::demand_index::ItemId;
use crate::module_delta::{DeltaEvent, ModuleJournal};
use heather_kernel::rc::Rc;
use heather_kernel::term::GlobalBinding;

impl DeclRecord {
    /// The only effects allowed here are naming and registering one
    /// opaque theorem. In particular no instance, generated helper,
    /// evidence or computational replacement can escape the edit.
    fn ordinary_theorem(&self) -> bool {
        matches!(&self.extension[..], [GlobalBinding::Tm { body: None, .. }])
            && self.events.iter().all(|event| match event {
                DeltaEvent::Name { name, .. } => name == &self.item_name,
                DeltaEvent::Global { registration, abs, is_axiom, .. } =>
                    !is_axiom && *abs as usize == self.base_psi_len
                        && registration.name == self.item_name && registration.surface.is_theorem(),
                _ => false,
            })
            && self.events.iter().filter(|e| matches!(e, DeltaEvent::Global { .. })).count() == 1
    }

    /// Only a previous complete, successful check can supply this witness.
    /// A later item that inspected the proof needs the normal opening check.
    pub fn can_retain_suffix(&self, suffix: &[DeclRecord]) -> bool {
        self.ordinary_theorem() && suffix.iter().all(|rec|
            rec.opened_deps.iter().all(|(pos, _)| *pos != self.base_psi_len))
    }

    fn same_interface(&self, other: &DeclRecord) -> bool {
        self.ordinary_theorem() && self.module == other.module && self.item_name == other.item_name
            && self.base_psi_len == other.base_psi_len && self.extension == other.extension
            && self.imports == other.imports && self.events.len() == other.events.len()
            && self.events.iter().zip(&other.events).all(|(a, b)| match (a, b) {
                (DeltaEvent::Name { kind: k, vis: v, .. }, DeltaEvent::Name { kind, vis, .. }) =>
                    k == kind && v == vis,
                (DeltaEvent::Global { registration: a, .. }, DeltaEvent::Global { registration: b, .. }) =>
                    a.key == b.key && a.member_base == b.member_base && a.vis == b.vis
                        && crate::module_image::encode_interface_signature(&a.params, None)
                            == crate::module_image::encode_interface_signature(&b.params, None),
                _ => false,
            })
    }
}

impl ProofPrefix {
    /// Read the binding identities at the checkpoint for dependency hashing.
    pub fn prefix_elaborator(&self) -> Elaborator { self.state.world.elaborator() }

    /// The old AST supplies both delimiters. Restrict the fast path to
    /// simple applications, excluding comments, new paths, nested blocks
    /// and syntax that could change lowering elsewhere in the file.
    fn body_edit(&self, target: usize, src: &str) -> Option<(ItemId, &Decl, usize)> {
        let &(id, Attempt::Edited) = self.state.remaining.first()? else { return None };
        if id.module_idx != target || self.prepared.plans[target].in_group.contains_key(&id.item_idx) {
            return None;
        }
        let old = &self.sources[target].1;
        let Item::Decl(d) = &self.prepared.files[target].items[id.item_idx] else { return None };
        let span = d.body.span;
        let end = src.len().checked_sub(old.len().checked_sub(span.end)?)?;
        if d.kind != heather_syntax::DeclKind::Theorem || d.is_csimp || d.is_evidence
            || d.is_meta || d.elaborates.is_some() || d.decreases.is_some() || d.span.end != span.end
            || old.get(..span.start)? != src.get(..span.start)? || old.get(span.end..)? != src.get(end..)?
        {
            return None;
        }
        for block in [old.get(span.start..span.end)?, src.get(span.start..end)?] {
            let inner = block.strip_prefix('{')?.strip_suffix('}')?;
            if !inner.bytes().all(|c| c.is_ascii_alphanumeric() || c.is_ascii_whitespace()
                || matches!(c, b'_' | b'(' | b')' | b',')) {
                return None;
            }
        }
        Some((id, d, end))
    }

    fn replacement(&self, target: usize, src: &str) -> Option<(ItemId, Item)> {
        let (id, d, end) = self.body_edit(target, src)?;
        let span = d.body.span;
        // Parse a whole declaration at its true byte offset. Retain the
        // original header, including binders inherited from sections.
        let mut text = " ".repeat(d.span.start);
        text.push_str(src.get(d.span.start..end)?);
        let mut file = parse_file(&text).ok()?;
        if file.items.len() != 1 { return None; }
        let Item::Decl(next) = file.items.pop()? else { return None };
        if next.name != d.name || next.kind != d.kind || next.body.span.start != span.start
            || next.body.span.end != end || next.span.end != end
        {
            return None;
        }
        let mut decl = d.clone();
        decl.body = next.body;
        decl.span.end = end;
        Some((id, Item::Decl(decl)))
    }

    pub fn is_local_body_edit(&self, target: usize, src: &str) -> bool {
        self.body_edit(target, src).is_some()
    }

    /// Attribute a diagnostic to the declaration parsed for this check.
    /// A span in an inherited binder or another item needs the usual
    /// full-file attribution.
    pub fn local_error_declaration(&self, target: usize, src: &str, pos: usize) -> Option<String> {
        let (_, decl, end) = self.body_edit(target, src)?;
        (decl.span.start <= pos && pos < end).then(|| decl.name.clone())
    }

    /// Reuse the regular item driver, with an inline gate and an isolated
    /// attempt. Any new demand, changed grouping or different interface
    /// returns control to the complete pass. An error from this item
    /// with no outstanding demand is already the serial diagnostic.
    pub fn recheck_opaque(
        &mut self, initial: &Elaborator, modules: &[(&str, &str, LintProfile)],
        target: usize, previous: &DeclRecord,
    ) -> Option<R<DeclRecord>> {
        if !self.same_inputs(initial, modules, target) { return None; }
        let (id, item) = self.replacement(target, modules[target].1)?;
        let prep = &mut self.prepared;
        let old = std::mem::replace(&mut prep.files[target].items[id.item_idx], item);
        let mark = stats::rows_mark();
        let result = self.check_one(initial, modules, id)
            .filter(|result| result.as_ref().map_or(true, |rec| rec.same_interface(previous)));
        self.prepared.files[target].items[id.item_idx] = old;
        if result.is_none() { stats::truncate_rows(mark); }
        result
    }

    fn check_one(
        &self, initial: &Elaborator, modules: &[(&str, &str, LintProfile)], id: ItemId,
    ) -> Option<R<DeclRecord>> {
        let target = id.module_idx;
        let prep = &self.prepared;
        if !self.same_plan(initial, target, &prep.files[target]) { return None; }
        // An isolated proof edit bypasses the module pass on a reused worker.
        crate::counterexample::reset_budget();
        let mut elab = initial.fork_over(&self.state.world);
        elab.set_theorem_workers(1);
        elab.set_kernel_workers(1);
        let ctx = DemandContext::resume(self.state.index.clone(), self.state.statuses.clone());
        elab.pass.demand = Some(Rc::clone(&ctx));
        *elab.pass.module_journal.borrow_mut() = Some(ModuleJournal::new(elab.psi.bindings.len(), 0));
        let sources = modules.iter().map(|&(_, src, profile)| lint::Source::new(src, profile)).collect::<Vec<_>>();
        let mut records = Vec::new();
        let mut warnings = vec![Vec::new(); modules.len()];
        let mut usage = vec![crate::import_usage::ImportUsage::default(); modules.len()];
        let checked = ModulePassMut(&mut elab).elab_item_demand_multi(
            id, Attempt::Isolated, None, &prep.canon_names, &prep.files, modules, &prep.scopes, &prep.plans,
            &prep.container_decls_per_mod, &sources, &prep.reexporters_of, &ctx, &mut None, true,
            &mut records, &mut 0, &mut 0, &mut warnings, &mut usage, &mut Vec::new(), &mut None,
            None, &mut false,
        );
        if let Err((failed, error)) = checked {
            return (failed == target).then_some(Err(error));
        }
        if ctx.status(id) != ItemStatus::Committed || elab.join_kernel_gate().is_some() || records.len() != 1 {
            return None;
        }
        records.pop().map(Ok)
    }
}
