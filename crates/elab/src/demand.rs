//! Demand-driven elaboration state machine (`docs/language/package-order-independence-design.md`
//! §4, §5, §7, §9 Stage 1b).
//!
//! Elaboration helpers (`NameLookup`, `Resolution`, `Operators`, `Registered`)
//! hold `&Elaborator`, while committing a declaration requires `&mut Elaborator`.
//! Rather than wrapping `CommittedWorld` in interior mutability, `&self` lookup
//! hooks record an unfulfilled [`DemandNeed`] on [`DemandContext`] (stored on
//! `ModulePass::demand`). The top-level item driver — which holds `&mut
//! Elaborator` — rolls back the tentative attempt via `SessionCheckpoint`,
//! elaborates the demanded item(s) into `CommittedWorld`, and retries.
//!
//! Because `DemandContext::pending` is never cleared by `Elaborator::probe`,
//! a speculative probe can never silently fall back over an unelaborated
//! forward declaration or registry entry: if `pending` is set when an item
//! returns (even on `Ok`), the driver rolls back, fulfills the demand, and
//! retries. On already-ordered files, no `DemandNeed` ever fires (0 restarts).

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::Arc;

use heather_kernel::rc::Rc;
use heather_syntax::ast::{File, OpFixity};
use heather_syntax::Span;

use crate::demand_index::{DemandIndex, HeadKey, ItemId, LookupOutcome, SymbolKind};
use crate::diagnostics::ElabError;

/// Lifecycle state of one AST item in the demand driver.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ItemStatus {
    Unvisited,
    /// Currently on the demand stack at frame depth `usize`.
    Active(usize),
    Committed,
    Poisoned,
}

/// What the current item needs before it can be retried.
#[derive(Clone, Debug)]
pub(crate) enum DemandNeed {
    /// One or more `Unvisited` items to elaborate before retrying the caller.
    Items(Vec<ItemId>),
    /// A lookup reached an `Active` item strictly below the top of the demand
    /// stack: a true dependency cycle.
    Cycle { target: ItemId, span: Span },
}

/// Shared demand state installed on `ModulePass::demand` while the demand
/// driver runs over one file (Stage 1b) or a cyclic multi-file SCC (Stage 1c).
pub(crate) struct DemandContext {
    pub(crate) index: Arc<DemandIndex>,
    /// Only modules reached by record lookup or capture need an encoding.
    /// Registered scopes and the demand index stay fixed for this pass.
    pub(crate) fingerprints: RefCell<HashMap<usize, crate::decl_record::ModuleFingerprint>>,
    statuses: RefCell<Vec<Vec<ItemStatus>>>,
    /// Active demand frames: `(member_items, display_label, span)`.
    stack: RefCell<Vec<(Vec<ItemId>, String, Span)>>,
    pending: RefCell<Option<DemandNeed>>,
    /// Catch-all `Item::Generate` candidates recorded by `name_miss` during
    /// the current item attempt. Kept separate from targeted `pending` so
    /// speculative fallbacks (`elab_condition` trying `decide_bit<b1>()` on a
    /// `Bool` local, `type_subject` probing `elab_infer` on a builtin type,
    /// `probe`, etc.) never abort via `has_pending()` and never roll back an
    /// item that succeeded (`Ok`). Only promoted to a demand by
    /// [`Self::take_pending_after`] when the item actually failed (`Err`) with
    /// no targeted `pending`.
    pending_generators: RefCell<Vec<ItemId>>,
    /// Non-zero while speculative non-mandatory lookups (e.g. receiver
    /// class-dispatch ambiguity checks when a direct member reading already
    /// exists) should read only already-committed items without triggering
    /// new demands.
    paused: Cell<usize>,
}

/// RAII guard returned by [`DemandContext::pause`].
pub(crate) struct DemandPause<'a>(&'a DemandContext);

impl Drop for DemandPause<'_> {
    fn drop(&mut self) {
        self.0.paused.set(self.0.paused.get().saturating_sub(1));
    }
}

impl DemandContext {
    /// Temporarily suppress recording new demands while probing optional
    /// candidates. Restored automatically when the returned guard drops.
    pub(crate) fn pause(&self) -> DemandPause<'_> {
        self.paused.set(self.paused.get() + 1);
        DemandPause(self)
    }

    pub(crate) fn is_paused(&self) -> bool {
        self.paused.get() > 0
    }

    /// Construct a demand context for a single module file (`Stage 1b`),
    /// seeded with already-committed external class inheritance edges.
    pub(crate) fn for_file_with_extends(
        module: &str,
        file: &File,
        external_extends: &[(String, String)],
    ) -> Rc<Self> {
        let mut index = DemandIndex::build_for_file(module, file);
        index.seed_external_class_extends(external_extends);
        let statuses = vec![vec![ItemStatus::Unvisited; file.items.len()]];
        Rc::new(Self {
            index: Arc::new(index),
            fingerprints: RefCell::default(),
            statuses: RefCell::new(statuses),
            stack: RefCell::new(Vec::new()),
            pending: RefCell::new(None),
            pending_generators: RefCell::new(Vec::new()),
            paused: Cell::new(0),
        })
    }

    /// Construct a demand context for a multi-file cyclic SCC (`Stage 1c`).
    pub(crate) fn for_modules(index: DemandIndex, item_counts: &[usize]) -> Rc<Self> {
        let statuses = item_counts
            .iter()
            .map(|&n| vec![ItemStatus::Unvisited; n])
            .collect();
        Self::resume(Arc::new(index), statuses)
    }

    pub(crate) fn resume(index: Arc<DemandIndex>, statuses: Vec<Vec<ItemStatus>>) -> Rc<Self> {
        Rc::new(Self {
            index,
            fingerprints: RefCell::default(),
            statuses: RefCell::new(statuses),
            stack: RefCell::new(Vec::new()),
            pending: RefCell::new(None),
            pending_generators: RefCell::new(Vec::new()),
            paused: Cell::new(0),
        })
    }

    /// Snapshot the current item lifecycle statuses for a parallel leaf
    /// theorem worker.
    pub(crate) fn statuses_snapshot(&self) -> Vec<Vec<ItemStatus>> {
        self.statuses.borrow().clone()
    }

    /// Build a worker-local [`DemandContext`] over a shared `Arc<DemandIndex>`
    /// and a status snapshot so any forward reference inside a deferred
    /// theorem body triggers `has_pending()` cleanly.
    pub(crate) fn from_snapshot(
        index: Arc<DemandIndex>,
        statuses: Vec<Vec<ItemStatus>>,
        active_id: ItemId,
        label: String,
        span: Span,
    ) -> Rc<Self> {
        let ctx = Self::resume(index, statuses);
        ctx.push_active(&[active_id], label, span);
        ctx
    }

    /// Non-mutating check: whether `name` in `active_module` resolves to an
    /// `Unvisited` static item (or lazy hook) in this demand context.
    pub(crate) fn name_is_unvisited(&self, active_module: &str, name: &str) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        for include_tactics in [false, true] {
            match self.lookup_in_index(in_mod, name, include_tactics) {
                LookupOutcome::Found(entry) => {
                    if self.status(entry.origin.item) == ItemStatus::Unvisited {
                        return true;
                    }
                }
                LookupOutcome::Ambiguous(entries) => {
                    if entries
                        .iter()
                        .any(|e| self.status(e.origin.item) == ItemStatus::Unvisited)
                    {
                        return true;
                    }
                }
                LookupOutcome::NeedsPrefixed(ids) => {
                    if ids
                        .iter()
                        .any(|&id| self.status(id) == ItemStatus::Unvisited)
                    {
                        return true;
                    }
                }
                LookupOutcome::NeedsGenerators(mods) => {
                    if mods.iter().any(|&m| {
                        self.index.modules[m]
                            .generators
                            .iter()
                            .any(|&id| self.status(id) == ItemStatus::Unvisited)
                    }) {
                        return true;
                    }
                }
                LookupOutcome::NotFound => {}
            }
        }
        false
    }

    pub(crate) fn status(&self, id: ItemId) -> ItemStatus {
        self.statuses.borrow()[id.module_idx][id.item_idx]
    }

    pub(crate) fn has_pending(&self) -> bool {
        self.pending.borrow().is_some()
    }

    pub(crate) fn has_pending_generators(&self) -> bool {
        !self.pending_generators.borrow().is_empty()
    }

    pub(crate) fn take_pending(&self) -> Option<DemandNeed> {
        self.pending_generators.borrow_mut().clear();
        self.pending.borrow_mut().take()
    }

    /// Take any pending demand after an item elaboration attempt finishes.
    ///
    /// Targeted demands (`pending`) always take effect (even when
    /// `item_failed` is `false`, so a speculative probe can never silently
    /// fall back over an unelaborated forward declaration or registry entry).
    /// Catch-all `Item::Generate` hooks (`pending_generators`) only fire when
    /// the item actually failed (`item_failed == true`); if the item
    /// succeeded, any transient `name_miss` inside a speculative probe or
    /// fallback recovered and must not trigger unrelated `generate` items.
    pub(crate) fn take_pending_after(&self, item_failed: bool) -> Option<DemandNeed> {
        let gens = std::mem::take(&mut *self.pending_generators.borrow_mut());
        if let Some(need) = self.pending.borrow_mut().take() {
            return Some(need);
        }
        if item_failed {
            let unvisited: Vec<ItemId> = gens
                .into_iter()
                .filter(|&id| self.status(id) == ItemStatus::Unvisited)
                .collect();
            if !unvisited.is_empty() {
                return Some(DemandNeed::Items(unvisited));
            }
        }
        None
    }

    /// Push a demand frame covering `items` (a singleton or mutual group).
    pub(crate) fn push_active(&self, items: &[ItemId], label: String, span: Span) -> usize {
        let mut stack = self.stack.borrow_mut();
        let depth = stack.len();
        stack.push((items.to_vec(), label, span));
        let mut statuses = self.statuses.borrow_mut();
        for &id in items {
            statuses[id.module_idx][id.item_idx] = ItemStatus::Active(depth);
        }
        depth
    }

    /// Pop the top demand frame and set all of its items to `final_status`.
    pub(crate) fn pop_active(&self, items: &[ItemId], final_status: ItemStatus) {
        let mut stack = self.stack.borrow_mut();
        let popped = stack.pop();
        debug_assert!(popped.is_some());
        let mut statuses = self.statuses.borrow_mut();
        for &id in items {
            statuses[id.module_idx][id.item_idx] = final_status;
        }
    }

    /// Mark an already-handled item (e.g. `Item::Import` or replayed slice)
    /// as committed directly.
    pub(crate) fn mark_committed(&self, items: &[ItemId]) {
        let mut statuses = self.statuses.borrow_mut();
        for &id in items {
            statuses[id.module_idx][id.item_idx] = ItemStatus::Committed;
        }
    }

    /// Format a clear cycle diagnostic naming every item in the active demand
    /// stack from `target` back to `target`.
    pub(crate) fn format_cycle(&self, target: ItemId, fallback_span: Span) -> ElabError {
        let stack = self.stack.borrow();
        let start = stack
            .iter()
            .position(|(ids, _, _)| ids.contains(&target))
            .unwrap_or(0);
        let mut chain: Vec<String> = stack[start..]
            .iter()
            .map(|(_, label, _)| format!("`{label}`"))
            .collect();
        if let Some((_, first_label, _)) = stack.get(start) {
            chain.push(format!("`{first_label}`"));
        }
        let span = stack
            .last()
            .map(|(_, _, sp)| *sp)
            .unwrap_or(fallback_span);
        ElabError::Elab {
            msg: format!(
                "cyclic dependency between declarations: {} \
                 (recursive functions that call each other need a `decreases` measure \
                 or mutual structural recursion)",
                chain.join(" -> ")
            ),
            span,
        }
    }

    /// Record a demand for `id` if it is `Unvisited` or forms a cycle with an
    /// outer `Active` frame. Returns `true` if a demand was recorded.
    fn require_item(&self, id: ItemId, span: Span) -> bool {
        if self.is_paused() {
            return false;
        }
        if self.pending.borrow().is_some() {
            return true;
        }
        match self.status(id) {
            ItemStatus::Committed | ItemStatus::Poisoned => false,
            ItemStatus::Unvisited => {
                *self.pending.borrow_mut() = Some(DemandNeed::Items(vec![id]));
                true
            }
            ItemStatus::Active(depth) => {
                let current_depth = self.stack.borrow().len().saturating_sub(1);
                if depth < current_depth {
                    *self.pending.borrow_mut() = Some(DemandNeed::Cycle { target: id, span });
                    true
                } else {
                    // Self-reference or sibling inside the current mutual group.
                    false
                }
            }
        }
    }

    /// Record a demand for any `Unvisited` items in `ids` (ignoring `Active`,
    /// `Committed`, and `Poisoned` — appropriate for ambient registry buckets
    /// where an active instance/evidence rule may query its own class).
    fn require_unvisited(&self, ids: Vec<ItemId>) -> bool {
        if self.is_paused() {
            return false;
        }
        if self.pending.borrow().is_some() {
            return true;
        }
        let unvisited: Vec<ItemId> = ids
            .into_iter()
            .filter(|&id| self.status(id) == ItemStatus::Unvisited)
            .collect();
        if unvisited.is_empty() {
            false
        } else {
            *self.pending.borrow_mut() = Some(DemandNeed::Items(unvisited));
            true
        }
    }

    /// Check whether resolving `name` in `active_module` (restricted to `kinds`
    /// when non-empty) hits a **static** unvisited declaration (or cycle).
    /// Called *before* consulting `self.names` so a local declaration written
    /// later in the file still takes precedence over an unlisted import of the
    /// same name, while kind-restricted probes (e.g. `lookup_inductive(name)`
    /// on a function call) do not falsely demand unrelated symbol kinds.
    pub(crate) fn check_static_name(
        &self,
        active_module: &str,
        name: &str,
        kinds: &[crate::names::NameKind],
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let zero = Span { start: 0, end: 0 };
        let outcome = self.lookup_in_index_kinds(in_mod, name, kinds, include_tactics);
        let matches_kinds = |sk: crate::demand_index::SymbolKind| -> bool {
            crate::demand_index::symbol_kind_matches(sk, kinds)
        };
        match outcome {
            LookupOutcome::Found(entry) => {
                if !matches_kinds(entry.origin.kind) {
                    return false;
                }
                self.require_item(entry.origin.item, zero)
            }
            LookupOutcome::Ambiguous(entries) => {
                let mut unvisited = Vec::new();
                for e in entries {
                    if matches_kinds(e.origin.kind)
                        && self.status(e.origin.item) == ItemStatus::Unvisited
                    {
                        unvisited.push(e.origin.item);
                    }
                }
                self.require_unvisited(unvisited)
            }
            LookupOutcome::NeedsPrefixed(_)
            | LookupOutcome::NeedsGenerators(_)
            | LookupOutcome::NotFound => false,
        }
    }

    /// Check whether a name that missed both static symbols and `self.names`
    /// matches a targeted lazy `Prefixed` / `PrefixedRecord` hook (`f::*` /
    /// `T::*`). Called on `NotFound` when the name is absent under `ANY_KIND`;
    /// never fires catch-all `Item::Generate` hooks on speculative probes.
    pub(crate) fn check_prefixed_name(
        &self,
        active_module: &str,
        name: &str,
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        match self.lookup_in_index(in_mod, name, include_tactics) {
            LookupOutcome::NeedsPrefixed(ids) => self.require_unvisited(ids),
            LookupOutcome::Found(_)
            | LookupOutcome::Ambiguous(_)
            | LookupOutcome::NeedsGenerators(_)
            | LookupOutcome::NotFound => false,
        }
    }

    /// Record candidate `Item::Generate` hooks in scope for a name that missed
    /// resolution (`name_miss`). Candidates are buffered in
    /// `pending_generators` rather than `pending` so speculative probes and
    /// recoverable fallbacks (e.g. `elab_condition` trying `decide_bit<b>()`
    /// on a `Bool` local, or `type_subject` probing `elab_infer` on `Nat`)
    /// never roll back a succeeding item or trip `has_pending()` early; they
    /// are promoted by [`Self::take_pending_after`] only when the item itself
    /// fails (`Err`) with no targeted demand.
    pub(crate) fn check_generators(
        &self,
        active_module: &str,
        name: &str,
        include_tactics: bool,
    ) -> bool {
        if self.is_paused() {
            return false;
        }
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        match self.lookup_in_index(in_mod, name, include_tactics) {
            LookupOutcome::NeedsGenerators(mods) => {
                let mut gens = self.pending_generators.borrow_mut();
                let mut added = false;
                for m in mods {
                    for &id in &self.index.modules[m].generators {
                        if self.status(id) == ItemStatus::Unvisited && !gens.contains(&id) {
                            gens.push(id);
                            added = true;
                        }
                    }
                }
                added
            }
            LookupOutcome::Found(_)
            | LookupOutcome::Ambiguous(_)
            | LookupOutcome::NeedsPrefixed(_)
            | LookupOutcome::NotFound => false,
        }
    }

    /// Record the `Item::Generate` hooks in scope after an instance search
    /// that no `instance` item answered. A generator may declare the instance
    /// (`generate decidable_eq(T);`), and its syntax does not say which, so the
    /// index keys none to it. Buffered as a name miss's are
    /// ([`Self::check_generators`]): they run only if the item then fails
    /// (issues/instance-demand-misses-generated-instance.md).
    pub(crate) fn check_instance_generators(&self, active_module: &str, include_tactics: bool) -> bool {
        if self.is_paused() {
            return false;
        }
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let mut gens = self.pending_generators.borrow_mut();
        let mut added = false;
        for (m, module) in self.index.modules.iter().enumerate() {
            if module.generators.is_empty() || !(m == in_mod || self.index.closure_contains(in_mod, m, include_tactics)) {
                continue;
            }
            for &id in &module.generators {
                if self.status(id) == ItemStatus::Unvisited && !gens.contains(&id) {
                    gens.push(id);
                    added = true;
                }
            }
        }
        added
    }

    fn lookup_in_index(
        &self,
        in_mod: usize,
        name: &str,
        include_tactics: bool,
    ) -> LookupOutcome {
        self.lookup_in_index_kinds(in_mod, name, &[], include_tactics)
    }

    fn lookup_in_index_kinds(
        &self,
        in_mod: usize,
        name: &str,
        kinds: &[crate::names::NameKind],
        include_tactics: bool,
    ) -> LookupOutcome {
        let bare = self.index.resolve_bare_in_mode_kinds(in_mod, name, kinds, include_tactics);
        if !matches!(bare, LookupOutcome::NotFound | LookupOutcome::NeedsGenerators(_))
            || !name.contains("::")
        {
            return bare;
        }
        // Try module-qualified splits longest module prefix first so both
        // `pkg::sub::foo` (`pkg/sub` + `foo`) and `a::T::m` (`a` + `T::m`) work.
        let mut split_at = name.len();
        while let Some(pos) = name[..split_at].rfind("::") {
            let qual = &name[..pos];
            let sym = &name[pos + 2..];
            let res = self.index.resolve_qualified_in_mode(in_mod, qual, sym, include_tactics);
            if !matches!(res, LookupOutcome::NotFound) {
                return res;
            }
            split_at = pos;
        }
        // Type-qualified constructor (`Option::None`) or closure/facade member
        // (`List::map`): if the type prefix resolves to an unvisited inductive,
        // demand the inductive; otherwise check closure-visible `T::m` members.
        if let Some((ty_name, _)) = name.split_once("::") {
            if let LookupOutcome::Found(entry) =
                self.index.resolve_bare_in_mode(in_mod, ty_name, include_tactics)
                && entry.origin.kind == SymbolKind::Inductive
                && self.status(entry.origin.item) == ItemStatus::Unvisited
            {
                return LookupOutcome::Found(entry);
            }
            let closure_member = self.index.resolve_closure_member(in_mod, name, include_tactics);
            if !matches!(closure_member, LookupOutcome::NotFound) {
                return closure_member;
            }
        }
        bare
    }

    /// A cached key names the defining module, never a re-export or a
    /// generator to probe. Looking it up must not set a pending demand
    /// or diagnose a cycle on the speculative path.
    pub(crate) fn replay_target(&self, from: usize, key: &str) -> Option<ItemId> {
        let (module, name) = key.split_once("::")?;
        let &target = self.index.by_name.get(module)?;
        if !self.index.closure_contains(from, target, true) {
            return None;
        }
        let entry = self.index.modules[target].local.get(name)?;
        let id = entry.origin.item;
        (self.status(id) == ItemStatus::Unvisited
            && crate::names::vis_allows(entry.vis, module, &self.index.modules[from].name))
            .then_some(id)
    }

    /// A replayed signature can carry a record's literal tag without a
    /// reference to any of its generated globals. On a missing tag only,
    /// recover the defining item from the same closure as ordinary lookup.
    pub(crate) fn check_record_tag(&self, active_module: &str, tag: u32, include_tactics: bool) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&from) = self.index.by_name.get(active_module) else {
            return false;
        };
        for module in &self.index.modules {
            if !self.index.closure_contains(from, module.idx, include_tactics) {
                continue;
            }
            for entry in module.local.values() {
                if matches!(entry.origin.kind, SymbolKind::Inductive | SymbolKind::Class | SymbolKind::PrefixedRecord)
                    && crate::types::declaration_tag(&module.name, &entry.name) == tag
                    && crate::names::vis_allows(entry.vis, &module.name, active_module)
                    && self.status(entry.origin.item) == ItemStatus::Unvisited
                {
                    return self.require_item(entry.origin.item, Span { start: 0, end: 0 });
                }
            }
        }
        false
    }

    /// Demand a canonical `module::name` key (such as `algebra::Numeral` or
    /// `char::CharLiteral`) when its declaring module is in `active_module`'s
    /// transitive import closure.
    pub(crate) fn check_closure_key(
        &self,
        active_module: &str,
        key: &str,
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some((mod_name, item_name)) = key.split_once("::") else {
            return false;
        };
        self.check_closure_items(active_module, mod_name, &[item_name], include_tactics)
    }

    /// A host operation can require several exports from the same module.
    /// Schedule them together so it need not restart once per missing name.
    pub(crate) fn check_closure_items(
        &self,
        active_module: &str,
        mod_name: &str,
        item_names: &[&str],
        include_tactics: bool,
    ) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let Some(&target_mod) = self.index.by_name.get(mod_name) else {
            return false;
        };
        if !self.index.closure_contains(in_mod, target_mod, include_tactics) {
            return false;
        }
        let exports = &self.index.modules[target_mod].exported;
        let span = Span { start: 0, end: 0 };
        if let [name] = item_names {
            return exports.get(*name).is_some_and(|entry| self.require_item(entry.origin.item, span));
        }
        let mut ids = Vec::new();
        for &name in item_names {
            let Some(entry) = exports.get(name) else { continue };
            let id = entry.origin.item;
            match self.status(id) {
                ItemStatus::Active(_) if self.require_item(id, span) => return true,
                ItemStatus::Unvisited => ids.push(id),
                _ => {}
            }
        }
        self.require_unvisited(ids)
    }

    /// True if any module in `active_module`'s closure declares a member
    /// `T::base` (so `member_head` should not short-circuit on unelaborated
    /// forward-declared methods).
    pub(crate) fn has_member_base(
        &self,
        active_module: &str,
        base: &str,
        include_tactics: bool,
    ) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        self.index.has_member_base_in_mode(in_mod, base, include_tactics)
    }

    /// Non-demanding check: true if any module in `active_module`'s closure
    /// declares a `designation` for `(fixity, symbol)`.
    pub(crate) fn has_designation_for(
        &self,
        active_module: &str,
        fixity: OpFixity,
        symbol: &str,
        include_tactics: bool,
    ) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        self.index
            .has_designation_for_in_mode(in_mod, fixity, symbol, include_tactics)
    }

    /// Check whether operator resolution for `(fixity, symbol)` at optional
    /// concrete carrier/class leaf `carrier` in `active_module` has
    /// unelaborated `designation` items in scope. When `carrier` is `Some(c)`,
    /// only designations targeting `c` (or wildcard) are demanded, avoiding
    /// false cycles when `T::op` uses `op` on a different already-defined carrier.
    pub(crate) fn check_designations(
        &self,
        active_module: &str,
        fixity: OpFixity,
        symbol: &str,
        carrier: Option<&str>,
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = match carrier {
            Some(c) => self.index.designation_candidates_in_mode(
                in_mod,
                fixity,
                symbol,
                Some(c),
                include_tactics,
            ),
            None => self.index.designations_for_symbol_in_mode(
                in_mod,
                fixity,
                symbol,
                include_tactics,
            ),
        };
        self.require_unvisited(ids)
    }

    /// Check whether instance resolution for `class_leaf` at `carrier` in
    /// `active_module` has unelaborated candidate `instance` items in scope.
    pub(crate) fn check_instances(
        &self,
        active_module: &str,
        class_leaf: &str,
        carrier: Option<&str>,
        include_tactics: bool,
    ) -> bool {
        self.check_instances_at(active_module, class_leaf, carrier, &[], include_tactics)
    }

    /// When assembling a child we know which operation its parent uses.
    /// Demanding a different operation can create a spurious dependency back
    /// to the child. Ordinary searches leave `indices` empty.
    pub(crate) fn check_instances_at(
        &self,
        active_module: &str,
        class_leaf: &str,
        carrier: Option<&str>,
        indices: &[HeadKey],
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let mut direct = self
            .index
            .instance_candidates_in_mode(in_mod, class_leaf, carrier, include_tactics);
        if !indices.is_empty() {
            // Scoped installations lack a syntactic instance head. Keep them
            // and let the ordinary resolver decide, as for unknown binders.
            direct.retain(|id| self.index.registries.instance_indices.get(id).is_none_or(|candidate| {
                candidate.len() == indices.len() && candidate.iter().zip(indices).all(|(a, b)| {
                    a == b || matches!(a, HeadKey::Wildcard) || matches!(b, HeadKey::Wildcard)
                })
            }));
        }
        if self.require_unvisited(direct) {
            return true;
        }
        // Fallback: transitive subclass instances (e.g. `instance CommSemiring<Nat>`
        // synthesizing `MonoidRel<Nat>`). Never demand a subclass of any `instance`
        // currently on the active demand stack, and never defer an active `instance`
        // to a same-module sibling subclass declared at or after it (e.g.
        // `CommMonoid<Int>` at line 1553 must not defer to `Group<Int>` at line 1569).
        let active_instances: Vec<(ItemId, String)> = {
            let stack = self.stack.borrow();
            stack
                .iter()
                .flat_map(|(ids, _, _)| ids.iter())
                .filter_map(|&id| {
                    self.index
                        .registries
                        .instance_class
                        .get(&id)
                        .map(|cls| (id, cls.clone()))
                })
                .collect()
        };
        let sub_ids: Vec<ItemId> = self
            .index
            .subclass_instance_candidates_in_mode(in_mod, class_leaf, carrier, include_tactics)
            .into_iter()
            .filter(|&id| {
                let Some(cand_class) = self.index.registries.instance_class.get(&id) else {
                    return true;
                };
                !active_instances.iter().any(|(act_id, act_class)| {
                    self.index.is_same_or_subclass(cand_class, act_class)
                        || (id.module_idx == act_id.module_idx && id.item_idx >= act_id.item_idx)
                })
            })
            .collect();
        self.require_unvisited(sub_ids)
    }

    /// Check whether evidence search for `pred_leaf` in `active_module` has
    /// unelaborated `evidence theorem` items in scope.
    pub(crate) fn check_evidence(
        &self,
        active_module: &str,
        pred_leaf: Option<&str>,
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self
            .index
            .evidence_candidates_in_mode(in_mod, pred_leaf, include_tactics);
        self.require_unvisited(ids)
    }

    /// Check whether `registered(T)` in `active_module` has unelaborated
    /// `register def` items in scope.
    pub(crate) fn check_registered(
        &self,
        active_module: &str,
        ty_leaf: Option<&str>,
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self
            .index
            .registered_candidates_in_mode(in_mod, ty_leaf, include_tactics);
        self.require_unvisited(ids)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_syntax::parse_file;

    #[test]
    fn check_generators_buffers_until_item_fails() {
        let src = r#"
fn helper() -> Nat { 0 }
fn target() -> Nat { 1 }
generate make_extra();
"#;
        let file = parse_file(src).expect("parse");
        let ctx = DemandContext::for_file_with_extends("m", &file, &[]);

        // Speculative `name_miss` on an unknown local name records generator
        // candidates without tripping `has_pending()`.
        assert!(ctx.check_generators("m", "b1", false));
        assert!(!ctx.has_pending());
        assert!(ctx.has_pending_generators());

        // When the item succeeds (`item_failed = false`), buffered generators
        // are discarded and must not roll back the item.
        assert!(ctx.take_pending_after(false).is_none());
        assert!(!ctx.has_pending_generators());

        // When the item genuinely fails (`item_failed = true`), buffered
        // unvisited generators are promoted into a demand.
        assert!(ctx.check_generators("m", "generated_sym", false));
        match ctx.take_pending_after(true) {
            Some(DemandNeed::Items(ids)) => {
                assert_eq!(ids, vec![ItemId { module_idx: 0, item_idx: 2 }]);
            }
            other => panic!("expected generator demand on item failure, got {other:?}"),
        }

        // An instance search that found no `instance` item buffers them too:
        // `generate decidable_eq(T);` declares one the index cannot key.
        assert!(!ctx.check_instances("m", "DecEq", Some("T"), false));
        assert!(ctx.check_instance_generators("m", false));
        assert!(!ctx.has_pending());
        assert!(ctx.take_pending_after(false).is_none());
        assert!(ctx.check_instance_generators("m", false));
        match ctx.take_pending_after(true) {
            Some(DemandNeed::Items(ids)) => {
                assert_eq!(ids, vec![ItemId { module_idx: 0, item_idx: 2 }]);
            }
            other => panic!("expected generator demand after an instance miss, got {other:?}"),
        }

        // Targeted demands take precedence over buffered generators.
        assert!(ctx.check_generators("m", "b1", false));
        assert!(ctx.check_static_name("m", "target", &[], false));
        assert!(ctx.has_pending());
        match ctx.take_pending_after(true) {
            Some(DemandNeed::Items(ids)) => {
                assert_eq!(ids, vec![ItemId { module_idx: 0, item_idx: 1 }]);
            }
            other => panic!("expected targeted demand for `target`, got {other:?}"),
        }
        assert!(!ctx.has_pending_generators());
    }

    #[test]
    fn lookup_in_index_finds_qualified_inductive_and_prefix_despite_generators() {
        let src = r#"
fn user() -> Nat { 0 }
inductive MyOpt { MyNone, MySome(n: Nat) }
owned fn conc(x: Nat) -> Nat { x }
generate prove_it(conc::program);
"#;
        let file = parse_file(src).expect("parse");
        let ctx = DemandContext::for_file_with_extends("m", &file, &[]);

        // Type-qualified constructor resolves to `MyOpt` (item 1) even though
        // the module contains an `Item::Generate`.
        assert!(ctx.check_static_name("m", "MyOpt::MySome", &[], false));
        match ctx.take_pending() {
            Some(DemandNeed::Items(ids)) => {
                assert_eq!(ids, vec![ItemId { module_idx: 0, item_idx: 1 }]);
            }
            other => panic!("expected static demand for `MyOpt`, got {other:?}"),
        }

        // Prefixed companion resolves to `owned fn conc` (item 2).
        assert!(ctx.check_prefixed_name("m", "conc::program", false));
        match ctx.take_pending() {
            Some(DemandNeed::Items(ids)) => {
                assert_eq!(ids, vec![ItemId { module_idx: 0, item_idx: 2 }]);
            }
            other => panic!("expected prefixed demand for `conc`, got {other:?}"),
        }
    }
}
