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
use std::sync::Arc;

use heather_kernel::rc::Rc;
use heather_syntax::ast::{File, OpFixity};
use heather_syntax::Span;

use crate::demand_index::{DemandIndex, ItemId, LookupOutcome, SymbolKind};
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
    statuses: RefCell<Vec<Vec<ItemStatus>>>,
    /// Active demand frames: `(member_items, display_label, span)`.
    stack: RefCell<Vec<(Vec<ItemId>, String, Span)>>,
    pending: RefCell<Option<DemandNeed>>,
    /// Fallback `Item::Generate` demands recorded by `name_miss`
    /// (`check_generators`). Only consulted when the item actually returns
    /// `Err`, so caught speculative `name_miss` probes never abort a healthy
    /// declaration or prematurely fire later `generate` items that depend on
    /// the active declaration.
    pending_generators: RefCell<Option<Vec<ItemId>>>,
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

    /// Construct a demand context for a single module file (`Stage 1b`).
    pub(crate) fn for_file(module: &str, file: &File) -> Rc<Self> {
        let index = Arc::new(DemandIndex::build_for_file(module, file));
        let statuses = vec![vec![ItemStatus::Unvisited; file.items.len()]];
        Rc::new(Self {
            index,
            statuses: RefCell::new(statuses),
            stack: RefCell::new(Vec::new()),
            pending: RefCell::new(None),
            pending_generators: RefCell::new(None),
            paused: Cell::new(0),
        })
    }

    /// Construct a demand context for a multi-file cyclic SCC (`Stage 1c`).
    pub(crate) fn for_modules(index: DemandIndex, item_counts: &[usize]) -> Rc<Self> {
        let statuses = item_counts
            .iter()
            .map(|&n| vec![ItemStatus::Unvisited; n])
            .collect();
        Rc::new(Self {
            index: Arc::new(index),
            statuses: RefCell::new(statuses),
            stack: RefCell::new(Vec::new()),
            pending: RefCell::new(None),
            pending_generators: RefCell::new(None),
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
        let ctx = Rc::new(Self {
            index,
            statuses: RefCell::new(statuses),
            stack: RefCell::new(Vec::new()),
            pending: RefCell::new(None),
            pending_generators: RefCell::new(None),
            paused: Cell::new(0),
        });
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
        self.pending_generators.borrow().is_some()
    }

    pub(crate) fn take_pending(&self) -> Option<DemandNeed> {
        self.pending.borrow_mut().take()
    }

    pub(crate) fn clear_pending_generators(&self) {
        *self.pending_generators.borrow_mut() = None;
    }

    pub(crate) fn take_pending_or_generators(&self, failed: bool) -> Option<DemandNeed> {
        let gens = self.pending_generators.borrow_mut().take();
        if let Some(need) = self.pending.borrow_mut().take() {
            Some(need)
        } else if failed {
            gens.map(DemandNeed::Items)
        } else {
            None
        }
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

    /// Check whether resolving `name` in `active_module` hits a **static**
    /// unvisited declaration (or cycle). Called *before* consulting
    /// `self.names` so a local declaration written later in the file still
    /// takes precedence over an unlisted import of the same name.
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
        let outcome = self.lookup_in_index(in_mod, name, include_tactics);
        match outcome {
            LookupOutcome::Found(entry) => {
                if entry.origin.kind.matches_name_kinds(kinds) {
                    self.require_item(entry.origin.item, zero)
                } else {
                    false
                }
            }
            LookupOutcome::Ambiguous(entries) => {
                let mut unvisited = Vec::new();
                for e in entries {
                    if e.origin.kind.matches_name_kinds(kinds)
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

    /// Batch variant of [`Self::check_static_name`] for host requests (such as
    /// SAT refutation certificates) that cite a fixed set of library symbols:
    /// demands every unvisited symbol in one batch so the caller retries once
    /// instead of once per symbol.
    pub(crate) fn check_static_names(
        &self,
        active_module: &str,
        names: &[&str],
        kinds: &[crate::names::NameKind],
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let mut unvisited = Vec::new();
        for &name in names {
            match self.lookup_in_index(in_mod, name, include_tactics) {
                LookupOutcome::Found(entry) => {
                    if entry.origin.kind.matches_name_kinds(kinds)
                        && self.status(entry.origin.item) == ItemStatus::Unvisited
                    {
                        unvisited.push(entry.origin.item);
                    }
                }
                LookupOutcome::Ambiguous(entries) => {
                    for e in entries {
                        if e.origin.kind.matches_name_kinds(kinds)
                            && self.status(e.origin.item) == ItemStatus::Unvisited
                        {
                            unvisited.push(e.origin.item);
                        }
                    }
                }
                LookupOutcome::NeedsPrefixed(_)
                | LookupOutcome::NeedsGenerators(_)
                | LookupOutcome::NotFound => {}
            }
        }
        unvisited.sort();
        unvisited.dedup();
        self.require_unvisited(unvisited)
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

    fn require_unvisited_generators(&self, ids: Vec<ItemId>) -> bool {
        if self.is_paused() {
            return false;
        }
        if self.pending.borrow().is_some() || self.pending_generators.borrow().is_some() {
            return true;
        }
        let unvisited: Vec<ItemId> = ids
            .into_iter()
            .filter(|&id| self.status(id) == ItemStatus::Unvisited)
            .collect();
        if unvisited.is_empty() {
            false
        } else {
            *self.pending_generators.borrow_mut() = Some(unvisited);
            true
        }
    }

    /// Check whether a name that genuinely failed resolution (`name_miss`)
    /// may be synthesized by a pending `Item::Generate` hook in scope.
    /// Restricting `NeedsGenerators` to actual resolution failures keeps
    /// speculative kind/value/member probes (e.g. `lookup_inductive("BitVec")`
    /// while elaborating `record SInt`) from prematurely firing later
    /// `generate` items that depend on the active declaration.
    pub(crate) fn check_generators(
        &self,
        active_module: &str,
        name: &str,
        include_tactics: bool,
    ) -> bool {
        if self.pending.borrow().is_some() || self.pending_generators.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        match self.lookup_in_index(in_mod, name, include_tactics) {
            LookupOutcome::NeedsGenerators(mods) => {
                let mut gens = Vec::new();
                for m in mods {
                    gens.extend(self.index.modules[m].generators.iter().copied());
                }
                self.require_unvisited_generators(gens)
            }
            LookupOutcome::Found(_)
            | LookupOutcome::Ambiguous(_)
            | LookupOutcome::NeedsPrefixed(_)
            | LookupOutcome::NotFound => false,
        }
    }

    fn lookup_in_index(
        &self,
        in_mod: usize,
        name: &str,
        include_tactics: bool,
    ) -> LookupOutcome {
        let bare = self.index.resolve_bare_in_mode(in_mod, name, include_tactics);
        if matches!(bare, LookupOutcome::Found(_) | LookupOutcome::Ambiguous(_))
            || !name.contains("::")
        {
            return bare;
        }
        let mut fallback = bare;
        let merge_fallback = |fb: &mut LookupOutcome, cand: LookupOutcome| match (fb, cand) {
            (_, LookupOutcome::NotFound) => {}
            (slot @ LookupOutcome::NotFound, other) => *slot = other,
            (slot @ LookupOutcome::NeedsGenerators(_), other @ LookupOutcome::NeedsPrefixed(_)) => {
                *slot = other;
            }
            (LookupOutcome::NeedsPrefixed(a), LookupOutcome::NeedsPrefixed(b)) => {
                a.extend(b);
                a.sort();
                a.dedup();
            }
            (LookupOutcome::NeedsGenerators(a), LookupOutcome::NeedsGenerators(b)) => {
                a.extend(b);
                a.sort();
                a.dedup();
            }
            _ => {}
        };
        // Try module-qualified splits longest module prefix first so both
        // `pkg::sub::foo` (`pkg/sub` + `foo`) and `a::T::m` (`a` + `T::m`) work.
        let mut split_at = name.len();
        while let Some(pos) = name[..split_at].rfind("::") {
            let qual = &name[..pos];
            let sym = &name[pos + 2..];
            let res = self.index.resolve_qualified_in_mode(in_mod, qual, sym, include_tactics);
            if matches!(res, LookupOutcome::Found(_) | LookupOutcome::Ambiguous(_)) {
                return res;
            }
            merge_fallback(&mut fallback, res);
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
            if matches!(closure_member, LookupOutcome::Found(_) | LookupOutcome::Ambiguous(_)) {
                return closure_member;
            }
            merge_fallback(&mut fallback, closure_member);
        }
        fallback
    }

    /// Non-demanding lookup of a static `name` in `active_module` when it is
    /// still `Unvisited` or `Active` (not yet `Committed`): returns its
    /// `(origin_module_idx, SubjectCarrier)` if it resolves uniquely to a
    /// non-committed declaration with a statically known subject carrier.
    pub(crate) fn pending_subject_carrier(
        &self,
        active_module: &str,
        name: &str,
        include_tactics: bool,
    ) -> Option<(usize, crate::demand_index::SubjectCarrier)> {
        let &in_mod = self.index.by_name.get(active_module)?;
        let LookupOutcome::Found(entry) = self.lookup_in_index(in_mod, name, include_tactics) else {
            return None;
        };
        match self.status(entry.origin.item) {
            ItemStatus::Unvisited | ItemStatus::Active(_) => {}
            ItemStatus::Committed | ItemStatus::Poisoned => return None,
        }
        let subj = self.index.subject_carriers.get(&entry.origin.item)?.clone();
        Some((entry.origin.item.module_idx, subj))
    }

    /// Non-demanding resolution of `ty_name` in `in_mod` inside this
    /// `DemandIndex`: returns `Some(Ok(key))` if it resolves uniquely to a
    /// static `SymbolKind::Inductive`, `Some(Err(()))` if it resolves to any
    /// other static/lazy item in this index (so external fallback must not
    /// fire), or `None` if absent from this index (allowing a paused check
    /// against already-committed imported inductives).
    pub(crate) fn static_inductive_in_mod(
        &self,
        in_mod: usize,
        ty_name: &str,
    ) -> Option<Result<String, ()>> {
        match self.lookup_in_index(in_mod, ty_name, false) {
            LookupOutcome::Found(entry) if entry.origin.kind == SymbolKind::Inductive => {
                let base = entry.name.rsplit_once("::").map(|(_, b)| b).unwrap_or(&entry.name);
                Some(Ok(crate::names::qkey(&entry.origin.origin_module, base)))
            }
            LookupOutcome::NotFound => None,
            _ => Some(Err(())),
        }
    }

    /// Non-demanding check: true when `name` resolves uniquely in
    /// `active_module`'s `DemandIndex` to an `Unvisited` or `Active` static
    /// `Fn` / `Theorem` / `Axiom` (never a `Ctor`, `Inductive`, `Prefixed`, or
    /// `Generate`). Used by `lookup_ctor` so constructor probes never demand a
    /// non-constructor declaration.
    pub(crate) fn static_non_ctor_pending(
        &self,
        active_module: &str,
        name: &str,
        include_tactics: bool,
    ) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let LookupOutcome::Found(entry) = self.lookup_in_index(in_mod, name, include_tactics) else {
            return false;
        };
        if !matches!(self.status(entry.origin.item), ItemStatus::Unvisited | ItemStatus::Active(_)) {
            return false;
        }
        matches!(
            entry.origin.kind,
            SymbolKind::Fn | SymbolKind::Theorem | SymbolKind::Axiom
        )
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

    /// True if any module in `active_module`'s closure declares a `record` or
    /// `class` field named `field` (so `resolve_dot` should not skip record
    /// field projection before that record is demanded/replayed).
    pub(crate) fn has_record_field(
        &self,
        active_module: &str,
        field: &str,
        include_tactics: bool,
    ) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        self.index.has_record_field_in_mode(in_mod, field, include_tactics)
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
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self
            .index
            .instance_candidates_in_mode(in_mod, class_leaf, carrier, include_tactics);
        self.require_unvisited(ids)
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
