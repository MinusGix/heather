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

use std::cell::RefCell;

use heather_kernel::rc::Rc;
use heather_syntax::ast::{File, OpFixity};
use heather_syntax::Span;

use crate::demand_index::{DemandIndex, ItemId, LookupOutcome};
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
    pub(crate) index: DemandIndex,
    statuses: RefCell<Vec<Vec<ItemStatus>>>,
    /// Active demand frames: `(member_items, display_label, span)`.
    stack: RefCell<Vec<(Vec<ItemId>, String, Span)>>,
    pending: RefCell<Option<DemandNeed>>,
}

impl DemandContext {
    /// Construct a demand context for a single module file (`Stage 1b`).
    pub(crate) fn for_file(module: &str, file: &File) -> Rc<Self> {
        let index = DemandIndex::build_for_file(module, file);
        let statuses = vec![vec![ItemStatus::Unvisited; file.items.len()]];
        Rc::new(Self {
            index,
            statuses: RefCell::new(statuses),
            stack: RefCell::new(Vec::new()),
            pending: RefCell::new(None),
        })
    }

    pub(crate) fn status(&self, id: ItemId) -> ItemStatus {
        self.statuses.borrow()[id.module_idx][id.item_idx]
    }

    pub(crate) fn has_pending(&self) -> bool {
        self.pending.borrow().is_some()
    }

    pub(crate) fn take_pending(&self) -> Option<DemandNeed> {
        self.pending.borrow_mut().take()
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
    pub(crate) fn check_static_name(&self, active_module: &str, name: &str) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let zero = Span { start: 0, end: 0 };
        let outcome = self.lookup_in_index(in_mod, name);
        match outcome {
            LookupOutcome::Found(entry) => self.require_item(entry.origin.item, zero),
            LookupOutcome::Ambiguous(entries) => {
                let mut unvisited = Vec::new();
                for e in entries {
                    if self.status(e.origin.item) == ItemStatus::Unvisited {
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
    /// matches a lazy `Prefixed` / `PrefixedRecord` hook or a pending
    /// `Item::Generate` hook in `active_module`. Called *only* on `NotFound`
    /// so already-committed imported names never prematurely fire `generate`.
    pub(crate) fn check_lazy_name(&self, active_module: &str, name: &str) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        match self.lookup_in_index(in_mod, name) {
            LookupOutcome::NeedsPrefixed(ids) => self.require_unvisited(ids),
            LookupOutcome::NeedsGenerators(mods) => {
                let mut gens = Vec::new();
                for m in mods {
                    gens.extend(self.index.modules[m].generators.iter().copied());
                }
                self.require_unvisited(gens)
            }
            LookupOutcome::Found(_) | LookupOutcome::Ambiguous(_) | LookupOutcome::NotFound => false,
        }
    }

    fn lookup_in_index(&self, in_mod: usize, name: &str) -> LookupOutcome {
        if let Some((left, right)) = name.split_once("::") {
            let bare = self.index.resolve_bare(in_mod, name);
            match bare {
                LookupOutcome::NotFound => self.index.resolve_qualified(in_mod, left, right),
                other => other,
            }
        } else {
            self.index.resolve_bare(in_mod, name)
        }
    }

    /// True if any module in `active_module`'s closure declares a member
    /// `T::base` (so `member_head` should not short-circuit on unelaborated
    /// forward-declared methods).
    pub(crate) fn has_member_base(&self, active_module: &str, base: &str) -> bool {
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        self.index.has_member_base(in_mod, base)
    }

    /// Check whether operator resolution for `(fixity, symbol)` in
    /// `active_module` has unelaborated `designation` items in scope.
    pub(crate) fn check_designations(
        &self,
        active_module: &str,
        fixity: OpFixity,
        symbol: &str,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self.index.designations_for_symbol(in_mod, fixity, symbol);
        self.require_unvisited(ids)
    }

    /// Check whether instance resolution for `class_leaf` at `carrier` in
    /// `active_module` has unelaborated candidate `instance` items in scope.
    pub(crate) fn check_instances(
        &self,
        active_module: &str,
        class_leaf: &str,
        carrier: Option<&str>,
    ) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self.index.instance_candidates(in_mod, class_leaf, carrier);
        self.require_unvisited(ids)
    }

    /// Check whether evidence search for `pred_leaf` in `active_module` has
    /// unelaborated `evidence theorem` items in scope.
    pub(crate) fn check_evidence(&self, active_module: &str, pred_leaf: Option<&str>) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self.index.evidence_candidates(in_mod, pred_leaf);
        self.require_unvisited(ids)
    }

    /// Check whether `registered(T)` in `active_module` has unelaborated
    /// `register def` items in scope.
    pub(crate) fn check_registered(&self, active_module: &str, ty_leaf: Option<&str>) -> bool {
        if self.pending.borrow().is_some() {
            return true;
        }
        let Some(&in_mod) = self.index.by_name.get(active_module) else {
            return false;
        };
        let ids = self.index.registered_candidates(in_mod, ty_leaf);
        self.require_unvisited(ids)
    }
}
