//! The three substitution operations and three shifting operations of DeLaM
//! (docs/delam/05, §Substitution Operations), over the full syntax.
//!
//! All six are instances of one generic traversal ([`Mapper`]) that carries
//! the binder [`Depths`] for the three independent namespaces. The binder
//! bookkeeping (which field of which node is under which binders) therefore
//! exists in exactly one place: the tables of `shape.rs`, from which the
//! traversal's arms are generated.
//!
//! Scoping rules the traversal encodes, which the paper's named notation
//! leaves implicit:
//!
//! - Operations on the **local** namespace (`δ`, local shift) do not descend
//!   into subtrees that live in a *different* local context: boxed code,
//!   contextual-type components, context arguments, and the `ctx`/`ty`
//!   annotations of letbox/recursors (`box T [δ] = box T`).
//! - Operations on the **global** and **universe** namespaces descend
//!   everywhere — those contexts are shared across all local contexts.
//! - Inserting a `δ`-payload under binders weakens it in *all three*
//!   namespaces (the `T[δ, x/x]`-style notation hides these weakenings).
//! - Global substitution rewrites local-substitution *tails*: replacing `g`
//!   by a concrete context `Γ'` turns `wk^k_g` into the expanded weakening
//!   `wk^k_{Γ'}` (new tail plus one variable term per entry of `Γ'`), and
//!   leaves the empty tail `·` alone.
//!
//! ## Shifting by zero
//!
//! Every `shift_*` entry point returns `self.clone()` when `by == 0`, which
//! is an `Rc` bump of the root and keeps every subterm shared, instead of
//! rebuilding the whole tree to write the same indices back.
//!
//! **Why it is sound.** `t.shift_local(0) == t` and its two siblings are laws
//! this crate already property-tests over generated terms
//! (`tests/subst_laws.rs`, `shift_composition`), and they hold structurally,
//! not merely up to some equivalence: at `by = 0` each mapper's variable case
//! is `v ↦ v`, each `tail` case adds zero to a length or renumbers by zero,
//! and `Level::shift(0, _)` returns its level unchanged. The `_above` variants are the
//! same operation with a cutoff, and a cutoff only narrows *which* variables
//! move, so at `by = 0` they are identities too. So the fast path cannot be
//! distinguished from the traversal by any caller.
//!
//! **Why it matters.** `SubstLocal::local_var` weakens each payload in all
//! three namespaces at insertion, and at depth zero — the common case,
//! including every `elim_Nat`/`elim_Wf` β-step — all three weakenings are
//! identities. Without this guard a β-step deep-copies the term it
//! substitutes three times, which made `add n n` quadratic in `n`
//! (issues/subst-copies-payloads-at-depth-zero.md, measured by
//! `scripts/bench --filter nat`).
//!
//! What this does *not* fix: a payload inserted under `k > 0` binders still
//! costs a full copy, because that shift is real work. Making *that* cheap
//! needs a representation change (shift-annotated or hash-consed terms), a
//! kernel design decision to take deliberately and not as a follow-on.
//!
//! ## Sharing unchanged subtrees
//!
//! The traversal reports whether it *actually changed anything*, and a subtree
//! that came back unchanged is shared (`Rc::clone`) rather than rebuilt. That
//! matters because the typical substituted term is mostly untouched: a
//! generated recursor arm is closed type annotations (`Vec(Tree; 2)`, `Fin 2`,
//! a case motive) wrapped around a handful of variable occurrences, so
//! rebuilding all of it per β-step is most of the cost of running an
//! eliminator (issues/subst-rebuilds-unchanged-subterms.md).
//!
//! The mechanism is the walk's return type. Every step of the traversal
//! answers `None` for "unchanged" and `Some(new)` for "changed": a mapper's
//! hooks ([`Mapper::local_var`], [`Mapper::level`], [`Mapper::tail`], …),
//! and from them each node's walk ([`map_type_opt`], [`map_term_opt`]),
//! which rebuilds a node only when a child came back `Some` and otherwise
//! clones nothing and builds nothing. A count of the changes made
//! ([`Changes`]) rides along for the callers that compare before and after
//! (the memo's replay, the verifications).
//!
//! Two rules make this safe rather than clever:
//!
//! 1. **"Unchanged" propagates from the leaves.** A node is shared because
//!    nothing *below* it reported a change — never because two terms compared
//!    equal. Deciding no-ops by comparing terms would reintroduce the very
//!    walk being avoided, and would hide it: the bench would look fixed while
//!    `PartialEq` did the traversal.
//! 2. **A hook cannot change something and say it did not.** The only way
//!    for a hook to put a new thing in the result is to return it, and the
//!    traversal counts every `Some` where it receives it ([`note`]): there
//!    is no separate "I changed something" call for a hook to forget, which
//!    was the one dangerous mistake of the design this replaces. A hook that
//!    returns `Some` of an equal thing is merely slow.
//!
//! ## Skipping closed subtrees
//!
//! Sharing alone still *visits* every node, building a temporary from
//! `Rc`-cloned children only to compare the counter and drop it — most of a
//! substitution's work is walking material that cannot change
//! (issues/subst-visits-closed-subtrees.md). So the **local** operations
//! skip that walk: before descending, [`sub_ty`]/[`sub_tm`] ask the mapper
//! ([`Mapper::skip_ty`]/[`Mapper::skip_tm`]) whether the subtree is provably
//! untouchable, and `ShiftLocal`/`SubstLocal` answer from per-node
//! free-variable bounds (`bounds.rs`: 1 + the largest free local index,
//! plus a "contains a substitution tail" flag — tails are rewritten even
//! when no variable moves). The bounds are a memoized pure function of the
//! immutable subtree, not a field maintained at construction sites, so no
//! invariant spreads to the rest of the kernel or to `elab`.
//!
//! A skip claims the whole traversal is a no-op on that subtree, and
//! **debug builds verify the claim** by running the real traversal (the one
//! walk there is, [`map_type_opt`] / [`map_term_opt`], with no skip taken
//! under it) and asserting it changed nothing. The binder counts are not a
//! thing the two files can disagree on: the summary's walk and this file's
//! are generated from one table (`shape.rs`,
//! `issues/kernel-binder-count-tables.md`).
//!
//! The **global** operations skip on the same terms
//! (`issues/psi-references-by-level.md`). `ShiftGlobal` and `SubstGlobal`
//! act on free global *variables* and nothing else, a constant being named
//! from the start of Ψ, so a subtree with no free variable at or past the
//! operation's depth is its own image. That bound is kept like the local
//! one, in the node's head, but it is not a second table of binder counts:
//! it is computed by this file's generic walk under a mapper that only looks
//! ([`GlobalBound`]). What it prunes is nearly everything those two
//! operations are applied to outside meta-level code, since a committed
//! statement or body mentions no variable at all.
//!
//! ## Keeping a shared DAG shared
//!
//! A subterm reachable along two paths (a `let` alias's value used twice,
//! `elab`'s `fan` shape in `issues/proof-let-substitution-cost.md`) is one
//! allocation, and a traversal that rebuilds it once per path turns a
//! shared DAG of `k` links into a tree of `2^k` nodes, and everything
//! downstream pays for it: the typing memo of
//! `issues/kernel-typing-memo-on-node-identity.md` cannot share what the
//! shift has already copied apart (`issues/subst-shared-node-memo.md`).
//!
//! So the pure operations memoize, **within one call**, the result for a
//! node by its address and the traversal's [`Depths`] ([`NodeMemo`]). The
//! result for a pure operation is a function of the subtree and the depths
//! alone, so a hit is exactly what walking it again would build, and the
//! second path gets the first path's `Rc`: the output is as shared as the
//! input. The memo is consulted only for nodes whose `Rc::strong_count`
//! is above one, since only those can be reached twice (the topmost node of
//! any repeated region has two parents). The count is a filter, never part
//! of the answer: a node counted shared that is visited once costs a table
//! entry and changes nothing else, so the memo changes allocation and work,
//! never syntax. Each entry holds a keep-alive clone of its key, so an
//! address cannot be reused while the memo lives; the entries are dropped
//! when the call returns — unless a [`ShiftMemoScope`] is open, which keeps
//! a local shift's memo (and its inverse's) from one call to the next, for
//! the same reason one call keeps it from one path to the next.
//! A `Var` leaf is shared by construction ([`Term::var_rc`]), so the memo
//! is never asked about one. What it becomes is the mapper's own node for
//! that payload at that depth ([`Mapper::local_var`], [`Lifted`]): one node
//! along every path, and the substitution's own node wherever the payload
//! needs no lifting, so a payload keeps the identity (and the bounds, and
//! every memo entry keyed by it) that it had before it was substituted.
//!
//! Every mapper whose output depends on the node and depths alone opts in
//! ([`Mapper::memo`]): the global and universe operations as much as the
//! local ones, since one tree-walking pass anywhere loses the sharing for
//! everything after it (`elab` rescopes each committed body with
//! `shift_global_above` and `apply_global`). [`AbstractLocal`] does not:
//! it numbers occurrences in traversal order, and a selected rewrite must
//! see the `k`-th occurrence of a shared subterm as a different position
//! from the first. Nor does [`RootTerms`] (which accumulates every root term
//! in traversal order). Debug builds re-run the real traversal behind a
//! sample of hits, as for skips.

use crate::rc::Rc;

use crate::bounds;
use crate::stats::StatsBatch;
use crate::rec;
use crate::few_map::FewMap;
use crate::level::Level;
use crate::term::{
    Branches, CtxBase, CtxEntries, CtxEntry, CtxShape, GlobalBinding, GlobalRef, GlobalVar, IWfSig, LocalCtx, MSig, LocalSubst, LocalVar, Motives,
    SubstTail, Term, Type,
};

/// Binder depths for the three namespaces at the current traversal point.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Depths {
    pub univ: u32,
    pub global: u32,
    pub local: u32,
}

impl std::ops::Add for Depths {
    type Output = Depths;
    fn add(self, o: Depths) -> Depths {
        Depths {
            univ: self.univ + o.univ,
            global: self.global + o.global,
            local: self.local + o.local,
        }
    }
}

/// Shorthand for a binder increment.
fn dep(univ: u32, global: u32, local: u32) -> Depths {
    Depths { univ, global, local }
}

/// A payload of a global substitution, matching the three binding forms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlobalEntry {
    /// `Γ/g` — a local context for a context variable.
    Ctx(LocalCtx),
    /// `T/U` — a type, scoped in the binding's local context `Δ[σ]`.
    Ty(Rc<Type>),
    /// `t/u` — a term, scoped in the binding's local context `Δ[σ]`.
    Tm(Rc<Term>),
}

/// A global substitution `σ` in *instantiation form*: it substitutes the top
/// (innermost) `entries.len()` bindings of the target global context Ψ and
/// maps the rest identically, renumbering them down by `entries.len()`.
/// `entries[0]` is the payload for the *outermost* substituted binding; all
/// payloads are scoped in the source context (the prefix of Ψ), not
/// telescoped among each other.
///
/// The paper's total `σ : Ψ' ⊢ σ : Ψ` is recovered by taking the prefix
/// empty; the β-rules for letbox and the code recursors use `entries.len()`
/// of 1–5.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GlobalSubst {
    pub entries: Vec<GlobalEntry>,
}

impl GlobalSubst {
    /// σ instantiating only the innermost binding.
    pub fn single(entry: GlobalEntry) -> GlobalSubst {
        GlobalSubst { entries: vec![entry] }
    }
}

/// The per-call memo of §Keeping a shared DAG shared: a shared node's
/// result at the depths it was reached at, and whether it differs from the
/// node (the change counter is replayed on a hit, so the parent shares or
/// rebuilds exactly as it would have). The first `Rc` of each entry is the
/// keep-alive for the address in its key.
///
/// Most calls record nothing, or one or two nodes, and a few record
/// thousands. So the tables are made at the first node recorded (a mapper
/// is built and dropped by every call, and a call that records nothing
/// should pay for no table), and each is a [`FewMap`]: a call that stays
/// small allocates nothing more and is dropped by dropping its entries,
/// where a pooled hash table would cost its largest call's capacity on every
/// call (`issues/per-call-memos-pay-table-capacity.md`).
#[derive(Default)]
struct NodeMemo {
    tables: Option<Box<NodeTables>>,
    /// True when this memo lives across calls in a [`ShiftMemoScope`]:
    /// recorded keys are kept alive in `NodeTables::{keep_terms,keep_types}`
    /// so their addresses cannot be reused while the scope is open.
    /// Single-call memos leave this `false` and pay zero keep-alive clones.
    persistent: bool,
}

/// Memoized image of a shared input node: `None` when the traversal left the
/// node unchanged (returning a clone of the caller-borrowed input), or
/// `Some(out)` when it rebuilt one. Every single-call mapper borrows its
/// input for the whole call, so the input pointer stays live without keeping a
/// second `Rc` in the table; persistent [`ShiftMemoScope`] memos keep input
/// handles in `NodeTables::{keep_terms,keep_types}`.
type Kept<T> = Option<Rc<T>>;

// One pointer: the guard is written for 64-bit hosts, as `value.rs`'s and
// `crates/run`'s are (a 32-bit build such as wasm32 has 4-byte pointers).
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(std::mem::size_of::<Kept<Term>>() == 8);
    assert!(std::mem::size_of::<Kept<Type>>() == 8);
};

#[derive(Default)]
struct NodeTables {
    terms: FewMap<(usize, Depths), Kept<Term>>,
    types: FewMap<(usize, Depths), Kept<Type>>,
    keep_terms: Vec<Rc<Term>>,
    keep_types: Vec<Rc<Type>>,
}

impl NodeMemo {
    #[inline]
    fn persistent() -> Self {
        NodeMemo { tables: None, persistent: true }
    }
    #[inline]
    fn term(&self, key: &(usize, Depths)) -> Option<&Kept<Term>> {
        self.tables.as_ref()?.terms.get(key)
    }
    #[inline]
    fn ty(&self, key: &(usize, Depths)) -> Option<&Kept<Type>> {
        self.tables.as_ref()?.types.get(key)
    }
    fn keep_term(&mut self, key: (usize, Depths), orig: &Rc<Term>, kept: Kept<Term>) {
        let tables = self.tables.get_or_insert_with(Box::default);
        if tables.terms.insert(key, kept).is_none() && self.persistent {
            tables.keep_terms.push(Rc::clone(orig));
        }
    }
    fn keep_type(&mut self, key: (usize, Depths), orig: &Rc<Type>, kept: Kept<Type>) {
        let tables = self.tables.get_or_insert_with(Box::default);
        if tables.types.insert(key, kept).is_none() && self.persistent {
            tables.keep_types.push(Rc::clone(orig));
        }
    }
}

// ---------------------------------------------------------------------------
// Generic traversal
// ---------------------------------------------------------------------------

/// How many effective changes a walk has made (§Sharing unchanged
/// subtrees): what a parent compares before and after a child to learn
/// whether to share it.
///
/// A mapper keeps one and hands it to the traversal ([`Mapper::changes`]);
/// it has no reason to move it. A hook says "changed" by **returning** the
/// new thing and "unchanged" by returning `None`, and [`note`] is called by
/// the traversal where it receives the answer, so there is no call for a
/// hook to forget.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct Changes(u64);

/// Record that the walk changed something. The traversal's, never a
/// mapper's: see [`Changes`].
#[inline(always)]
fn note<M: Mapper>(m: &mut M) {
    m.changes().0 += 1;
}

/// A mapped level, as a hook's answer: `None` unless it really moved.
/// Levels are inline or one shared join, so `==` here is an exact test at
/// leaf-ish cost — unlike comparing terms, which is the one thing this
/// design must never do.
#[inline]
fn moved(new: Level, old: &Level) -> Option<Level> {
    (new != *old).then_some(new)
}

/// What a reference to a global variable becomes, when it does not stay
/// what it is ([`Mapper::global_ty`], [`Mapper::global_tm`]).
enum Reference<T> {
    /// The same reference to another variable, its substitution kept.
    Var(GlobalVar),
    /// Something else altogether: the variable's payload, with the
    /// reference's substitution applied.
    Payload(T),
}

trait Mapper {
    /// True for operations acting on the local namespace. Such operations do
    /// not descend into other-local-scope subtrees (see module docs).
    const LOCAL_OP: bool;

    /// Name of the operation, for the change-reporting assertion only.
    const NAME: &'static str;

    /// Record one visited node: a bump of a [`crate::stats::StatsBatch`] the
    /// mapper holds, which flushes itself and counts nothing while a check
    /// is deriving a claim again. No-op for mappers that do not report node
    /// counts.
    #[inline(always)]
    fn count_node(&mut self) {}

    /// Native recursion depth counter for [`sub_tm`], stored directly on hot
    /// mappers to avoid TLS traffic; `None` falls back to [`SUB_DEPTH`].
    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        None
    }

    /// Whether a shared node may be looked up / stored in [`Self::memo`].
    /// Overridden by [`RebuildChecked`] to withhold memoization only on
    /// ancestors of ambiguous split nodes so the rest of the DAG stays shared.
    #[inline(always)]
    fn memo_tm(&self, _t: &Rc<Term>) -> bool {
        true
    }

    /// Type twin of [`Self::memo_tm`].
    #[inline(always)]
    fn memo_ty(&self, _t: &Rc<Type>) -> bool {
        true
    }

    /// Wrap a rebuilt type node in [`Rc`], optionally pre-populating its
    /// [`crate::rc::Head`] non-atomically without a later walk or `LOCK OR`.
    #[inline]
    fn build_ty(&self, _orig: &Rc<Type>, mapped: Type, _at: Depths) -> Rc<Type> {
        Rc::new(mapped)
    }

    /// Wrap a rebuilt term node in [`Rc`], optionally pre-populating its
    /// [`crate::rc::Head`] non-atomically without a later walk or `LOCK OR`.
    #[inline]
    fn build_tm(&self, _orig: &Rc<Term>, mapped: Term, _at: Depths) -> Rc<Term> {
        mapped.into_rc()
    }

    /// Whether a skip this mapper takes ([`Self::skip_ty`], [`Self::skip_tm`])
    /// claims the walk would change nothing, which debug builds then verify
    /// by walking. Every mapper that builds a result says yes.
    #[cfg_attr(not(debug_assertions), allow(dead_code))]
    const VERIFY_SKIPS: bool = true;

    /// The count of *effective* changes this walk has made — see §Sharing
    /// unchanged subtrees. A mapper only stores it: the traversal moves it,
    /// once for every hook below that answered with something.
    fn changes(&mut self) -> &mut Changes;

    /// What a level becomes, or `None` (the default) when it stays the
    /// level it is.
    #[inline(always)]
    fn level(&mut self, _l: &Level, _at: Depths) -> Option<Level> {
        None
    }
    /// What a local variable becomes, or `None` (the default) when it stays
    /// the variable it is. The node is used as it is given, so a
    /// mapper that hands out one node for one payload at one depth keeps
    /// every occurrence of a variable one node (§Keeping a shared DAG
    /// shared), and a payload that needs no lifting is the caller's own.
    fn local_var(&mut self, _v: LocalVar, _at: Depths) -> Option<Rc<Term>> {
        None
    }
    /// What the reference `U^δ` becomes, `subst` being δ already mapped:
    /// `None` (the default) when it stays a reference to `var`.
    #[inline(always)]
    fn global_ty(&mut self, _var: GlobalVar, _subst: &LocalSubst, _at: Depths) -> Option<Reference<Type>> {
        None
    }
    /// What the reference `u^δ` becomes, as [`Self::global_ty`].
    #[inline(always)]
    fn global_tm(&mut self, _var: GlobalVar, _subst: &LocalSubst, _at: Depths) -> Option<Reference<Term>> {
        None
    }
    /// What the base of a local context becomes, or `None` (the default)
    /// when it stays; the returned entries are spliced in front of the
    /// context's own (used by σ replacing `g` with a concrete context).
    #[inline(always)]
    fn ctx_base(&mut self, _base: CtxBase, _at: Depths) -> Option<(CtxBase, CtxEntries)> {
        None
    }
    /// What the tail of a local substitution becomes, or `None` (the
    /// default) when it stays; the returned terms are spliced in front of
    /// the substitution's own (used by σ expanding `wk^k_g`).
    #[inline(always)]
    fn tail(&mut self, _tail: SubstTail, _at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        None
    }

    /// Replace a whole **term** node, before its children are visited.
    /// `None` — the default — means "descend as usual", which is every
    /// mapper here but [`AbstractLocal`], whose pattern is a *term* rather
    /// than a variable and so cannot be expressed by [`Self::local_var`].
    /// A `Some` is a change, as every hook's is.
    fn pre_tm(&mut self, _t: &Rc<Term>, _at: Depths) -> Option<Term> {
        None
    }

    /// Replace a whole term node by an **existing** node, before its
    /// children are visited: [`Self::pre_tm`] for an answer that must keep
    /// its identity, which `pre_tm`'s `Term` would lose to a fresh
    /// allocation. Only [`Reshare`] answers it.
    fn pre_tm_rc(&mut self, _t: &Rc<Term>, _at: Depths) -> Option<Rc<Term>> {
        None
    }

    /// Whether this subtree provably cannot be changed by this mapper at
    /// these depths, decided in O(1) from cached per-node metadata
    /// (see §Skipping closed subtrees). `false` — the default — means
    /// "walk it and find out", never "changed". The local-namespace
    /// operations and the two global ones that act on variables alone opt
    /// in; every skip taken is re-verified against the real traversal in
    /// debug builds ([`sub_ty`]/[`sub_tm`]).
    fn skip_ty(&mut self, _t: &Rc<Type>, _at: Depths) -> bool {
        false
    }
    fn skip_tm(&mut self, _t: &Rc<Term>, _at: Depths) -> bool {
        false
    }

    /// This call's shared-node memo, for a mapper whose result on a subtree
    /// is a function of the subtree and the depths alone (§Keeping a shared
    /// DAG shared). `None` — the default — never memoizes, which is right
    /// for a mapper with any other state a visit reads or writes.
    fn memo(&mut self) -> Option<&mut NodeMemo> {
        None
    }

    /// Which binder depths this mapper's result actually depends on, used as
    /// the depth component of [`NodeMemo`] keys. Single-namespace operations
    /// zero out the unrelated namespaces so a shared subtree reached under
    /// different unrelated binders (e.g. a type reached at local depths 0..20
    /// during a global reindex) hits one memo entry instead of rebuilding per
    /// unrelated depth.
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        at
    }
}

/// A level by the mapper's hook: `None` when it stays.
#[inline(always)]
fn map_level_opt<M: Mapper>(l: &Level, m: &mut M, at: Depths) -> Option<Level> {
    let out = m.level(l, at);
    if out.is_some() {
        note(m);
    }
    out
}

#[inline(always)]
fn sub_ty<M: Mapper>(t: &Rc<Type>, m: &mut M, at: Depths) -> Rc<Type> {
    sub_ty_opt(t, m, at).unwrap_or_else(|| Rc::clone(t))
}

/// Map `t`, returning `None` when the subtree is unchanged (copy-on-write:
/// zero `Rc::clone`, zero temporary `Type`, zero `drop_glue::<Type>`).
fn sub_ty_opt<M: Mapper>(t: &Rc<Type>, m: &mut M, at: Depths) -> Option<Rc<Type>> {
    m.count_node();
    if !(M::VERIFY_SKIPS && crate::checks::unskipped()) && m.skip_ty(t, at) {
        #[cfg(debug_assertions)]
        if M::VERIFY_SKIPS && crate::checks::verify_this_skip() {
            let before = *m.changes();
            let mapped = crate::checks::rederive(crate::checks::Claim::Skip, || map_type_opt(t, m, at));
            assert!(
                *m.changes() == before && mapped.is_none(),
                "{} skipped a subtree it would have changed — bounds.rs disagrees with the \
                 traversal (term output suppressed: see CLAUDE.md)",
                M::NAME
            );
        }
        return None;
    }
    let key = (Rc::as_ptr(t) as usize, m.memo_depths(at));
    let shared = Rc::strong_count(t) > 1 && m.memo_ty(t) && m.memo().is_some();
    if shared {
        if let Some(kept) = m.memo().and_then(|memo| memo.ty(&key)) {
            let out = kept.as_ref().map(Rc::clone);
            let changed = out.is_some();
            crate::stats::subst_memo_hits(1);
            #[cfg(debug_assertions)]
            if crate::checks::verify_this_skip() {
                let before = *m.changes();
                let again = crate::checks::rederive(crate::checks::Claim::Kept, || map_type(t, m, at));
                let expected: &Type = out.as_deref().unwrap_or(&**t);
                assert!(
                    (*m.changes() != before) == changed && again == *expected,
                    "{} memoized a shared node's result that walking it again does not build \
                     (term output suppressed: see CLAUDE.md)",
                    M::NAME
                );
                *m.changes() = before;
            }
            if changed {
                note(m);
            }
            return out;
        }
    }
    let before = *m.changes();
    let mapped = map_type_opt(t, m, at);
    debug_assert!(
        mapped.is_some() || *m.changes() == before,
        "{} returned None from map_type_opt after recording a change",
        M::NAME
    );
    let out = mapped.map(|ty| m.build_ty(t, ty, at));
    if shared {
        if let Some(memo) = m.memo() {
            memo.keep_type(key, t, out.as_ref().map(Rc::clone));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// The traversal, generated from the shape tables
// ---------------------------------------------------------------------------
//
// `shape.rs` says, once, which child of which node sits under which binders.
// The macros below turn its rows into the copy-on-write walk: each child is
// mapped at the node's depths plus its row's binders, and the node is
// rebuilt only when a child came back changed. `bounds.rs` reads the same
// rows for the summary this walk skips on, so the two cannot count a binder
// differently.

/// A field no walk maps (`copy` in the tables): never changed.
#[inline(always)]
fn cow_same<T>(_: &T) -> Option<T> {
    None
}

/// One child of a row, mapped: `None` when it is unchanged. The kinds are
/// `shape.rs`'s.
macro_rules! cow_child {
    (lv; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        map_level_opt($f, $m, $at)
    };
    (lv_under[$u:expr]; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        map_level_opt($f, $m, $at + dep($u, 0, 0))
    };
    (levels; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        map_levels_opt($f, $m, $at)
    };
    (ty; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_ty_opt($f, $m, $at)
    };
    (ty[$u:expr, $g:expr, $l:expr]; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_ty_opt($f, $m, $at + dep($u, $g, $l))
    };
    (tm; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_tm_opt($f, $m, $at)
    };
    (tm[$u:expr, $g:expr, $l:expr]; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_tm_opt($f, $m, $at + dep($u, $g, $l))
    };
    (spine; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        spine_tm_opt($f, $m, $at, $pre)
    };
    (opt_ty; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        match $f {
            Some(t) => sub_ty_opt(t, $m, $at).map(Some),
            None => None,
        }
    };
    (other_ty; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        other_ty_opt($f, $m, $at)
    };
    (other_tm; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        other_tm_opt($f, $m, $at)
    };
    (other_ctx; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        other_ctx_opt($f, $m, $at)
    };
    (other_ctx_box; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        other_ctx_opt($f, $m, $at).map(Box::new)
    };
    (iwf_sig; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_iwf_sig_opt($f, $m, $at)
    };
    (m_sig; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_m_sig_opt($f, $m, $at)
    };
    (motives; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_motives_opt($f, $m, $at)
    };
    (branches; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        sub_branches_opt($f, $m, $at)
    };
    (copy; $f:ident, $m:ident, $at:ident, $pre:ident) => {
        cow_same($f)
    };
}

/// A row's fields mapped in order, and the node rebuilt around them when
/// one changed: `None` otherwise, with nothing cloned and nothing built.
/// Each field name is rebound to `(original, mapped)` once every field has
/// been mapped, so a binder count may read an earlier field.
macro_rules! cow_fields {
    ([$($ctor:tt)+], $m:ident, $at:ident, $pre:ident; $($f:ident : $k:ident $([$($d:tt)*])?),*) => {{
        let ($($f,)*) = ($(($f, cow_child!($k $([$($d)*])?; $f, $m, $at, $pre)),)*);
        if $($f.1.is_none())&&* {
            None
        } else {
            Some($($ctor)+ { $($f: $f.1.unwrap_or_else(|| Clone::clone($f.0))),* })
        }
    }};
}

/// The walk of an enum's node: the arms a walk spells itself, then one arm
/// per row of the table.
macro_rules! cow_match {
    ($Enum:ident, $t:expr, $m:ident, $at:ident, $pre:ident, { $($special:tt)* } @shape
        $($V:ident { $($f:ident : $k:ident $([$($d:tt)*])?),* $(,)? })*) => {
        match $t {
            $($special)*
            $($Enum::$V { $($f),* } => {
                cow_fields!([$Enum::$V], $m, $at, $pre; $($f : $k $([$($d)*])?),*)
            })*
        }
    };
}

/// The walk of a bundle that is a struct: its one row.
macro_rules! cow_struct {
    ($s:expr, $m:ident, $at:ident @shape $S:ident { $($f:ident : $k:ident $([$($d:tt)*])?),* $(,)? }) => {{
        let $S { $($f),* } = $s;
        cow_fields!([$S], $m, $at, no_spine_child; $($f : $k $([$($d)*])?),*)
    }};
}

/// An `IWf` signature, shared when nothing in it changed, as
/// [`sub_ty`]/[`sub_tm`] share a node.
fn sub_iwf_sig_opt<M: Mapper>(sig: &Rc<IWfSig>, m: &mut M, at: Depths) -> Option<Rc<IWfSig>> {
    let mapped: Option<IWfSig> = crate::shape::iwf_sig_shape!(cow_struct! { &**sig, m, at });
    mapped.map(Rc::new)
}

/// An `M` signature, shared when nothing in it changed, as
/// [`sub_iwf_sig_opt`].
fn sub_m_sig_opt<M: Mapper>(sig: &Rc<MSig>, m: &mut M, at: Depths) -> Option<Rc<MSig>> {
    let mapped: Option<MSig> = crate::shape::m_sig_shape!(cow_struct! { &**sig, m, at });
    mapped.map(Rc::new)
}

thread_local! {
    /// Native depth of [`sub_tm`]: past [`crate::term::SPINE_ITERATE_AT`]
    /// a data spine is mapped by [`sub_tm_spine`]'s loop instead of one
    /// frame per node (docs/kernel/deep-term-walks-design.md).
    static SUB_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

enum TmAns {
    Unchanged,
    Changed(Rc<Term>),
    Walk(bool),
}

#[inline(always)]
fn get_sub_depth<M: Mapper>(m: &mut M) -> u32 {
    match m.sub_depth() {
        Some(d) => *d,
        None => SUB_DEPTH.with(|d| d.get()),
    }
}

#[inline(always)]
fn set_sub_depth<M: Mapper>(m: &mut M, val: u32) {
    match m.sub_depth() {
        Some(d) => *d = val,
        None => SUB_DEPTH.with(|d| d.set(val)),
    }
}

#[inline(always)]
fn sub_tm<M: Mapper>(t: &Rc<Term>, m: &mut M, at: Depths) -> Rc<Term> {
    sub_tm_opt(t, m, at).unwrap_or_else(|| Rc::clone(t))
}

/// Map `t`, returning `None` when the subtree is unchanged (copy-on-write:
/// zero `Rc::clone`, zero temporary `Term`, zero `drop_glue::<Term>`).
fn sub_tm_opt<M: Mapper>(t: &Rc<Term>, m: &mut M, at: Depths) -> Option<Rc<Term>> {
    let shared = match sub_tm_answered(t, m, at) {
        TmAns::Unchanged => return None,
        TmAns::Changed(done) => return Some(done),
        TmAns::Walk(shared) => shared,
    };
    let depth = get_sub_depth(m);
    if depth >= crate::term::SPINE_ITERATE_AT && crate::term::spine_child(t).is_some() {
        return sub_tm_spine_opt(t, m, at);
    }
    set_sub_depth(m, depth + 1);
    let out = sub_tm_walked_opt(t, m, at, shared);
    set_sub_depth(m, depth);
    out
}

/// [`sub_tm`]'s answers that take no walk of `t`'s children: a whole-node
/// replacement, a skipped subtree, a variable, a memoized shared node.
/// [`TmAns::Walk`] means "walk it" ([`sub_tm_walked_opt`]), carrying whether `t`
/// was shared so `sub_tm_walked_opt` does not re-read its refcount.
fn sub_tm_answered<M: Mapper>(t: &Rc<Term>, m: &mut M, at: Depths) -> TmAns {
    m.count_node();
    if let Some(r) = m.pre_tm(t, at) {
        note(m);
        return TmAns::Changed(r.into_rc());
    }
    if let Some(r) = m.pre_tm_rc(t, at) {
        note(m);
        return TmAns::Changed(r);
    }
    if !(M::VERIFY_SKIPS && crate::checks::unskipped()) && m.skip_tm(t, at) {
        #[cfg(debug_assertions)]
        if M::VERIFY_SKIPS && crate::checks::verify_this_skip() {
            let before = *m.changes();
            let mapped = crate::checks::rederive(crate::checks::Claim::Skip, || map_term_opt(t, m, at));
            assert!(
                *m.changes() == before && mapped.is_none(),
                "{} skipped a subtree it would have changed — bounds.rs disagrees with the \
                 traversal (term output suppressed: see CLAUDE.md)",
                M::NAME
            );
        }
        return TmAns::Unchanged;
    }
    if let Term::Var(v) = **t {
        return match m.local_var(v, at) {
            None => TmAns::Unchanged,
            Some(out) => {
                note(m);
                TmAns::Changed(out)
            }
        };
    }
    let key = (Rc::as_ptr(t) as usize, m.memo_depths(at));
    let shared = Rc::strong_count(t) > 1 && m.memo_tm(t) && m.memo().is_some();
    if shared {
        if let Some(kept) = m.memo().and_then(|memo| memo.term(&key)) {
            let out = kept.as_ref().map(Rc::clone);
            let changed = out.is_some();
            crate::stats::subst_memo_hits(1);
            #[cfg(debug_assertions)]
            if crate::checks::verify_this_skip() {
                let before = *m.changes();
                let again = crate::checks::rederive(crate::checks::Claim::Kept, || map_term(t, m, at));
                let expected: &Term = out.as_deref().unwrap_or(&**t);
                assert!(
                    (*m.changes() != before) == changed && again == *expected,
                    "{} memoized a shared node's result that walking it again does not build \
                     (term output suppressed: see CLAUDE.md)",
                    M::NAME
                );
                *m.changes() = before;
            }
            if changed {
                note(m);
            }
            return match out {
                Some(out) => TmAns::Changed(out),
                None => TmAns::Unchanged,
            };
        }
    }
    TmAns::Walk(shared)
}

/// [`sub_tm_opt`] past its answers: map the children, return `None` when
/// nothing changed, and memoize a shared node.
fn sub_tm_walked_opt<M: Mapper>(t: &Rc<Term>, m: &mut M, at: Depths, shared: bool) -> Option<Rc<Term>> {
    let before = *m.changes();
    let mapped = map_term_opt(t, m, at);
    debug_assert!(
        mapped.is_some() || *m.changes() == before,
        "{} returned None from map_term_opt after recording a change",
        M::NAME
    );
    let out = mapped.map(|tm| m.build_tm(t, tm, at));
    if shared {
        let key = (Rc::as_ptr(t) as usize, m.memo_depths(at));
        if let Some(memo) = m.memo() {
            memo.keep_term(key, t, out.as_ref().map(Rc::clone));
        }
    }
    out
}

/// A deep data spine mapped by a loop (docs/kernel/deep-term-walks-design.md):
/// down [`crate::term::spine_child`] while each node needs walking, the
/// bottom by an ordinary [`sub_tm_opt`] at depth zero, then back up rebuilding
/// each node around its mapped child ([`map_term_around`]). Every node gets
/// exactly [`sub_tm_opt`]'s treatment — its answers on the way down, the
/// change test and memo on the way up — so the result is the recursion's;
/// only the order in which siblings are visited differs, and no mapper's
/// result depends on that.
#[inline(never)]
fn sub_tm_spine_opt<M: Mapper>(t: &Rc<Term>, m: &mut M, at: Depths) -> Option<Rc<Term>> {
    let mut path = vec![Rc::clone(t)];
    let mut bottom = None;
    while bottom.is_none() {
        let last = path.last().expect("the path starts at t");
        let child = crate::term::spine_child(last).expect("only spine forms join the path");
        match sub_tm_answered(child, m, at) {
            TmAns::Unchanged => {
                bottom = Some((Rc::clone(child), false));
            }
            TmAns::Changed(done) => {
                bottom = Some((done, true));
            }
            TmAns::Walk(_) if crate::term::spine_child(child).is_some() => {
                let child = Rc::clone(child);
                path.push(child);
            }
            TmAns::Walk(shared) => {
                let child = Rc::clone(child);
                let depth = get_sub_depth(m);
                set_sub_depth(m, 0);
                let out = sub_tm_walked_opt(&child, m, at, shared);
                set_sub_depth(m, depth);
                bottom = Some(match out {
                    Some(o) => (o, true),
                    None => (child, false),
                });
            }
        }
    }
    let (mut acc, mut acc_changed) = bottom.expect("the loop ends at a bottom");
    let depth = get_sub_depth(m);
    set_sub_depth(m, 0);
    let shared: Vec<bool> = path.iter().map(|node| Rc::strong_count(node) > 2).collect();
    for (node, shared) in path.iter().zip(shared).rev() {
        let child = crate::term::spine_child(node).expect("a spine form");
        let mut mapped_child = Some((child, acc_changed.then_some(acc)));
        let mapped = map_term_around(node, m, at, &mut mapped_child);
        // Not a debug assertion: a child mapped and not taken would be a
        // child silently left as it was.
        assert!(
            mapped_child.is_none(),
            "kernel invariant violated: term::spine_child named a child that shape.rs does not \
             mark `spine`"
        );
        let out = mapped.map(|tm| m.build_tm(node, tm, at));
        if shared {
            let key = (Rc::as_ptr(node) as usize, m.memo_depths(at));
            if let Some(memo) = m.memo() {
                memo.keep_term(key, node, out.as_ref().map(Rc::clone));
            }
        }
        acc_changed = out.is_some();
        acc = out.unwrap_or_else(|| Rc::clone(node));
    }
    set_sub_depth(m, depth);
    acc_changed.then_some(acc)
}

/// The one spine child of a node that [`sub_tm_spine_opt`] has mapped
/// already, and what it became (`None` for unchanged): taken by the first
/// `spine` field of the node's row that is that child.
type MappedChild<'a> = Option<(&'a Rc<Term>, Option<Rc<Term>>)>;

/// A `spine` child (`shape.rs`): [`sub_tm_opt`], unless the spine loop has
/// mapped this one already.
#[inline(always)]
fn spine_tm_opt<M: Mapper>(c: &Rc<Term>, m: &mut M, at: Depths, mapped: &mut MappedChild<'_>) -> Option<Rc<Term>> {
    if let Some((child, _)) = mapped {
        if Rc::ptr_eq(child, c) {
            return mapped.take().and_then(|(_, out)| out);
        }
    }
    sub_tm_opt(c, m, at)
}

/// The motive bundle of the code recursors, shared when nothing in it
/// changed.
fn sub_motives_opt<M: Mapper>(mo: &Rc<Motives>, m: &mut M, at: Depths) -> Option<Rc<Motives>> {
    map_motives_opt(mo, m, at).map(Rc::new)
}

fn map_motives_opt<M: Mapper>(mo: &Motives, m: &mut M, at: Depths) -> Option<Motives> {
    crate::shape::motives_shape!(cow_struct! { mo, m, at })
}

/// The branch bundle of the code recursors, shared when nothing in it
/// changed. Worth sharing above all: `Branches` is 66 terms under 66
/// telescopes, the single largest saving in the traversal.
fn sub_branches_opt<M: Mapper>(b: &Rc<Branches>, m: &mut M, at: Depths) -> Option<Rc<Branches>> {
    map_branches_opt(b, m, at).map(Rc::new)
}

/// Branch telescopes (ch. 04), each under the binders [`rec::BRANCH_DEPTHS`]
/// gives it: the table `bounds.rs` reads too, checked against the telescopes
/// themselves by `rec`'s tests.
fn map_branches_opt<M: Mapper>(b: &Branches, m: &mut M, at: Depths) -> Option<Branches> {
    let terms = rec::branch_terms(b);
    let mut mapped: [Option<Rc<Term>>; rec::BRANCH_DEPTHS.len()] = std::array::from_fn(|i| {
        let (univ, global, local) = rec::BRANCH_DEPTHS[i];
        sub_tm_opt(terms[i], m, at + dep(univ, global, local))
    });
    if mapped.iter().all(Option::is_none) {
        return None;
    }
    Some(rec::branches_from(std::array::from_fn(|i| {
        mapped[i].take().unwrap_or_else(|| Rc::clone(terms[i]))
    })))
}

/// A type/term/context living in a *different* local context than the
/// traversal point (boxed code, contextual-type components, context
/// arguments, letbox/recursor annotations). Local operations leave these
/// untouched; other operations descend with the local depth reset (unused).
#[inline(always)]
fn other_ty_opt<M: Mapper>(t: &Rc<Type>, m: &mut M, at: Depths) -> Option<Rc<Type>> {
    if M::LOCAL_OP {
        None
    } else {
        sub_ty_opt(t, m, Depths { local: 0, ..at })
    }
}

#[inline(always)]
fn other_tm_opt<M: Mapper>(t: &Rc<Term>, m: &mut M, at: Depths) -> Option<Rc<Term>> {
    if M::LOCAL_OP {
        None
    } else {
        sub_tm_opt(t, m, Depths { local: 0, ..at })
    }
}

#[inline(always)]
fn other_ctx_opt<M: Mapper>(c: &LocalCtx, m: &mut M, at: Depths) -> Option<LocalCtx> {
    if M::LOCAL_OP {
        None
    } else {
        map_ctx_opt(c, m, Depths { local: 0, ..at })
    }
}

/// A list of levels (`UApp`'s arguments): `None` when none moved.
fn map_levels_opt<M: Mapper>(levels: &[Level], m: &mut M, at: Depths) -> Option<Vec<Level>> {
    for (i, l) in levels.iter().enumerate() {
        if let Some(nl) = map_level_opt(l, m, at) {
            let mut out = Vec::with_capacity(levels.len());
            out.extend_from_slice(&levels[..i]);
            out.push(nl);
            for rest in &levels[i + 1..] {
                out.push(map_level_opt(rest, m, at).unwrap_or_else(|| rest.clone()));
            }
            return Some(out);
        }
    }
    None
}

/// A list of terms in one scope (a substitution's payloads, a vector
/// literal's live elements): `None` when none changed, and nothing is
/// allocated before the first that did.
fn sub_tms_opt<M: Mapper>(ts: &[Rc<Term>], m: &mut M, at: Depths) -> Option<Vec<Rc<Term>>> {
    for (i, t) in ts.iter().enumerate() {
        if let Some(nt) = sub_tm_opt(t, m, at) {
            let mut out = Vec::with_capacity(ts.len());
            out.extend_from_slice(&ts[..i]);
            out.push(nt);
            for rest in &ts[i + 1..] {
                out.push(sub_tm(rest, m, at));
            }
            return Some(out);
        }
    }
    None
}

/// The traversal of one type node, copy-on-write: `None` when no field
/// changed, with no child `Rc::clone`, no `Level::clone`, no temporary
/// `Type` and no `drop_glue::<Type>`. **The** walk of a type: every
/// operation in this file, the skip verification and the memo verification
/// included, is this function under some mapper, so there is no second
/// spelling of a type's children for it to drift from. Its arms past the
/// leaves and the reference are `shape.rs`'s rows.
fn map_type_opt<M: Mapper>(t: &Type, m: &mut M, at: Depths) -> Option<Type> {
    crate::shape::type_shape!(cow_match! { Type, t, m, at, no_spine_child, {
        Type::Nat => None,
        Type::Ty(l) => map_level_opt(l, m, at).map(Type::Ty),
        Type::GlobalTy { var, subst } => global_ty_opt(*var, subst, m, at),
    } })
}

/// [`map_type_opt`] for a caller that holds the type by value and wants one
/// back: a copy of the root when nothing changed (its children shared).
fn map_type<M: Mapper>(t: &Type, m: &mut M, at: Depths) -> Type {
    map_type_opt(t, m, at).unwrap_or_else(|| t.clone())
}

/// The traversal of one term node, copy-on-write, as [`map_type_opt`] is of
/// a type node: **the** walk of a term.
fn map_term_opt<M: Mapper>(t: &Term, m: &mut M, at: Depths) -> Option<Term> {
    map_term_around(t, m, at, &mut None)
}

/// [`map_term_opt`], with at most one spine child already mapped
/// ([`MappedChild`], [`sub_tm_spine_opt`]).
fn map_term_around<M: Mapper>(t: &Term, m: &mut M, at: Depths, mapped: &mut MappedChild<'_>) -> Option<Term> {
    crate::shape::term_shape!(cow_match! { Term, t, m, at, mapped, {
        Term::TmNat | Term::Zero | Term::NatLit(_) => None,
        // Reached for a root only: a variable below one is answered in
        // [`sub_tm_answered`], which keeps the mapper's node.
        Term::Var(v) => {
            let out = m.local_var(*v, at)?;
            note(m);
            Some((*out).clone())
        }
        Term::TmTy(l) => map_level_opt(l, m, at).map(Term::TmTy),
        Term::Succ(n) => spine_tm_opt(n, m, at, mapped).map(Term::Succ),
        Term::BoxTy(t) => other_ty_opt(t, m, at).map(Term::BoxTy),
        Term::BoxTm(t) => other_tm_opt(t, m, at).map(Term::BoxTm),
        Term::GlobalTm { var, subst } => global_tm_opt(*var, subst, m, at),
        // The live elements, mapped in a loop; an unchanged array is kept,
        // window and all, and a changed one starts at its first live
        // element.
        Term::VecItems { level, elem, items, from } => {
            let live = items.get(*from as usize..).unwrap_or(&[]);
            let new_items = sub_tms_opt(live, m, at);
            let new_level = map_level_opt(level, m, at);
            let new_elem = sub_ty_opt(elem, m, at);
            if new_items.is_none() && new_level.is_none() && new_elem.is_none() {
                None
            } else {
                Some(Term::VecItems {
                    level: new_level.unwrap_or_else(|| level.clone()),
                    elem: new_elem.unwrap_or_else(|| Rc::clone(elem)),
                    from: if new_items.is_some() { 0 } else { *from },
                    items: match new_items {
                        Some(new_items) => new_items.into(),
                        None => std::sync::Arc::clone(items),
                    },
                })
            }
        }
    } })
}

/// [`map_term_opt`] for a caller that holds the term by value and wants one
/// back: a copy of the root when nothing changed (its children shared).
fn map_term<M: Mapper>(t: &Term, m: &mut M, at: Depths) -> Term {
    map_term_opt(t, m, at).unwrap_or_else(|| t.clone())
}

/// `U^δ`: δ mapped, then the reference itself by the mapper's hook.
fn global_ty_opt<M: Mapper>(var: GlobalVar, subst: &LocalSubst, m: &mut M, at: Depths) -> Option<Type> {
    let mapped = map_subst_opt(subst, m, at);
    match m.global_ty(var, mapped.as_ref().unwrap_or(subst), at) {
        None => mapped.map(|subst| Type::GlobalTy { var, subst: Box::new(subst) }),
        Some(to) => {
            note(m);
            Some(match to {
                Reference::Var(var) => Type::GlobalTy {
                    var,
                    subst: Box::new(mapped.unwrap_or_else(|| subst.clone())),
                },
                Reference::Payload(ty) => ty,
            })
        }
    }
}

/// `u^δ`, as [`global_ty_opt`].
fn global_tm_opt<M: Mapper>(var: GlobalVar, subst: &LocalSubst, m: &mut M, at: Depths) -> Option<Term> {
    let mapped = map_subst_opt(subst, m, at);
    match m.global_tm(var, mapped.as_ref().unwrap_or(subst), at) {
        None => mapped.map(|subst| Term::GlobalTm { var, subst }),
        Some(to) => {
            note(m);
            Some(match to {
                Reference::Var(var) => Term::GlobalTm { var, subst: mapped.unwrap_or_else(|| subst.clone()) },
                Reference::Payload(tm) => tm,
            })
        }
    }
}

/// [`map_motives_opt`] and [`map_branches_opt`] for a caller that wants the
/// tables by value.
fn map_motives<M: Mapper>(mo: &Motives, m: &mut M, at: Depths) -> Motives {
    map_motives_opt(mo, m, at).unwrap_or_else(|| mo.clone())
}

fn map_branches<M: Mapper>(b: &Branches, m: &mut M, at: Depths) -> Branches {
    map_branches_opt(b, m, at).unwrap_or_else(|| b.clone())
}

/// A local context: its base by the mapper's hook, which may splice entries
/// in front of the context's own, then each entry. `None` when nothing
/// changed; the entries before the first that did are the context's own
/// spine.
fn map_ctx_opt<M: Mapper>(c: &LocalCtx, m: &mut M, at: Depths) -> Option<LocalCtx> {
    let (base, mut out) = match m.ctx_base(c.base, at) {
        Some((base, spliced)) => {
            note(m);
            (base, Some(spliced))
        }
        None => (c.base, None),
    };
    for (i, e) in c.entries.iter().enumerate() {
        let ty = sub_ty_opt(&e.ty, m, at);
        let level = map_level_opt(&e.level, m, at);
        if out.is_none() && (ty.is_some() || level.is_some()) {
            out = Some(c.entries.prefix(i));
        }
        if let Some(entries) = &mut out {
            entries.push(CtxEntry {
                ty: ty.unwrap_or_else(|| Rc::clone(&e.ty)),
                level: level.unwrap_or_else(|| e.level.clone()),
            });
        }
    }
    out.map(|entries| LocalCtx { base, entries })
}

fn map_ctx<M: Mapper>(c: &LocalCtx, m: &mut M, at: Depths) -> LocalCtx {
    map_ctx_opt(c, m, at).unwrap_or_else(|| c.clone())
}

/// A local substitution: its tail by the mapper's hook, which may splice
/// terms in front of the substitution's own, then each payload. `None` when
/// nothing changed.
fn map_subst_opt<M: Mapper>(s: &LocalSubst, m: &mut M, at: Depths) -> Option<LocalSubst> {
    let Some((tail, mut terms)) = m.tail(s.tail, at) else {
        return sub_tms_opt(&s.terms, m, at).map(|terms| LocalSubst { tail: s.tail, terms });
    };
    note(m);
    terms.reserve(s.terms.len());
    for t in &s.terms {
        terms.push(sub_tm(t, m, at));
    }
    Some(LocalSubst { tail, terms })
}

fn map_subst<M: Mapper>(s: &LocalSubst, m: &mut M, at: Depths) -> LocalSubst {
    map_subst_opt(s, m, at).unwrap_or_else(|| s.clone())
}

// ---------------------------------------------------------------------------
// Shifts
// ---------------------------------------------------------------------------

/// Weaken the ambient local context by `by` entries. Any same-local-scope
/// substitution's source grows accordingly (tail length bump).
struct ShiftLocal {
    by: u32,
    changes: Changes,
    nodes: crate::stats::StatsBatch,
    depth: u32,
    memo: NodeMemo,
}

impl ShiftLocal {
    /// A shift by `by`, with the memo [`ShiftMemoScope`] kept for it when
    /// one is open.
    #[inline]
    fn new(by: u32) -> ShiftLocal {
        ShiftLocal { by, changes: Changes::default(), nodes: StatsBatch::new(crate::stats::local_subst_nodes), depth: 0, memo: ShiftMemoScope::take(Weakening::Up(by)) }
    }
}

impl Drop for ShiftLocal {
    #[inline]
    fn drop(&mut self) {
        if self.memo.persistent {
            ShiftMemoScope::give_back(Weakening::Up(self.by), std::mem::take(&mut self.memo));
        }
    }
}

/// Which renumbering a [`ShiftMemoScope`] table is for: a local shift by
/// the amount ([`ShiftLocal`]) or its inverse ([`UnshiftLocal`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Weakening {
    Up(u32),
    Down(u32),
}

struct ShiftMemoFrame {
    memos: crate::value::PtrMap<Weakening, NodeMemo>,
    total: usize,
}

impl ShiftMemoFrame {
    fn new() -> Self {
        Self { memos: crate::value::PtrMap::default(), total: 0 }
    }
}

thread_local! {
    /// The open [`ShiftMemoScope`]s on this thread, innermost last: per
    /// renumbering, the memo the calls in that scope have built so far.
    static SHIFT_MEMOS: std::cell::RefCell<Vec<ShiftMemoFrame>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// While open, every local shift on this thread by the same amount shares
/// one shared-node memo (§Keeping a shared DAG shared, across calls), and so
/// does every [`Term::unshift_local`] by the same amount.
///
/// The per-call memo makes one shift of a shared value its shared size,
/// but a second call shifting a value that *contains* the first call's
/// input rebuilds that input again: a fresh copy, which shares nothing with
/// the first call's result. A chain whose every link holds the previous
/// link twice, once as written and once under a binder (an `∃` projection's
/// predicate mentions the previous witness, as its receiver does:
/// `issues/exists-chain-projection-types-copied.md`), then doubles per link
/// as a DAG. With the memo kept across calls, the shift of a node already
/// shifted by the same amount at the same depths is the node built the first
/// time, and the copies are one node again.
///
/// Sound for the per-call memo's reason: a shift's result on a subtree is a
/// function of the subtree, the amount and the depths alone, and each entry
/// keeps its key's node alive, so an address cannot be reused while the
/// scope holds it. What the scope costs is that keep-alive: the entries live
/// until it closes (at most [`SHIFT_MEMO_CAP`] entries across its tables),
/// so the elaborator opens one per declaration body. A scope changes which
/// nodes a result is built from, never its syntax, and debug builds re-walk
/// a sample of its hits as they do the per-call memo's.
///
/// The frames are per thread, so the guard is not `Send`: it closes the
/// frame it opened.
pub struct ShiftMemoScope(std::marker::PhantomData<*const ()>);

/// The most shared-node entries one scope keeps between calls, over all its
/// renumberings: a bound on what a scope retains, far above what a chain
/// that needs the memo records.
const SHIFT_MEMO_CAP: usize = 1 << 18;

impl ShiftMemoScope {
    pub fn enter() -> ShiftMemoScope {
        SHIFT_MEMOS.with(|s| s.borrow_mut().push(ShiftMemoFrame::new()));
        ShiftMemoScope(std::marker::PhantomData)
    }

    #[inline]
    fn memo_size(m: &NodeMemo) -> usize {
        m.tables.as_ref().map_or(0, |t| t.terms.len() + t.types.len())
    }

    /// The memo the scope kept for `op`, taken out of the frame for the
    /// call (a call nested inside it with the same `op` starts empty); an
    /// empty non-persistent one with no scope open.
    fn take(op: Weakening) -> NodeMemo {
        // `try_with`/`try_borrow_mut`: a shift run while the thread's locals
        // are torn down, or from a drop inside `give_back`, has no scope.
        SHIFT_MEMOS
            .try_with(|s| {
                let Ok(mut s) = s.try_borrow_mut() else { return NodeMemo::default() };
                let Some(frame) = s.last_mut() else { return NodeMemo::default() };
                match frame.memos.remove(&op) {
                    Some(memo) => {
                        frame.total = frame.total.saturating_sub(Self::memo_size(&memo));
                        memo
                    }
                    None => NodeMemo::persistent(),
                }
            })
            .unwrap_or_default()
    }

    /// The memo a call leaves behind, kept for the next one. A call nested
    /// inside another of the same renumbering took an empty memo, and the
    /// smaller of the two tables is dropped.
    ///
    /// The frame as a whole keeps at most [`SHIFT_MEMO_CAP`] entries: a memo
    /// that would take it past that is dropped, and the next call by that
    /// renumbering starts empty. Whatever is not kept is dropped outside the
    /// cell's borrow.
    fn give_back(op: Weakening, memo: NodeMemo) {
        if memo.tables.is_none() {
            return;
        }
        let incoming = Self::memo_size(&memo);
        // `try_with`: a call run while the thread's locals are torn down
        // has nowhere to give its memo back to.
        let _unkept = SHIFT_MEMOS
            .try_with(|s| {
                let Ok(mut s) = s.try_borrow_mut() else { return Some(memo) };
                let Some(frame) = s.last_mut() else { return Some(memo) };
                if let Some(kept) = frame.memos.get_mut(&op) {
                    let kept_size = Self::memo_size(kept);
                    let others = frame.total.saturating_sub(kept_size);
                    if incoming > kept_size && others + incoming <= SHIFT_MEMO_CAP {
                        frame.total = others + incoming;
                        Some(std::mem::replace(kept, memo))
                    } else {
                        Some(memo)
                    }
                } else if frame.total + incoming <= SHIFT_MEMO_CAP {
                    frame.total += incoming;
                    frame.memos.insert(op, memo);
                    None
                } else {
                    Some(memo)
                }
            })
            .ok()
            .flatten();
    }
}

impl Drop for ShiftMemoScope {
    fn drop(&mut self) {
        let frame = SHIFT_MEMOS.with(|s| s.borrow_mut().pop());
        // Dropped outside the borrow: an entry's drop may free a term whose
        // own drop shifts nothing, but keep the table out of the cell anyway.
        drop(frame);
    }
}

impl Mapper for ShiftLocal {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "shift_local";

    #[inline(always)]
    fn count_node(&mut self) {
        self.nodes.bump();
    }

    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        Some(&mut self.depth)
    }

    #[inline]
    fn build_ty(&self, orig: &Rc<Type>, mapped: Type, at: Depths) -> Rc<Type> {
        bounds::build_shifted_ty(orig, mapped, at.local, self.by)
    }

    #[inline]
    fn build_tm(&self, orig: &Rc<Term>, mapped: Term, at: Depths) -> Rc<Term> {
        bounds::build_shifted_tm(orig, mapped, at.local, self.by)
    }

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        // `by` is nonzero here (the entry points short-circuit zero), so a
        // free variable is always renumbered.
        (v.0 >= at.local).then(|| Term::var_rc(v.0 + self.by))
    }

    fn tail(&mut self, tail: SubstTail, _at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        match tail {
            // An empty tail names no variable and records no length: a
            // weakening leaves it as it is.
            SubstTail::Empty => None,
            // `by` is nonzero here, as for a variable.
            SubstTail::Wk { len, ctx_var } => Some((SubstTail::Wk { len: len + self.by, ctx_var }, Vec::new())),
        }
    }

    #[inline(always)]
    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        bounds::skip_type(t, at.local)
    }
    #[inline(always)]
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        bounds::skip_term(t, at.local)
    }
    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: 0, global: 0, local: at.local }
    }
}

/// [`ShiftLocal`]'s inverse: strengthen past `by` locals at the traversal
/// depth, which nothing may mention. A free variable `v` past them becomes
/// `v - by`, a tail's length drops by `by`, and a variable among them (or a
/// tail shorter than `by`) is a failure, recorded in `failed` with `Zero`
/// standing in for the variable so the walk can finish. Each case undoes
/// [`ShiftLocal`]'s, so where it does not fail, shifting the result by `by`
/// gives the input back, and that result is the only one that does
/// (a shift is injective).
struct UnshiftLocal {
    by: u32,
    failed: bool,
    changes: Changes,
    nodes: crate::stats::StatsBatch,
    depth: u32,
    memo: NodeMemo,
}

impl UnshiftLocal {
    fn new(by: u32) -> UnshiftLocal {
        UnshiftLocal {
            by,
            failed: false,
            changes: Changes::default(),
            nodes: StatsBatch::new(crate::stats::local_subst_nodes),
            depth: 0,
            memo: ShiftMemoScope::take(Weakening::Down(by)),
        }
    }
}

impl Drop for UnshiftLocal {
    fn drop(&mut self) {
        // A failed walk's entries may hold the stand-in, so none is kept:
        // the scope's table for this amount, taken by the walk, goes with
        // them (a refused strengthening is the rare case, and the next walk
        // only starts empty).
        if !self.failed && self.memo.persistent {
            ShiftMemoScope::give_back(Weakening::Down(self.by), std::mem::take(&mut self.memo));
        }
    }
}

impl Mapper for UnshiftLocal {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "unshift_local";

    #[inline(always)]
    fn count_node(&mut self) {
        self.nodes.bump();
    }

    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        Some(&mut self.depth)
    }

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        if v.0 < at.local {
            return None;
        }
        if v.0 - at.local < self.by {
            self.failed = true;
            return Some(Rc::new(Term::Zero));
        }
        Some(Term::var_rc(v.0 - self.by))
    }

    fn tail(&mut self, tail: SubstTail, _at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        match tail {
            SubstTail::Empty => None,
            SubstTail::Wk { len, ctx_var } if len >= self.by => {
                Some((SubstTail::Wk { len: len - self.by, ctx_var }, Vec::new()))
            }
            SubstTail::Wk { .. } => {
                self.failed = true;
                None
            }
        }
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        bounds::skip_type(t, at.local)
    }
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        bounds::skip_term(t, at.local)
    }
    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: 0, global: 0, local: at.local }
    }
}

/// A context base under a renaming of global variables (`None` from
/// `rename` for a variable that stays): the [`Mapper::ctx_base`] of a mapper
/// that only renames.
fn renamed_base(base: CtxBase, rename: impl FnOnce(GlobalVar) -> Option<GlobalVar>) -> Option<(CtxBase, CtxEntries)> {
    match base {
        CtxBase::Nil => None,
        CtxBase::Var(g) => rename(g).map(|g| (CtxBase::Var(g), CtxEntries::empty())),
    }
}

/// A substitution tail under a renaming of global variables, as
/// [`renamed_base`]: the [`Mapper::tail`] of a mapper that only renames.
fn renamed_tail(
    tail: SubstTail,
    rename: impl FnOnce(GlobalVar) -> Option<GlobalVar>,
) -> Option<(SubstTail, Vec<Rc<Term>>)> {
    match tail {
        SubstTail::Empty => None,
        SubstTail::Wk { len, ctx_var } => rename(ctx_var).map(|ctx_var| (SubstTail::Wk { len, ctx_var }, Vec::new())),
    }
}

/// Weaken the global context by `by` bindings.
struct ShiftGlobal {
    by: u32,
    changes: Changes,
    nodes: crate::stats::StatsBatch,
    depth: u32,
    memo: NodeMemo,
}

impl ShiftGlobal {
    #[inline]
    fn new(by: u32) -> Self {
        ShiftGlobal { by, changes: Changes::default(), nodes: StatsBatch::new(crate::stats::shift_global_nodes), depth: 0, memo: NodeMemo::default() }
    }

    /// What a variable becomes, `None` when it stays.
    fn var(&self, v: GlobalVar, at: Depths) -> Option<GlobalVar> {
        match v.as_index() {
            // `by` is nonzero here, so a free variable is always renumbered.
            Some(i) if i >= at.global => Some(GlobalVar::index(i + self.by)),
            // Bound by a binder passed under, or a constant: a constant is
            // named from the start of Ψ, which no weakening moves.
            _ => None,
        }
    }
}

impl Mapper for ShiftGlobal {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "shift_global";

    #[inline(always)]
    fn count_node(&mut self) {
        self.nodes.bump();
    }

    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        Some(&mut self.depth)
    }

    #[inline]
    fn build_ty(&self, orig: &Rc<Type>, mapped: Type, at: Depths) -> Rc<Type> {
        bounds::build_global_shifted_ty(orig, mapped, at.global, self.by)
    }

    #[inline]
    fn build_tm(&self, orig: &Rc<Term>, mapped: Term, at: Depths) -> Rc<Term> {
        bounds::build_global_shifted_tm(orig, mapped, at.global, self.by)
    }

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: 0, global: at.global, local: 0 }
    }

    // A weakening moves free variables and nothing else: a subtree with
    // none at or past the cutoff is its own image (`bounds.rs`, §The
    // global namespace).
    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        bounds::skip_global_type(t, at.global)
    }
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        bounds::skip_global_term(t, at.global)
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.var(var, at).map(Reference::Var)
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.var(var, at).map(Reference::Var)
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        renamed_base(base, |g| self.var(g, at))
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        renamed_tail(tail, |g| self.var(g, at))
    }
}

/// Rename every free global variable through a caller's map: the rescoping a
/// module image needs when the Ψ prefix it was elaborated over is replaced by
/// one in which its referents sit elsewhere
/// (`docs/infrastructure/module-interface-cutoff-design.md` §3). The map sees and returns a
/// free index as counted from the outside of the term, binders crossed
/// already subtracted; `None` from it marks the result unusable rather than
/// guessing, and the whole operation returns `None`.
///
/// A constant is given to the map as it is, and the map may answer in either
/// spelling for either: that is how a variable of the world a term was
/// elaborated in becomes a constant of the world it is committed to.
///
/// Not used by the kernel's own judgements. Its output is untrusted like any
/// other elaborator product, and is checked before it reaches Ψ.
struct ReindexGlobal<'a> {
    map: &'a mut dyn FnMut(GlobalRef) -> Option<GlobalRef>,
    failed: bool,
    changes: Changes,
    /// Shared nodes are moved once, as `shift_global` does: a moved module
    /// image (`ModuleDelta::relocate`) was a tree walk over terms the
    /// elaborator shares as a DAG, which a tier-2 type's `W` encoding
    /// makes large (`issues/grind-closure-cost.md`). Sound because `map`
    /// answers by position alone, so a node at one depth moves one way.
    memo: NodeMemo,
}

impl ReindexGlobal<'_> {
    /// What a reference becomes, `None` when it stays: bound by a binder
    /// passed under, mapped to itself, or refused by the map (which fails
    /// the walk).
    fn var(&mut self, v: GlobalVar, at: Depths) -> Option<GlobalVar> {
        let free = match v.view() {
            GlobalRef::Var(i) if i < at.global => return None,
            GlobalRef::Var(i) => GlobalRef::Var(i - at.global),
            c @ GlobalRef::Const(_) => c,
        };
        match (self.map)(free) {
            Some(to) => {
                let moved = match to {
                    GlobalRef::Var(free) => GlobalVar::index(free + at.global),
                    GlobalRef::Const(p) => GlobalVar::constant(p),
                };
                (moved != v).then_some(moved)
            }
            None => {
                self.failed = true;
                None
            }
        }
    }
}

impl Mapper for ReindexGlobal<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "reindex_global";
    // Skipping remaining subtrees once `failed` is set aborts the walk early
    // rather than claiming those subtrees would be unchanged.
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn skip_ty(&mut self, _t: &Rc<Type>, _at: Depths) -> bool {
        self.failed
    }

    fn skip_tm(&mut self, _t: &Rc<Term>, _at: Depths) -> bool {
        self.failed
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        (!self.failed).then_some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: 0, global: at.global, local: 0 }
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.var(var, at).map(Reference::Var)
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.var(var, at).map(Reference::Var)
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        renamed_base(base, |g| self.var(g, at))
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        renamed_tail(tail, |g| self.var(g, at))
    }
}

/// Why a constant-only pass of [`GlobalReindexer`] did not produce a result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReindexConstMiss {
    /// A `GlobalRef::Const` had no counterpart in the caller's map.
    NoCounterpart,
    /// A free `GlobalRef::Var` was encountered, whose remapping depends on
    /// the outer Ψ length `p` (so the caller should fall back to scoped
    /// `reindex_global`).
    FreeVar,
}

/// Constant-only mapper used by [`GlobalReindexer`]. Because `GlobalRef::Const`
/// names an absolute Ψ position independent of the binding's scope `p`, one
/// persistent [`NodeMemo`] can be shared across every binding, sealed proof,
/// and event of a relocated module — keeping `.hmi` DAG `Rc` sharing intact
/// across the whole module instead of exploding it per binding.
struct ReindexConst<'a> {
    map_const: &'a mut dyn FnMut(u32) -> Option<u32>,
    miss: Option<ReindexConstMiss>,
    changes: Changes,
    memo: &'a mut NodeMemo,
}

impl ReindexConst<'_> {
    fn var(&mut self, v: GlobalVar, at: Depths) -> Option<GlobalVar> {
        match v.view() {
            GlobalRef::Var(i) if i < at.global => None,
            GlobalRef::Var(_) => {
                self.miss.get_or_insert(ReindexConstMiss::FreeVar);
                None
            }
            GlobalRef::Const(a) => match (self.map_const)(a) {
                Some(to) => {
                    let moved = GlobalVar::constant(to);
                    (moved != v).then_some(moved)
                }
                None => {
                    self.miss.get_or_insert(ReindexConstMiss::NoCounterpart);
                    None
                }
            },
        }
    }
}

impl Mapper for ReindexConst<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "reindex_const";
    // Skipping remaining subtrees once `miss` is set aborts the walk early
    // (avoiding unmemoized traversal of the rest of the DAG after a miss).
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn skip_ty(&mut self, _t: &Rc<Type>, _at: Depths) -> bool {
        self.miss.is_some()
    }

    fn skip_tm(&mut self, _t: &Rc<Term>, _at: Depths) -> bool {
        self.miss.is_some()
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        self.miss.is_none().then_some(self.memo)
    }

    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: 0, global: at.global, local: 0 }
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.var(var, at).map(Reference::Var)
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.var(var, at).map(Reference::Var)
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        renamed_base(base, |g| self.var(g, at))
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        renamed_tail(tail, |g| self.var(g, at))
    }
}

/// Cross-binding global reindexer for `ModuleDelta::relocate`. Holds one
/// persistent [`NodeMemo`] across all constant-only bindings, types, terms,
/// and events in a module so shared DAG nodes are moved once and stay shared
/// in the relocated module.
pub struct GlobalReindexer {
    memo: NodeMemo,
}

impl Default for GlobalReindexer {
    fn default() -> Self {
        Self::new()
    }
}

impl GlobalReindexer {
    pub fn new() -> Self {
        GlobalReindexer { memo: NodeMemo::persistent() }
    }

    pub fn try_reindex_ty_rc(
        &mut self,
        t: &Rc<Type>,
        map_const: &mut dyn FnMut(u32) -> Option<u32>,
    ) -> Result<Rc<Type>, ReindexConstMiss> {
        let mut m = ReindexConst { map_const, miss: None, changes: Changes::default(), memo: &mut self.memo };
        let out = sub_ty(t, &mut m, Depths::default());
        match m.miss {
            None => Ok(out),
            Some(miss) => Err(miss),
        }
    }

    pub fn try_reindex_tm_rc(
        &mut self,
        t: &Rc<Term>,
        map_const: &mut dyn FnMut(u32) -> Option<u32>,
    ) -> Result<Rc<Term>, ReindexConstMiss> {
        let mut m = ReindexConst { map_const, miss: None, changes: Changes::default(), memo: &mut self.memo };
        let out = sub_tm(t, &mut m, Depths::default());
        match m.miss {
            None => Ok(out),
            Some(miss) => Err(miss),
        }
    }

    pub fn try_reindex_ty(
        &mut self,
        t: &Type,
        map_const: &mut dyn FnMut(u32) -> Option<u32>,
    ) -> Result<Type, ReindexConstMiss> {
        let mut m = ReindexConst { map_const, miss: None, changes: Changes::default(), memo: &mut self.memo };
        let out = map_type(t, &mut m, Depths::default());
        match m.miss {
            None => Ok(out),
            Some(miss) => Err(miss),
        }
    }

    pub fn try_reindex_tm(
        &mut self,
        t: &Term,
        map_const: &mut dyn FnMut(u32) -> Option<u32>,
    ) -> Result<Term, ReindexConstMiss> {
        let mut m = ReindexConst { map_const, miss: None, changes: Changes::default(), memo: &mut self.memo };
        let out = map_term(t, &mut m, Depths::default());
        match m.miss {
            None => Ok(out),
            Some(miss) => Err(miss),
        }
    }

    pub fn try_reindex_binding(
        &mut self,
        b: &GlobalBinding,
        map_const: &mut dyn FnMut(u32) -> Option<u32>,
    ) -> Result<GlobalBinding, ReindexConstMiss> {
        let mut m = ReindexConst { map_const, miss: None, changes: Changes::default(), memo: &mut self.memo };
        let at = Depths::default();
        let out = match b {
            GlobalBinding::Ctx => GlobalBinding::Ctx,
            GlobalBinding::Ty { ctx, layer, level } => {
                GlobalBinding::Ty { ctx: map_ctx(ctx, &mut m, at), layer: *layer, level: level.clone() }
            }
            GlobalBinding::Tm { ctx, layer, ty, level, body } => GlobalBinding::Tm {
                ctx: map_ctx(ctx, &mut m, at),
                layer: *layer,
                ty: sub_ty(ty, &mut m, at),
                level: level.clone(),
                body: body.as_ref().map(|b| sub_tm(b, &mut m, at)),
            },
        };
        match m.miss {
            None => Ok(out),
            Some(miss) => Err(miss),
        }
    }
}

impl GlobalBinding {
    /// [`Type::reindex_global`] over a whole binding: its context, statement
    /// and body share one global scope (the binding's prefix of Ψ).
    pub fn reindex_global(&self, map: &mut dyn FnMut(GlobalRef) -> Option<GlobalRef>) -> Option<GlobalBinding> {
        let mut m = ReindexGlobal { map, failed: false, changes: Changes::default(), memo: NodeMemo::default() };
        let at = Depths::default();
        let out = match self {
            GlobalBinding::Ctx => GlobalBinding::Ctx,
            GlobalBinding::Ty { ctx, layer, level } => {
                GlobalBinding::Ty { ctx: map_ctx(ctx, &mut m, at), layer: *layer, level: level.clone() }
            }
            GlobalBinding::Tm { ctx, layer, ty, level, body } => GlobalBinding::Tm {
                ctx: map_ctx(ctx, &mut m, at),
                layer: *layer,
                ty: sub_ty(ty, &mut m, at),
                level: level.clone(),
                body: body.as_ref().map(|b| sub_tm(b, &mut m, at)),
            },
        };
        (!m.failed).then_some(out)
    }
}

/// The recursor's motive and branch telescopes, weakened by `by` global
/// bindings. The value machine's one materialization site that is a
/// telescope table rather than a term (`docs/kernel/lazy-global-offset-design.md`
/// §5); routed through the generic traversal so the 65 telescopes are not
/// written down again.
pub(crate) fn shift_global_tables(
    motives: &Motives,
    branches: &Branches,
    by: u32,
) -> (Motives, Branches) {
    let at = Depths::default();
    let mut m = ShiftGlobal::new(by);
    let mo = map_motives(motives, &mut m, at);
    let br = map_branches(branches, &mut m, at);
    (mo, br)
}

/// Weaken the universe context by `by` variables.
struct ShiftUniv {
    by: u32,
    changes: Changes,
    memo: NodeMemo,
}

impl Mapper for ShiftUniv {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "shift_univ";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: at.univ, global: 0, local: 0 }
    }

    fn level(&mut self, l: &Level, at: Depths) -> Option<Level> {
        moved(l.shift(self.by, at.univ), l)
    }
}

// ---------------------------------------------------------------------------
// Substitutions
// ---------------------------------------------------------------------------

/// Universe substitution `φ`: `phi[i]` replaces universe variable `i`
/// (innermost = 0), scoped in the source universe context.
struct SubstUniv<'a> {
    phi: &'a [Level],
    changes: Changes,
    memo: NodeMemo,
}

impl Mapper for SubstUniv<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "apply_univ";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: at.univ, global: 0, local: 0 }
    }

    fn level(&mut self, l: &Level, at: Depths) -> Option<Level> {
        moved(l.subst_at(self.phi, at.univ), l)
    }
}

/// Universe instantiation: substitute the innermost `phi.len()` universe
/// variables and renumber the rest down — the universe mirror of
/// [`GlobalSubst`]'s instantiation form. Used by the β-rules for `Λ ℓ⃗` and
/// for the recursor branch telescopes. `phi[0]` is the payload for the
/// *innermost* variable.
struct InstUniv<'a> {
    phi: &'a [Level],
    changes: Changes,
    memo: NodeMemo,
}

impl Mapper for InstUniv<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "inst_univ";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
    #[inline(always)]
    fn memo_depths(&self, at: Depths) -> Depths {
        Depths { univ: at.univ, global: 0, local: 0 }
    }

    fn level(&mut self, l: &Level, at: Depths) -> Option<Level> {
        moved(l.inst_at(self.phi, at.univ), l)
    }
}

/// A substitution's payloads as they read under binders: each lifted to a
/// depth once, and one node for every occurrence at that depth.
///
/// A variable that occurs many times under the same binders (a readback's
/// environment entry, `issues/elab-whnf-family-transport-cost.md`) shares
/// one lifted copy instead of rewalking the payload per occurrence. A
/// payload that lifting does not change is the substitution's own node, at
/// every depth: under no binder always, and under binders when it reads no
/// variable they could capture, which its bounds answer without a walk and
/// without an entry here.
struct Lifted<K> {
    at: FewMap<(K, Depths), Rc<Term>>,
}

impl<K> Default for Lifted<K> {
    fn default() -> Lifted<K> {
        Lifted { at: FewMap::default() }
    }
}

impl<K: Copy + Eq + std::hash::Hash> Lifted<K> {
    fn at(&mut self, which: K, at: Depths, payload: &Rc<Term>) -> Rc<Term> {
        if at.local == 0 && at.global == 0 && at.univ == 0 {
            return Rc::clone(payload);
        }
        // A variable lifts to a variable, whatever the other two
        // namespaces count: the shared leaf, and no entry.
        if let Term::Var(w) = **payload {
            return Term::var_rc(w.0 + at.local);
        }
        // Not while a skip is being derived again: that walk consults no
        // bounds (`checks::unskipped`), and the lift below takes none.
        if at.global == 0 && at.univ == 0 && !crate::checks::unskipped() && bounds::skip_term(payload, 0) {
            return Rc::clone(payload);
        }
        if let Some(hit) = self.at.get(&(which, at)) {
            return Rc::clone(hit);
        }
        let mut out = Rc::clone(payload);
        if at.local != 0 {
            out = sub_tm(&out, &mut ShiftLocal::new(at.local), Depths::default());
        }
        if at.global != 0 {
            out = sub_tm(&out, &mut ShiftGlobal::new(at.global), Depths::default());
        }
        if at.univ != 0 {
            out = sub_tm(&out, &mut ShiftUniv { by: at.univ, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default());
        }
        self.at.insert((which, at), Rc::clone(&out));
        out
    }
}

/// Local substitution `δ`, applied from depth zero; lifting under binders is
/// depth-based (payloads are shifted in all three namespaces at insertion).
struct SubstLocal<'a> {
    delta: &'a LocalSubst,
    changes: Changes,
    nodes: crate::stats::StatsBatch,
    depth: u32,
    lifted: Lifted<usize>,
    memo: NodeMemo,
}

impl<'a> SubstLocal<'a> {
    #[inline]
    fn new(delta: &'a LocalSubst) -> Self {
        SubstLocal {
            delta,
            changes: Changes::default(),
            nodes: StatsBatch::new(crate::stats::local_subst_nodes),
            depth: 0,
            lifted: Lifted::default(),
            memo: NodeMemo::default(),
        }
    }
}

impl Mapper for SubstLocal<'_> {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "apply_local";

    #[inline(always)]
    fn count_node(&mut self) {
        self.nodes.bump();
    }

    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        Some(&mut self.depth)
    }

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        if v.0 < at.local {
            return None;
        }
        let i = (v.0 - at.local) as usize;
        let n = self.delta.terms.len();
        assert!(
            i < n,
            "kernel invariant violated: local variable {} escapes the substitution's target \
             entries (variables cannot address a context-variable base)",
            v.0
        );
        // terms[0] substitutes the outermost entry; index from the innermost.
        let payload = &self.delta.terms[n - 1 - i];
        if let Term::Var(w) = **payload {
            // A variable lifts to a variable. An *identity* substitution
            // sends this one to itself, and that is common enough to be
            // worth the O(1) test: `t[id]` should share all of `t`, not
            // rebuild it. Any other payload is a change.
            let w = w.0 + at.local;
            return (w != v.0).then(|| Term::var_rc(w));
        }
        Some(self.lifted.at(i, at, payload))
    }

    /// Composition on tails (ch. 02/05): `wk_g^k ∘ δ = wk_g^{δ̂}` and
    /// `· ∘ δ = ·`, where δ is conceptually lifted to the current depth
    /// (source length + local depth).
    ///
    /// δ̂ is read off δ's own weakening: `wk_g ∘ δ` is scoped only when δ
    /// targets a context based at `g`, so that its tail is `wk_g` too
    /// (`term.rs`, [`LocalSubst`]). Against an empty-tailed δ the
    /// composition means nothing, and the length is counted from the binders
    /// passed alone.
    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        let t = match tail {
            SubstTail::Wk { ctx_var, .. } => {
                SubstTail::Wk { len: self.delta.wk_len().unwrap_or(0) + at.local, ctx_var }
            }
            SubstTail::Empty => tail,
        };
        (t != tail).then(|| (t, Vec::new()))
    }

    #[inline(always)]
    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        bounds::skip_type(t, at.local)
    }
    #[inline(always)]
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        bounds::skip_term(t, at.local)
    }
    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
}

/// `t.apply_local(&LocalSubst::id(ctx).shift_local(by).extended(a0)...extended(a_{k-1}))`
/// without constructing `LocalSubst::id(ctx)` (`Term::var_rcs_descending`).
///
/// `args` is ordered outermost-first (`args[0]` replaces variable `k - 1`,
/// `args[k - 1]` replaces variable `0`), matching [`LocalSubst::terms`].
/// For single-argument β-instantiation (`args.len() == 1 && by == 0`), rebuilt
/// nodes pre-populate their [`crate::rc::Head`] non-atomically.
struct InstLocal<'a> {
    args: &'a [Rc<Term>],
    wk_len: Option<u32>,
    by: u32,
    /// What the one argument's head says of it, for the heads of the
    /// nodes a single-argument β-instantiation rebuilds.
    arg0: bounds::InstArg,
    changes: Changes,
    nodes: crate::stats::StatsBatch,
    depth: u32,
    lifted: Lifted<usize>,
    memo: NodeMemo,
}

impl<'a> InstLocal<'a> {
    #[inline]
    fn new(ctx: CtxShape, by: u32, args: &'a [Rc<Term>]) -> Self {
        let wk_len = match ctx.base {
            CtxBase::Nil => None,
            CtxBase::Var(_) => Some(ctx.len + by),
        };
        let arg0 = if args.len() == 1 && by == 0 {
            bounds::InstArg::of(&args[0])
        } else {
            bounds::InstArg::UNKNOWN
        };
        InstLocal {
            args,
            wk_len,
            by,
            arg0,
            changes: Changes::default(),
            nodes: StatsBatch::new(crate::stats::local_subst_nodes),
            depth: 0,
            lifted: Lifted::default(),
            memo: NodeMemo::default(),
        }
    }
}

impl Mapper for InstLocal<'_> {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "inst_local";

    #[inline(always)]
    fn count_node(&mut self) {
        self.nodes.bump();
    }

    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        Some(&mut self.depth)
    }

    #[inline]
    fn build_ty(&self, orig: &Rc<Type>, mapped: Type, at: Depths) -> Rc<Type> {
        if self.args.len() == 1 && self.by == 0 {
            return bounds::build_inst_ty(orig, mapped, at.local, at.global, &self.arg0);
        }
        Rc::new(mapped)
    }

    #[inline]
    fn build_tm(&self, orig: &Rc<Term>, mapped: Term, at: Depths) -> Rc<Term> {
        if self.args.len() == 1 && self.by == 0 {
            return bounds::build_inst_tm(orig, mapped, at.local, at.global, &self.arg0);
        }
        mapped.into_rc()
    }

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        if v.0 < at.local {
            return None;
        }
        let i = (v.0 - at.local) as usize;
        let k = self.args.len();
        if i < k {
            let payload = &self.args[k - 1 - i];
            if let Term::Var(w) = **payload {
                let w = w.0 + at.local;
                return (w != v.0).then(|| Term::var_rc(w));
            }
            return Some(self.lifted.at(i, at, payload));
        }
        let w = v.0 - (k as u32) + self.by;
        (w != v.0).then(|| Term::var_rc(w))
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        let t = match tail {
            SubstTail::Wk { ctx_var, .. } => {
                SubstTail::Wk { len: self.wk_len.unwrap_or(0) + at.local, ctx_var }
            }
            SubstTail::Empty => tail,
        };
        (t != tail).then(|| (t, Vec::new()))
    }

    #[inline(always)]
    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        if self.by == self.args.len() as u32 {
            bounds::skip_type_window(t, at.local, self.by)
        } else {
            bounds::skip_type(t, at.local)
        }
    }

    #[inline(always)]
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        if self.by == self.args.len() as u32 {
            bounds::skip_term_window(t, at.local, self.by)
        } else {
            bounds::skip_term(t, at.local)
        }
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
}

/// `t[s/x]` read `by` binders further out: `t` is scoped in `Γ, x`, the
/// payload `s` in `Γ, Δ` with `|Δ| = by`, and so is the result — `x` becomes
/// `s` and every variable of `Γ` is weakened past `Δ`. It is
/// `t.apply_local(&id(Γ).shift_local(by).extended(s))`, without needing `Γ`
/// to build the identity: the derived schemas that instantiate a binder of
/// their own former (`DVec`'s family at `inl ⟨⟩`/`inr j`, `dnth`'s at `e i`)
/// are built from syntax alone, as `nth` is (`term.rs`).
///
/// Tails move as [`SubstLocal`]'s would: the source loses `x` and gains
/// `Δ`, so a tail's length changes by `by - 1`; its base does not move.
struct InstTop<'a> {
    payload: &'a Term,
    by: u32,
    changes: Changes,
    nodes: crate::stats::StatsBatch,
    depth: u32,
    /// The payload as a node, made at its first occurrence.
    node: Option<Rc<Term>>,
    lifted: Lifted<()>,
    memo: NodeMemo,
}

impl<'a> InstTop<'a> {
    #[inline]
    fn new(payload: &'a Term, by: u32) -> Self {
        InstTop {
            payload,
            by,
            changes: Changes::default(),
            nodes: StatsBatch::new(crate::stats::local_subst_nodes),
            depth: 0,
            node: None,
            lifted: Lifted::default(),
            memo: NodeMemo::default(),
        }
    }
}

impl Mapper for InstTop<'_> {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "inst_top";

    #[inline(always)]
    fn count_node(&mut self) {
        self.nodes.bump();
    }

    #[inline(always)]
    fn sub_depth(&mut self) -> Option<&mut u32> {
        Some(&mut self.depth)
    }

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        if v.0 < at.local {
            return None;
        }
        if v.0 == at.local {
            let node = self.node.get_or_insert_with(|| self.payload.clone().into_rc());
            return Some(self.lifted.at((), at, node));
        }
        // `by == 1` keeps Γ's variables where they were.
        let w = v.0 - 1 + self.by;
        (w != v.0).then(|| Term::var_rc(w))
    }

    fn tail(&mut self, tail: SubstTail, _at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        let t = match tail {
            SubstTail::Empty => tail,
            SubstTail::Wk { len, ctx_var } => SubstTail::Wk { len: len - 1 + self.by, ctx_var },
        };
        (t != tail).then(|| (t, Vec::new()))
    }

    #[inline(always)]
    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        bounds::skip_type(t, at.local)
    }
    #[inline(always)]
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        bounds::skip_term(t, at.local)
    }
    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
}

/// Abstraction over a **term**: every occurrence of `pat` becomes the fresh
/// innermost variable `z` (`docs/elaborator/goal-motive-synthesis-design.md` §3).
///
/// The inverse of [`SubstLocal`] at a singleton, and the operation a
/// dependent motive is: `T.abstract_local(s)` is a type over `Γ, z` whose
/// `[s/z]` instance is `T` again — *whatever* subset of the occurrences the
/// walk found, because it only ever replaces a position that literally held
/// `s`. That is why the traversal may be as syntactic as it likes and the
/// eliminator's obligation still holds.
///
/// "Occurrence" is `==` on de Bruijn terms, which is α-equality here — the
/// same decision, for the same reasons, as [`crate::term`]'s neighbour in
/// `elab`'s anti-unifier: no conversion call, so this is linear and its
/// failure (finding nothing) is a fact rather than a fuel accident.
struct AbstractLocal<'a> {
    /// The patterns and what each occurrence becomes. The replacement is `z`
    /// itself for the plain abstraction, and a term *containing* `z` for the
    /// caller that abstracts a field out of the value that carries it.
    /// Several patterns because one abstraction may have to catch a term the
    /// goal spells two ways, and catching only one of them is worse than
    /// catching neither.
    pats: &'a [(Term, Term)],
    /// `witness[k]` is `pats` weakened past `k` further local binders, `pat`
    /// and `rep` alike: the walk reads the goal as it stands, scoped in `Γ`,
    /// where `pat` is scoped, and what it builds is scoped in `Γ, z`, where
    /// `rep` is. Memoized: the walk asks at every node.
    witness: Vec<Vec<(Term, Term)>>,
    /// The same below binders of the global or universe context too (a code
    /// eliminator's branches, `letbox`'s body, a context abstraction), keyed
    /// by all three depths: there `pat` and `rep` are also weakened past
    /// those binders, or a pattern mentioning a global variable would match
    /// (and capture) the one the binder shifted onto its index.
    witness_under: Vec<(Depths, Vec<(Term, Term)>)>,
    /// Occurrences replaced — the caller's "did this find anything".
    hits: u64,
    /// Which occurrences to replace, 1-based in traversal order, when the
    /// caller selects (`elab`'s `rewrite(h, e, at := …)`); `None` replaces
    /// every one. An occurrence passed over is descended into like any other
    /// node, which finds nothing: a term does not contain itself.
    select: Option<&'a [u32]>,
    /// Occurrences met, replaced or not — what a selection is numbered by.
    seen: u32,
    changes: Changes,
    /// The shared-node memo, when nothing is selected: then a node's result
    /// is a function of the node and the depths, and a goal that shares a
    /// subterm is abstracted once per depth, not once per path to it
    /// (`docs/surveys/mengine-survey.md` §4.2). A selection numbers occurrences by
    /// path, so it walks the tree.
    memo: Option<NodeMemo>,
    /// Whether every pattern mentions a variable of `Γ`. An occurrence under
    /// `k` binders then mentions a variable past them, so a subtree that
    /// mentions none ([`bounds::skip_type`]) holds no occurrence, and making
    /// room for `z` does not change it either: it is returned as it is.
    open_pats: bool,
}

impl<'a> AbstractLocal<'a> {
    fn new(pats: &'a [(Term, Term)], select: Option<&'a [u32]>) -> AbstractLocal<'a> {
        let open_pats = pats
            .iter()
            .all(|(pat, _)| bounds::term_local_use(&Rc::new(pat.clone())).bound > 0);
        AbstractLocal {
            pats,
            witness: Vec::new(),
            witness_under: Vec::new(),
            hits: 0,
            select,
            seen: 0,
            changes: Changes::default(),
            // A selection numbers occurrences by path, so it walks the tree.
            memo: select.is_none().then(NodeMemo::default),
            open_pats,
        }
    }
}

impl Mapper for AbstractLocal<'_> {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "abstract_local";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        self.memo.as_mut()
    }

    // The walk makes room for `z` as it goes ([`ShiftLocal`] by one) rather
    // than walking a weakened copy of the goal: one traversal and one
    // result, and nothing built for the parts it can skip.
    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        (v.0 >= at.local).then(|| Term::var_rc(v.0 + 1))
    }

    fn tail(&mut self, tail: SubstTail, _at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        match tail {
            SubstTail::Empty => None,
            SubstTail::Wk { len, ctx_var } => Some((SubstTail::Wk { len: len + 1, ctx_var }, Vec::new())),
        }
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        self.open_pats && bounds::skip_type(t, at.local)
    }
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        self.open_pats && bounds::skip_term(t, at.local)
    }

    fn pre_tm(&mut self, t: &Rc<Term>, at: Depths) -> Option<Term> {
        // Most nodes are not an occurrence, and the head of an application
        // spine says so without weakening anything: the patterns are only
        // weakened past the binders over a node that could be one. A walk
        // under `k` binders would otherwise copy every pattern `k` times,
        // which for a large test deep in a type is the whole cost
        // (`issues/match-arm-coercion-abstracts-both-types.md`).
        if !self.pats.iter().any(|(pat, _)| could_be_weakened(t, pat, at)) {
            return None;
        }
        let row = if at.global == 0 && at.univ == 0 {
            while self.witness.len() as u32 <= at.local {
                let i = self.witness.len() as u32;
                let row = self
                    .pats
                    .iter()
                    .map(|(p, r)| (p.shift_local(i), r.shift_local(i)))
                    .collect();
                self.witness.push(row);
            }
            &self.witness[at.local as usize]
        } else {
            let k = match self.witness_under.iter().position(|(d, _)| *d == at) {
                Some(k) => k,
                None => {
                    let under = |t: &Term, by: u32| {
                        t.shift_local(by).shift_global(at.global).shift_univ(at.univ)
                    };
                    let row = self
                        .pats
                        .iter()
                        .map(|(p, r)| (under(p, at.local), under(r, at.local)))
                        .collect();
                    self.witness_under.push((at, row));
                    self.witness_under.len() - 1
                }
            };
            &self.witness_under[k].1
        };
        let hit = row
            .iter()
            .find(|(pat, _)| **t == *pat)
            .map(|(_, rep)| rep.clone())?;
        self.seen += 1;
        if self.select.is_some_and(|select| !select.contains(&self.seen)) {
            return None;
        }
        self.hits += 1;
        Some(hit)
    }
}

/// Whether `t` could be `pat` weakened past the binders `at`: a necessary
/// condition, read off the two application spines' heads. Weakening keeps
/// every node's form and a spine's length, and keeps a constant or global
/// head as it is outside global and universe binders (below one it renames
/// the free global variables, so there only the form is compared).
fn could_be_weakened(t: &Term, pat: &Term, at: Depths) -> bool {
    fn spine(mut t: &Term) -> (&Term, usize) {
        let mut n = 0;
        while let Term::App { fun, .. } | Term::AppAt { fun, .. } = t {
            t = fun;
            n += 1;
        }
        (t, n)
    }
    if std::mem::discriminant(t) != std::mem::discriminant(pat) {
        return false;
    }
    let ((th, tn), (ph, pn)) = (spine(t), spine(pat));
    if tn != pn || std::mem::discriminant(th) != std::mem::discriminant(ph) {
        return false;
    }
    match (th, ph) {
        (Term::GlobalTm { var: a, .. }, Term::GlobalTm { var: b, .. }) if at.global == 0 && at.univ == 0 => a == b,
        _ => true,
    }
}

/// [`Type::mentions_local`]: [`AbstractLocal`]'s walk with nothing built.
/// It crosses the binders that one crosses and compares the same weakened
/// patterns at the same nodes ([`AbstractLocal::pre_tm`], whose answer it
/// drops), so it finds an occurrence exactly when that one would; once it
/// has, every subtree left is skipped.
struct OccursLocal<'a> {
    find: AbstractLocal<'a>,
    changes: Changes,
    /// Never changes anything, so the memo only records which shared nodes
    /// were walked: a second path to one at the same depths stops there.
    memo: NodeMemo,
}

impl Mapper for OccursLocal<'_> {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "mentions_local";
    // A skip after the first hit is a stop, not a claim about the subtree;
    // and the walk changes nothing anywhere, skipped or not.
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        self.find.hits > 0 || self.find.skip_ty(t, at)
    }
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        self.find.hits > 0 || self.find.skip_tm(t, at)
    }

    fn pre_tm(&mut self, t: &Rc<Term>, at: Depths) -> Option<Term> {
        if self.find.hits == 0 {
            let _ = self.find.pre_tm(t, at);
        }
        None
    }
}

/// Collects [`Type::root_terms`]: a mapper that changes nothing and only
/// looks, through [`Mapper::pre_tm`], at the nodes under no binder.
struct RootTerms {
    out: Vec<Rc<Term>>,
    changes: Changes,
    /// Never changes anything, so its memo only records which shared nodes
    /// were walked: a second path to one stops there.
    memo: NodeMemo,
}

impl Mapper for RootTerms {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "root_terms";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }

    fn pre_tm(&mut self, t: &Rc<Term>, at: Depths) -> Option<Term> {
        // `pre_tm` runs before the memo is asked, so a shared node is
        // listed only the first time it is met.
        if at == Depths::default() && self.memo.term(&(Rc::as_ptr(t) as usize, at)).is_none() {
            self.out.push(Rc::clone(t));
        }
        None
    }
}

/// Every distinct term node, at any depth: [`Term::distinct_term_nodes`].
struct DistinctTerms {
    out: Vec<Rc<Term>>,
    seen: std::collections::HashSet<usize>,
    changes: Changes,
}

impl Mapper for DistinctTerms {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "distinct_term_nodes";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn pre_tm(&mut self, t: &Rc<Term>, _at: Depths) -> Option<Term> {
        if self.seen.insert(Rc::as_ptr(t) as usize) {
            self.out.push(Rc::clone(t));
        }
        None
    }
}

/// Global substitution `σ` (instantiation form, see [`GlobalSubst`]).
struct SubstGlobal<'a> {
    sigma: &'a GlobalSubst,
    changes: Changes,
    memo: NodeMemo,
}

enum Resolved<'a> {
    /// Bound by a binder passed under during traversal, or a constant: σ
    /// instantiates variables, and a constant is named from the start of Ψ,
    /// below anything σ replaces or renumbers.
    Bound,
    /// Substituted: payload (scoped in the source, at depth zero).
    Payload(&'a GlobalEntry),
    /// In the identity region below the substituted bindings: renumbered.
    Renumber(GlobalVar),
}

impl<'a> SubstGlobal<'a> {
    fn resolve(&self, v: GlobalVar, at: Depths) -> Resolved<'a> {
        let n = self.sigma.entries.len() as u32;
        let Some(i) = v.as_index() else { return Resolved::Bound };
        if i < at.global {
            Resolved::Bound
        } else if i - at.global < n {
            let rel = (i - at.global) as usize;
            Resolved::Payload(&self.sigma.entries[n as usize - 1 - rel])
        } else {
            Resolved::Renumber(GlobalVar::index(i - n))
        }
    }

    /// Base and entry count of a context payload, viewed at the current
    /// depths (only the base variable needs shifting).
    fn ctx_payload_shape(c: &LocalCtx, at: Depths) -> (CtxBase, u32) {
        let base = match c.base {
            CtxBase::Nil => CtxBase::Nil,
            CtxBase::Var(g) => CtxBase::Var(g.shifted(at.global)),
        };
        (base, c.entries.len() as u32)
    }
}

impl Mapper for SubstGlobal<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "apply_global";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }

    // σ replaces the innermost free variables and renumbers the rest: a
    // subtree with no free variable is its own image.
    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        bounds::skip_global_type(t, at.global)
    }
    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        bounds::skip_global_term(t, at.global)
    }

    fn global_ty(&mut self, var: GlobalVar, subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        match self.resolve(var, at) {
            Resolved::Bound => None,
            Resolved::Renumber(v) => Some(Reference::Var(v)),
            Resolved::Payload(GlobalEntry::Ty(t)) => {
                Some(Reference::Payload(t.shift_global(at.global).shift_univ(at.univ).apply_local(subst)))
            }
            Resolved::Payload(_) => panic!(
                "kernel invariant violated: type-level global variable substituted by a \
                 non-type payload"
            ),
        }
    }

    fn global_tm(&mut self, var: GlobalVar, subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        match self.resolve(var, at) {
            Resolved::Bound => None,
            Resolved::Renumber(v) => Some(Reference::Var(v)),
            Resolved::Payload(GlobalEntry::Tm(t)) => {
                Some(Reference::Payload(t.shift_global(at.global).shift_univ(at.univ).apply_local(subst)))
            }
            Resolved::Payload(_) => panic!(
                "kernel invariant violated: term-level global variable substituted by a \
                 non-term payload"
            ),
        }
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        let CtxBase::Var(g) = base else { return None };
        match self.resolve(g, at) {
            Resolved::Bound => None,
            Resolved::Renumber(v) => Some((CtxBase::Var(v), CtxEntries::empty())),
            Resolved::Payload(GlobalEntry::Ctx(c)) => {
                let shifted = c.shift_global(at.global).shift_univ(at.univ);
                Some((shifted.base, shifted.entries))
            }
            Resolved::Payload(_) => panic!(
                "kernel invariant violated: context variable substituted by a non-context \
                 payload"
            ),
        }
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        let SubstTail::Wk { len, ctx_var } = tail else { return None };
        match self.resolve(ctx_var, at) {
            Resolved::Bound => None,
            Resolved::Renumber(v) => Some((SubstTail::Wk { len, ctx_var: v }, Vec::new())),
            Resolved::Payload(GlobalEntry::Ctx(c)) => {
                // wk^k_g becomes the generalized weakening wk^k_{Γ'}: the
                // spliced entries of Γ' sit below the k source entries,
                // so entry j (outermost = 0) is variable k + m' - 1 - j.
                let (base, m_prime) = Self::ctx_payload_shape(c, at);
                let new_tail = match base {
                    CtxBase::Nil => SubstTail::Empty,
                    CtxBase::Var(g) => SubstTail::Wk { len: len + m_prime, ctx_var: g },
                };
                let terms = (0..m_prime)
                    .map(|j| Rc::new(Term::Var(LocalVar(len + m_prime - 1 - j))))
                    .collect();
                Some((new_tail, terms))
            }
            Resolved::Payload(_) => panic!(
                "kernel invariant violated: context variable substituted by a non-context \
                 payload"
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

macro_rules! ops {
    ($ty:ident, $map:ident) => {
        impl $ty {
            /// Apply a universe substitution `φ`.
            pub fn apply_univ(&self, phi: &[Level]) -> $ty {
                $map(self, &mut SubstUniv { phi, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
            }

            /// Instantiate the innermost `phi.len()` universe variables
            /// (`phi[0]` innermost), renumbering deeper variables down.
            pub fn inst_univ(&self, phi: &[Level]) -> $ty {
                $map(self, &mut InstUniv { phi, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
            }

            /// Apply a local substitution `δ` (`self` scoped in δ's target).
            pub fn apply_local(&self, delta: &LocalSubst) -> $ty {
                $map(self, &mut SubstLocal::new(delta), Depths::default())
            }

            /// Apply a global substitution `σ`.
            pub fn apply_global(&self, sigma: &GlobalSubst) -> $ty {
                $map(self, &mut SubstGlobal { sigma, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
            }

            /// `self[s/x]` weakened past `by` binders: `self` is scoped in
            /// `Γ, x`, `s` and the result in `Γ, Δ` with `|Δ| = by`. See
            /// [`InstTop`].
            pub fn inst_top(&self, by: u32, payload: &Term) -> $ty {
                $map(self, &mut InstTop::new(payload, by), Depths::default())
            }

            /// [`Self::inst_top`] below `cutoff` binders that stay fixed:
            /// `self` is scoped in `Γ, x, Θ` with `|Θ| = cutoff`, `s` in
            /// `Γ, Δ`, and the result in `Γ, Δ, Θ` (the Coq formalization's
            /// `⟨rlift ↑⟩ⁿ…[llift (lsingle s)]`). `IWf`'s child index is
            /// instantiated at a shape this way, under its position binder.
            pub fn inst_top_above(&self, by: u32, cutoff: u32, payload: &Term) -> $ty {
                $map(
                    self,
                    &mut InstTop::new(payload, by),
                    Depths { local: cutoff, ..Depths::default() },
                )
            }

            /// Weaken the ambient local context by `by` entries.
            pub fn shift_local(&self, by: u32) -> $ty {
                if by == 0 {
                    return self.clone(); // see §Shifting by zero
                }
                $map(self, &mut ShiftLocal::new(by), Depths::default())
            }

            /// Weaken the local context by `by` entries between existing
            /// binders: the innermost `cutoff` locals stay fixed (the Coq
            /// formalization's `⟨rlift ↑⟩`, iterated). See
            /// [`Self::shift_univ_above`].
            pub fn shift_local_above(&self, by: u32, cutoff: u32) -> $ty {
                if by == 0 {
                    return self.clone(); // see §Shifting by zero
                }
                $map(self, &mut ShiftLocal::new(by), Depths { local: cutoff, ..Depths::default() })
            }

            /// [`Self::shift_local`]'s inverse: `self` scoped in `Γ, Δ` with
            /// `|Δ| = by`, as it is scoped in `Γ` — `None` when it mentions
            /// `Δ`. `Some(s)` exactly when `s.shift_local(by) == *self`.
            pub fn unshift_local(&self, by: u32) -> Option<$ty> {
                if by == 0 {
                    return Some(self.clone()); // see §Shifting by zero
                }
                let mut m = UnshiftLocal::new(by);
                let out = $map(self, &mut m, Depths::default());
                debug_assert!(
                    m.failed || out.shift_local(by) == *self,
                    "unshift_local is not shift_local's inverse (term output suppressed: see CLAUDE.md)"
                );
                (!m.failed).then_some(out)
            }

            /// Weaken the global context by `by` bindings.
            pub fn shift_global(&self, by: u32) -> $ty {
                if by == 0 {
                    return self.clone(); // see §Shifting by zero
                }
                $map(self, &mut ShiftGlobal::new(by), Depths::default())
            }

            /// Weaken the universe context by `by` variables.
            pub fn shift_univ(&self, by: u32) -> $ty {
                if by == 0 {
                    return self.clone(); // see §Shifting by zero
                }
                $map(self, &mut ShiftUniv { by, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
            }

            /// Weaken the universe context by `by` variables *between*
            /// existing binders: the innermost `cutoff` variables stay
            /// fixed, everything above shifts. Used by conversion to view a
            /// recursor motive (scoped in `L, ℓ`) under a branch telescope
            /// (scoped in `L, ℓ⃗` with the motive's own binder still to be
            /// instantiated).
            pub fn shift_univ_above(&self, by: u32, cutoff: u32) -> $ty {
                if by == 0 {
                    return self.clone(); // see §Shifting by zero
                }
                $map(self, &mut ShiftUniv { by, changes: Changes::default(), memo: NodeMemo::default() }, Depths { univ: cutoff, ..Depths::default() })
            }

            /// Weaken the global context by `by` bindings between existing
            /// binders: the innermost `cutoff` bindings stay fixed. See
            /// [`Self::shift_univ_above`]. The new bindings are variables,
            /// so they go in among the variables: the innermost `cutoff`
            /// bindings must all be variables, as every binder's are. (Among
            /// the constants there is nothing to insert: a signature grows
            /// at its end, and no reference moves when it does.)
            pub fn shift_global_above(&self, by: u32, cutoff: u32) -> $ty {
                if by == 0 {
                    return self.clone(); // see §Shifting by zero
                }
                $map(self, &mut ShiftGlobal::new(by), Depths { global: cutoff, ..Depths::default() })
            }

            /// Rename every free global variable through `map`, which sees
            /// and returns indices counted from outside the term; `None` when
            /// the map refused one. See [`ReindexGlobal`].
            pub fn reindex_global(&self, map: &mut dyn FnMut(GlobalRef) -> Option<GlobalRef>) -> Option<$ty> {
                let mut m = ReindexGlobal { map, failed: false, changes: Changes::default(), memo: NodeMemo::default() };
                let out = $map(self, &mut m, Depths::default());
                (!m.failed).then_some(out)
            }
        }
    };
}

ops!(Type, map_type);
ops!(Term, map_term);

/// Weaken an `Rc<Type>` by `by` local entries, preserving node identity when
/// untouched and populating the shifted root's [`Head`].
pub(crate) fn shift_local_ty_rc(ty: &Rc<Type>, by: u32) -> Rc<Type> {
    if by == 0 || bounds::skip_type(ty, 0) {
        return Rc::clone(ty);
    }
    sub_ty(ty, &mut ShiftLocal::new(by), Depths::default())
}

/// Weaken an `Rc<Term>` by `by` local entries, preserving node identity when
/// untouched and populating the shifted root's [`Head`].
pub(crate) fn shift_local_tm_rc(tm: &Rc<Term>, by: u32) -> Rc<Term> {
    if by == 0 || bounds::skip_term(tm, 0) {
        return Rc::clone(tm);
    }
    sub_tm(tm, &mut ShiftLocal::new(by), Depths::default())
}

/// Apply a local substitution `δ` to an `Rc<Type>`, preserving node identity
/// when untouched at the root.
pub(crate) fn apply_local_ty_rc(ty: &Rc<Type>, delta: &LocalSubst) -> Rc<Type> {
    if bounds::skip_type(ty, 0) {
        return Rc::clone(ty);
    }
    sub_ty(ty, &mut SubstLocal::new(delta), Depths::default())
}

/// `ty.apply_local(&LocalSubst::id(ctx).shift_local(by).extended(args...))` on
/// an `Rc<Type>`, preserving node identity when untouched at the root and
/// avoiding constructing `LocalSubst::id(ctx)`.
pub fn inst_local_ty_rc(
    ty: &Rc<Type>,
    ctx: impl Into<CtxShape>,
    by: u32,
    args: &[Rc<Term>],
) -> Rc<Type> {
    debug_assert!(!args.is_empty());
    let mut m = InstLocal::new(ctx.into(), by, args);
    sub_ty(ty, &mut m, Depths::default())
}

/// Owned-`Type` counterpart of [`inst_local_ty_rc`].
pub fn inst_local_ty(
    ty: &Type,
    ctx: impl Into<CtxShape>,
    by: u32,
    args: &[Rc<Term>],
) -> Type {
    debug_assert!(!args.is_empty());
    let mut m = InstLocal::new(ctx.into(), by, args);
    map_type(ty, &mut m, Depths::default())
}

/// Owned-`Term` counterpart of [`inst_local_ty_rc`].
pub(crate) fn inst_local_tm(
    tm: &Term,
    ctx: impl Into<CtxShape>,
    by: u32,
    args: &[Rc<Term>],
) -> Term {
    debug_assert!(!args.is_empty());
    let mut m = InstLocal::new(ctx.into(), by, args);
    map_term(tm, &mut m, Depths::default())
}

impl Type {
    /// Abstract a **term** out of a type: the result is scoped in `Γ, z`
    /// (`z` of the abstracted term's type) with every occurrence of `pat`
    /// replaced by `z`, or `None` when there is no occurrence to replace.
    ///
    /// `None` rather than the constant function, because the two answers are
    /// different *facts* and every caller so far wants to try something else
    /// before settling for the constant one
    /// (`docs/elaborator/goal-motive-synthesis-design.md` §3.2).
    ///
    /// `self` is weakened into `Γ, z` first, so a `pat` occurring under `k`
    /// binders is matched against `pat` weakened by `k + 1` and the variable
    /// planted is `Var(k)`: nothing is captured, and nothing is matched
    /// across a scope this operation does not own (boxed code and the other
    /// foreign-context subtrees are left whole, as for every local operation).
    pub fn abstract_local(&self, pat: &Term) -> Option<Type> {
        self.abstract_local_with(pat, &Term::Var(LocalVar(0)))
    }

    /// [`Self::abstract_local`] over **several** spellings of one term: every
    /// occurrence of every pattern becomes the same `z`.
    ///
    /// One abstraction, not a fold of several: abstracting `a` and then `b`
    /// would bind two variables, and what the caller has is one scrutinee
    /// that the goal spells more than one way (`docs/goal-motive-synthesis-
    /// design.md` §4.4). Catching one spelling and not the other is worse
    /// than catching neither — the arms then face a goal half-specialized.
    pub fn abstract_local_any(&self, pats: &[Term]) -> Option<Type> {
        let z = Term::Var(LocalVar(0));
        let pairs: Vec<(Term, Term)> =
            pats.iter().map(|p| (p.clone(), z.clone())).collect();
        self.abstract_pats(&pairs)
    }

    /// [`Self::abstract_local`] with the planted term given: every occurrence
    /// of `pat` becomes `rep`, which is scoped in `Γ, z` and is expected to
    /// mention `z` (or the result is a constant motive spelled the long way).
    ///
    /// The generality is one caller's, and a real one: a constructor field is
    /// reached from a goal that mentions the *value*, so what abstracting the
    /// field does to that value is rebuild it around `z`
    /// (`docs/elaborator/goal-motive-synthesis-design.md` §5). The `[pat/z]` instance is
    /// then the original only up to `rep[pat/z] ≡ pat` — for that caller,
    /// Σ/Unit-η — which is why this returns a term to be *checked* and not a
    /// proof of anything.
    pub fn abstract_local_with(&self, pat: &Term, rep: &Term) -> Option<Type> {
        self.abstract_pats(&[(pat.clone(), rep.clone())])
    }

    /// [`Self::abstract_local_with`] for several patterns at once, each
    /// planting its own term, all under the one binder `z`: one scrutinee a
    /// goal reaches through several spellings, each rebuilt around `z`. The
    /// `[pat/z]` instance is again the original only up to each
    /// `rep[pat/z] ≡ pat`, so the result is to be checked, not trusted.
    pub fn abstract_local_with_all(&self, pats: &[(Term, Term)]) -> Option<Type> {
        self.abstract_pats(pats)
    }

    /// [`Self::abstract_local`] at **selected** occurrences only: `at` lists
    /// them 1-based, in the order the traversal meets them — left to right
    /// through the goal as written, an application's annotations before its
    /// argument. Also returns how many occurrences there were, which is what
    /// a caller says when a selection names one past the end.
    ///
    /// Still the inverse of the singleton substitution, by the same argument:
    /// every replaced position held `pat`, so `[pat/z]` gives `self` back.
    ///
    /// Several patterns are several spellings of one term, as in
    /// [`Self::abstract_local_any`], numbered together: an occurrence is a
    /// position holding any of them.
    pub fn abstract_local_at(&self, pats: &[Term], at: &[u32]) -> (Option<Type>, u32) {
        let z = Term::Var(LocalVar(0));
        let pats: Vec<(Term, Term)> = pats.iter().map(|p| (p.clone(), z.clone())).collect();
        let mut m = AbstractLocal::new(&pats, Some(at));
        let out = map_type(self, &mut m, Depths::default());
        ((m.hits > 0).then_some(out), m.seen)
    }

    /// Every term node of `self` that sits under no binder of any of the
    /// three namespaces — so is scoped in `self`'s own context — in the order
    /// the traversal meets them (the order [`Self::abstract_local_at`]
    /// numbers by), outermost first. A node's subterms follow it. A shared
    /// node is listed, and walked, once: where the traversal first meets it.
    pub fn root_terms(&self) -> Vec<Rc<Term>> {
        let mut m = RootTerms { out: Vec::new(), changes: Changes::default(), memo: NodeMemo::default() };
        map_type(self, &mut m, Depths::default());
        m.out
    }

    /// Whether [`Self::abstract_local`] would find `pat`: the same
    /// occurrences, by the same walk, but only read. Nothing is built (the
    /// abstraction makes room for `z` under every free local, which is a
    /// copy of most of a type) and the walk stops at the first occurrence.
    /// For a caller that only wants to abstract when there is something to
    /// abstract, and usually finds nothing
    /// (`issues/match-arm-coercion-abstracts-both-types.md`).
    pub fn mentions_local(&self, pat: &Term) -> bool {
        let pats = [(pat.clone(), Term::Var(LocalVar(0)))];
        let mut m = OccursLocal { find: AbstractLocal::new(&pats, None), changes: Changes::default(), memo: NodeMemo::default() };
        let _ = map_type(self, &mut m, Depths::default());
        debug_assert_eq!(m.changes, Changes::default());
        m.find.hits > 0
    }

    fn abstract_pats(&self, pats: &[(Term, Term)]) -> Option<Type> {
        let mut m = AbstractLocal::new(pats, None);
        let out = map_type(self, &mut m, Depths::default());
        (m.hits > 0).then_some(out)
    }
}

impl Term {
    /// Every distinct term node under `self` (by address), at any depth, in
    /// the order a walk first meets them. A diagnostic for sharing: two
    /// entries that are `==` are one value held twice
    /// (`issues/elaborated-let-sharing-lost.md`). It walks the term as a
    /// tree, so it is for small terms only.
    pub fn distinct_term_nodes(&self) -> Vec<Rc<Term>> {
        let mut m = DistinctTerms { out: Vec::new(), seen: Default::default(), changes: Changes::default() };
        let _ = map_term(self, &mut m, Depths::default());
        m.out
    }
}

impl LocalCtx {
    pub fn apply_univ(&self, phi: &[Level]) -> LocalCtx {
        map_ctx(self, &mut SubstUniv { phi, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
    }

    pub fn apply_global(&self, sigma: &GlobalSubst) -> LocalCtx {
        map_ctx(self, &mut SubstGlobal { sigma, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
    }

    pub fn shift_global(&self, by: u32) -> LocalCtx {
        if by == 0 {
            return self.clone(); // see §Shifting by zero
        }
        map_ctx(self, &mut ShiftGlobal::new(by), Depths::default())
    }

    /// [`Self::shift_global`] between existing bindings: the innermost
    /// `cutoff` stay fixed. See [`Type::shift_global_above`].
    pub fn shift_global_above(&self, by: u32, cutoff: u32) -> LocalCtx {
        if by == 0 {
            return self.clone(); // see §Shifting by zero
        }
        map_ctx(self, &mut ShiftGlobal::new(by), Depths { global: cutoff, ..Depths::default() })
    }

    pub fn shift_univ(&self, by: u32) -> LocalCtx {
        if by == 0 {
            return self.clone(); // see §Shifting by zero
        }
        map_ctx(self, &mut ShiftUniv { by, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
    }
}

impl LocalSubst {
    /// The identity substitution `id_Γ = wk^0_Γ`, fully expanded. It reads
    /// only Γ's [`CtxShape`].
    pub fn id(ctx: impl Into<CtxShape>) -> LocalSubst {
    let CtxShape { base, len: m } = ctx.into();
    let tail = match base {
            CtxBase::Nil => SubstTail::Empty,
            CtxBase::Var(g) => SubstTail::Wk { len: m, ctx_var: g },
        };
        // Shared leaves: `|Γ|` refcount increments, not `|Γ|` allocations
        // (`issues/subst-per-call-allocations.md`).
        let terms = Term::var_rcs_descending(m);
        LocalSubst { tail, terms }
    }

    /// `δ, t/x` — extend to one more target entry; `t` is scoped in δ's
    /// source. `LocalSubst::id(gamma).extended(s)` is the β-substitution
    /// `[s/x]` for a body scoped in `Γ, x`.
    pub fn extended(mut self, t: Rc<Term>) -> LocalSubst {
        self.terms.push(t);
        self
    }

    /// Composition `self ∘ other`: `t[self][other] == t[self.compose(other)]`.
    pub fn compose(&self, other: &LocalSubst) -> LocalSubst {
        map_subst(self, &mut SubstLocal::new(other), Depths::default())
    }

    pub fn apply_univ(&self, phi: &[Level]) -> LocalSubst {
        map_subst(self, &mut SubstUniv { phi, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
    }

    pub fn apply_global(&self, sigma: &GlobalSubst) -> LocalSubst {
        map_subst(self, &mut SubstGlobal { sigma, changes: Changes::default(), memo: NodeMemo::default() }, Depths::default())
    }

    pub fn shift_local(&self, by: u32) -> LocalSubst {
        if by == 0 {
            return self.clone(); // see §Shifting by zero
        }
        map_subst(self, &mut ShiftLocal::new(by), Depths::default())
    }

    pub fn shift_global(&self, by: u32) -> LocalSubst {
        if by == 0 {
            return self.clone(); // see §Shifting by zero
        }
        map_subst(self, &mut ShiftGlobal::new(by), Depths::default())
    }
}

// ---------------------------------------------------------------------------
// Free global variables, by subtree
// ---------------------------------------------------------------------------

/// The traversal with a mapper that only looks: it changes nothing and
/// records `1 +` the largest global variable free in what it walks (`0` for
/// none), which is what [`ShiftGlobal`] and [`SubstGlobal`] skip on
/// (`bounds.rs`, §The global namespace). Being the same generic walk those
/// two are, it crosses the binders they cross and reads the subtrees they
/// read, by construction.
///
/// It walks one node: a child that is a term or a type is asked for through
/// the memo ([`bounds::global_bound_term`]), which answers from the child's
/// head or by running this on the child, and the child's bound is read from outside
/// the global binders between it and the node.
struct GlobalBound {
    bound: u32,
    changes: Changes,
}

impl GlobalBound {
    fn see(&mut self, v: GlobalVar, at: Depths) {
        if let Some(i) = v.as_index() {
            if i >= at.global {
                self.bound = self.bound.max(i - at.global + 1);
            }
        }
    }
}

impl Mapper for GlobalBound {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "free_global_bound";
    // Its "skips" are memo reads, not claims that a walk would change
    // nothing: there is nothing to verify by walking again.
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.see(var, at);
        None
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.see(var, at);
        None
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        if let CtxBase::Var(g) = base {
            self.see(g, at);
        }
        None
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        if let SubstTail::Wk { ctx_var, .. } = tail {
            self.see(ctx_var, at);
        }
        None
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        self.bound = self.bound.max(bounds::global_bound_type(t).saturating_sub(at.global));
        true
    }

    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        self.bound = self.bound.max(bounds::global_bound_term(t).saturating_sub(at.global));
        true
    }
}

/// One node's walk for [`bounds::global_bound_term`]; call that instead.
pub(crate) fn free_global_bound_term(t: &Term) -> u32 {
    let mut m = GlobalBound { bound: 0, changes: Changes::default() };
    let _ = map_term(t, &mut m, Depths::default());
    debug_assert_eq!(m.changes, Changes::default());
    m.bound
}

/// One node's walk for [`bounds::global_bound_type`]; call that instead.
pub(crate) fn free_global_bound_type(t: &Type) -> u32 {
    let mut m = GlobalBound { bound: 0, changes: Changes::default() };
    let _ = map_type(t, &mut m, Depths::default());
    debug_assert_eq!(m.changes, Changes::default());
    m.bound
}

/// `1 +` the largest global **variable** free in `t`, `0` when it mentions
/// none: constants are not variables. A term or type with bound `0` is
/// closed in Ψ's variables, which is what a committed binding's parts are
/// ([`crate::term::GlobalCtx::commit`]) and what makes `shift_global` and
/// `apply_global` the identity on it.
pub fn global_var_bound_tm(t: &Rc<Term>) -> u32 {
    bounds::global_bound_term(t)
}

/// [`global_var_bound_tm`] for a type.
pub fn global_var_bound_ty(t: &Rc<Type>) -> u32 {
    bounds::global_bound_type(t)
}

/// Read-only DAG walk collecting every absolute Ψ position referenced free by
/// `t` in a global scope of length `scope` (constants at their position, free
/// global variables at `scope - 1 - index`).
///
/// Unlike [`Term::reindex_global`], this skips already-visited shared `Rc`
/// nodes keyed only on `(ptr, at.global)` — and on `ptr` alone whenever
/// `global_bound == 0` — so a shared type/term occurring across many local or
/// universe binder depths is scanned once, with zero syntax allocation.
struct GlobalPositions {
    scope: usize,
    found: crate::value::PtrMap<usize, ()>,
    visited_const: crate::value::PtrMap<usize, ()>,
    visited_open: crate::value::PtrMap<(usize, u32), ()>,
    changes: Changes,
}

impl GlobalPositions {
    #[inline]
    fn see(&mut self, v: GlobalVar, at: Depths) {
        let pos = match v.view() {
            crate::term::GlobalRef::Var(i) => {
                if i < at.global {
                    return;
                }
                self.scope.checked_sub(1 + (i - at.global) as usize)
            }
            crate::term::GlobalRef::Const(p) => Some(p as usize),
        };
        if let Some(p) = pos {
            self.found.insert(p, ());
        }
    }
}

impl Mapper for GlobalPositions {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "global_positions";
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.see(var, at);
        None
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.see(var, at);
        None
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        if let CtxBase::Var(g) = base {
            self.see(g, at);
        }
        None
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        if let SubstTail::Wk { ctx_var, .. } = tail {
            self.see(ctx_var, at);
        }
        None
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        if Rc::strong_count(t) <= 1 {
            return false;
        }
        let ptr = Rc::as_ptr(t) as usize;
        if bounds::global_bound_type(t) == 0 {
            self.visited_const.insert(ptr, ()).is_some()
        } else {
            self.visited_open.insert((ptr, at.global), ()).is_some()
        }
    }

    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        if Rc::strong_count(t) <= 1 {
            return false;
        }
        let ptr = Rc::as_ptr(t) as usize;
        if bounds::global_bound_term(t) == 0 {
            self.visited_const.insert(ptr, ()).is_some()
        } else {
            self.visited_open.insert((ptr, at.global), ()).is_some()
        }
    }
}

/// Sorted, deduplicated absolute Ψ positions referenced free by `t` in a global
/// context of length `scope`.
pub fn global_positions_tm(t: &Term, scope: usize) -> Vec<usize> {
    let mut m = GlobalPositions {
        scope,
        found: crate::value::PtrMap::default(),
        visited_const: crate::value::PtrMap::default(),
        visited_open: crate::value::PtrMap::default(),
        changes: Changes::default(),
    };
    let _ = map_term_opt(t, &mut m, Depths::default());
    debug_assert_eq!(m.changes, Changes::default());
    let mut out: Vec<usize> = m.found.into_keys().collect();
    out.sort_unstable();
    out
}

/// Sorted, deduplicated absolute Ψ positions referenced free by `t` in a global
/// context of length `scope`.
pub fn global_positions_ty(t: &Type, scope: usize) -> Vec<usize> {
    let mut m = GlobalPositions {
        scope,
        found: crate::value::PtrMap::default(),
        visited_const: crate::value::PtrMap::default(),
        visited_open: crate::value::PtrMap::default(),
        changes: Changes::default(),
    };
    let _ = map_type_opt(t, &mut m, Depths::default());
    debug_assert_eq!(m.changes, Changes::default());
    let mut out: Vec<usize> = m.found.into_keys().collect();
    out.sort_unstable();
    out
}

/// Collector of free local variable positions (0 = outermost) in a context of
/// length `found.len()`.
struct LocalPositions<'a> {
    found: &'a mut [bool],
    visited: crate::value::PtrMap<(usize, u32), ()>,
    changes: Changes,
}

impl Mapper for LocalPositions<'_> {
    const LOCAL_OP: bool = true;
    const NAME: &'static str = "local_positions";
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn local_var(&mut self, v: LocalVar, at: Depths) -> Option<Rc<Term>> {
        if v.0 >= at.local {
            let db = (v.0 - at.local) as usize;
            let n = self.found.len();
            if db < n {
                self.found[n - 1 - db] = true;
            }
        }
        None
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        if bounds::skip_type(t, at.local) {
            return true;
        }
        Rc::strong_count(t) > 1
            && self.visited.insert((Rc::as_ptr(t) as usize, at.local), ()).is_some()
    }

    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        if bounds::skip_term(t, at.local) {
            return true;
        }
        Rc::strong_count(t) > 1
            && self.visited.insert((Rc::as_ptr(t) as usize, at.local), ()).is_some()
    }
}

/// Prune unused local context entries from a closed-base lifted `(gamma, ty, body)`
/// triple, returning `(gamma', ty', body', call_subst)` where `call_subst` maps
/// `gamma'` back into `gamma` (`ty'[call_subst] == ty`, `body'[call_subst] == body`).
/// Returns `None` if `gamma` has a non-empty base or every entry is referenced.
pub fn prune_local_ctx(
    gamma: &LocalCtx,
    ty: &Type,
    body: &Term,
) -> Option<(LocalCtx, Type, Term, LocalSubst)> {
    if gamma.base != CtxBase::Nil || gamma.is_empty() {
        return None;
    }
    let n = gamma.len();
    let mut keep = vec![false; n];
    {
        let mut m = LocalPositions {
            found: &mut keep,
            visited: crate::value::PtrMap::default(),
            changes: Changes::default(),
        };
        let _ = map_type_opt(ty, &mut m, Depths::default());
        let _ = map_term_opt(body, &mut m, Depths::default());
        debug_assert_eq!(m.changes, Changes::default());
    }
    for p in (0..n).rev() {
        if keep[p] {
            let entry = gamma.entries.get(p).expect("index in range");
            let mut m = LocalPositions {
                found: &mut keep[..p],
                visited: crate::value::PtrMap::default(),
                changes: Changes::default(),
            };
            let _ = map_type_opt(&entry.ty, &mut m, Depths::default());
            debug_assert_eq!(m.changes, Changes::default());
        }
    }
    let kept: Vec<usize> = (0..n).filter(|&p| keep[p]).collect();
    if kept.len() == n {
        return None;
    }
    let m = kept.len();
    let mut pos_to_new: Vec<Option<usize>> = vec![None; n];
    for (k, &p) in kept.iter().enumerate() {
        pos_to_new[p] = Some(k);
    }
    let zero = Rc::new(Term::Zero);
    let mut new_entries = Vec::with_capacity(m);
    for (k, &p) in kept.iter().enumerate() {
        let entry = gamma.entries.get(p).expect("index in range");
        let prefix_prune = LocalSubst {
            tail: SubstTail::Empty,
            terms: (0..p)
                .map(|q| match pos_to_new[q] {
                    Some(j) => Term::var_rc((k - 1 - j) as u32),
                    None => Rc::clone(&zero),
                })
                .collect(),
        };
        let new_ty = Rc::new(entry.ty.apply_local(&prefix_prune));
        new_entries.push(crate::term::CtxEntry { ty: new_ty, level: entry.level.clone() });
    }
    let full_prune = LocalSubst {
        tail: SubstTail::Empty,
        terms: (0..n)
            .map(|q| match pos_to_new[q] {
                Some(j) => Term::var_rc((m - 1 - j) as u32),
                None => Rc::clone(&zero),
            })
            .collect(),
    };
    let new_ty = ty.apply_local(&full_prune);
    let new_body = body.apply_local(&full_prune);
    let call_subst = LocalSubst {
        tail: SubstTail::Empty,
        terms: kept
            .iter()
            .map(|&p| Term::var_rc((n - 1 - p) as u32))
            .collect(),
    };
    Some((LocalCtx::from_vec(CtxBase::Nil, new_entries), new_ty, new_body, call_subst))
}

/// Why a [`GlobalPositionCollector`] pass rejected a payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalPositionError {
    /// A closed (constants-only) payload contained a free `GlobalRef::Var`.
    FreeVar,
    /// A free `GlobalRef::Var` exceeded the payload's global scope length.
    OutOfScope,
}

/// Cross-binding, zero-allocation DAG walker that collects every absolute Ψ
/// position referenced free across many types, terms, and bindings borrowing
/// from one lifetime `'a` (e.g. a `ModuleDelta` during `dependency_references`).
///
/// Shared `Rc` nodes that contain only `GlobalRef::Const`s (and bound
/// `GlobalRef::Var`s) are walked at most once across the entire collector
/// regardless of binding scope, without cloning any `Rc` or rebuilding any
/// syntax tree.
pub struct GlobalPositionCollector<'a> {
    found: crate::value::PtrMap<usize, ()>,
    /// Shared `(ptr, at.global)` nodes already walked and proven free of free
    /// `GlobalRef::Var`s at that global binder depth.
    visited_const: crate::value::PtrMap<(usize, u32), ()>,
    /// Shared `(ptr, scope, at.global)` nodes already walked with free
    /// `GlobalRef::Var`s at outer global length `scope`.
    visited_open: crate::value::PtrMap<(usize, usize, u32), ()>,
    /// Keys inserted into `visited_const` during an in-flight constant-only
    /// pass, rolled back if a free `GlobalRef::Var` is encountered.
    staged_const: Vec<(usize, u32)>,
    /// Keys inserted into `visited_open` during an in-flight scoped pass,
    /// rolled back if an out-of-scope variable is encountered.
    staged_open: Vec<(usize, usize, u32)>,
    /// Newly discovered positions added during the current pass, rolled back
    /// if the pass returns an error so failed calls leave `found` untouched.
    staged_found: Vec<usize>,
    _borrow: std::marker::PhantomData<&'a ()>,
}

struct CollectConst<'c, 'a> {
    collector: &'c mut GlobalPositionCollector<'a>,
    saw_free_var: bool,
    changes: Changes,
}

impl CollectConst<'_, '_> {
    #[inline]
    fn see(&mut self, v: GlobalVar, at: Depths) {
        if self.saw_free_var {
            return;
        }
        match v.view() {
            crate::term::GlobalRef::Var(i) if i < at.global => {}
            crate::term::GlobalRef::Var(_) => {
                self.saw_free_var = true;
            }
            crate::term::GlobalRef::Const(p) => {
                let pos = p as usize;
                if self.collector.found.insert(pos, ()).is_none() {
                    self.collector.staged_found.push(pos);
                }
            }
        }
    }
}

impl Mapper for CollectConst<'_, '_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "collect_const_positions";
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.see(var, at);
        None
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.see(var, at);
        None
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        if let CtxBase::Var(g) = base {
            self.see(g, at);
        }
        None
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        if let SubstTail::Wk { ctx_var, .. } = tail {
            self.see(ctx_var, at);
        }
        None
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        if self.saw_free_var {
            return true;
        }
        if Rc::strong_count(t) <= 1 {
            return false;
        }
        let key = (Rc::as_ptr(t) as usize, at.global);
        if self.collector.visited_const.insert(key, ()).is_some() {
            true
        } else {
            self.collector.staged_const.push(key);
            false
        }
    }

    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        if self.saw_free_var || matches!(**t, Term::Var(_)) {
            return true;
        }
        if Rc::strong_count(t) <= 1 {
            return false;
        }
        let key = (Rc::as_ptr(t) as usize, at.global);
        if self.collector.visited_const.insert(key, ()).is_some() {
            true
        } else {
            self.collector.staged_const.push(key);
            false
        }
    }
}

struct CollectScoped<'c, 'a> {
    collector: &'c mut GlobalPositionCollector<'a>,
    scope: usize,
    out_of_scope: bool,
    changes: Changes,
}

impl CollectScoped<'_, '_> {
    #[inline]
    fn see(&mut self, v: GlobalVar, at: Depths) {
        if self.out_of_scope {
            return;
        }
        match v.view() {
            crate::term::GlobalRef::Var(i) => {
                if i < at.global {
                    return;
                }
                match self.scope.checked_sub(1 + (i - at.global) as usize) {
                    Some(p) => {
                        if self.collector.found.insert(p, ()).is_none() {
                            self.collector.staged_found.push(p);
                        }
                    }
                    None => {
                        self.out_of_scope = true;
                    }
                }
            }
            crate::term::GlobalRef::Const(p) => {
                let pos = p as usize;
                if self.collector.found.insert(pos, ()).is_none() {
                    self.collector.staged_found.push(pos);
                }
            }
        }
    }
}

impl Mapper for CollectScoped<'_, '_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "collect_scoped_positions";
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn global_ty(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Type>> {
        self.see(var, at);
        None
    }

    fn global_tm(&mut self, var: GlobalVar, _subst: &LocalSubst, at: Depths) -> Option<Reference<Term>> {
        self.see(var, at);
        None
    }

    fn ctx_base(&mut self, base: CtxBase, at: Depths) -> Option<(CtxBase, CtxEntries)> {
        if let CtxBase::Var(g) = base {
            self.see(g, at);
        }
        None
    }

    fn tail(&mut self, tail: SubstTail, at: Depths) -> Option<(SubstTail, Vec<Rc<Term>>)> {
        if let SubstTail::Wk { ctx_var, .. } = tail {
            self.see(ctx_var, at);
        }
        None
    }

    fn skip_ty(&mut self, t: &Rc<Type>, at: Depths) -> bool {
        if self.out_of_scope {
            return true;
        }
        if Rc::strong_count(t) <= 1 {
            return false;
        }
        let ptr = Rc::as_ptr(t) as usize;
        if self.collector.visited_const.contains_key(&(ptr, at.global)) {
            return true;
        }
        let key = (ptr, self.scope, at.global);
        if self.collector.visited_open.insert(key, ()).is_some() {
            true
        } else {
            self.collector.staged_open.push(key);
            false
        }
    }

    fn skip_tm(&mut self, t: &Rc<Term>, at: Depths) -> bool {
        if self.out_of_scope || matches!(**t, Term::Var(_)) {
            return true;
        }
        if Rc::strong_count(t) <= 1 {
            return false;
        }
        let ptr = Rc::as_ptr(t) as usize;
        if self.collector.visited_const.contains_key(&(ptr, at.global)) {
            return true;
        }
        let key = (ptr, self.scope, at.global);
        if self.collector.visited_open.insert(key, ()).is_some() {
            true
        } else {
            self.collector.staged_open.push(key);
            false
        }
    }
}

impl Default for GlobalPositionCollector<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> GlobalPositionCollector<'a> {
    pub fn new() -> Self {
        Self {
            found: crate::value::PtrMap::default(),
            visited_const: crate::value::PtrMap::default(),
            visited_open: crate::value::PtrMap::default(),
            staged_const: Vec::new(),
            staged_open: Vec::new(),
            staged_found: Vec::new(),
            _borrow: std::marker::PhantomData,
        }
    }

    fn run_const(&mut self, walk: impl FnOnce(&mut CollectConst<'_, 'a>)) -> Result<(), GlobalPositionError> {
        self.staged_const.clear();
        self.staged_found.clear();
        let mut m = CollectConst { collector: self, saw_free_var: false, changes: Changes::default() };
        walk(&mut m);
        debug_assert_eq!(m.changes, Changes::default());
        let failed = m.saw_free_var;
        if failed {
            for k in self.staged_const.drain(..) {
                self.visited_const.remove(&k);
            }
            for p in self.staged_found.drain(..) {
                self.found.remove(&p);
            }
            Err(GlobalPositionError::FreeVar)
        } else {
            self.staged_const.clear();
            self.staged_found.clear();
            Ok(())
        }
    }

    fn run_scoped(&mut self, scope: usize, walk: impl FnOnce(&mut CollectScoped<'_, 'a>)) -> Result<(), GlobalPositionError> {
        self.staged_open.clear();
        self.staged_found.clear();
        let mut m = CollectScoped { collector: self, scope, out_of_scope: false, changes: Changes::default() };
        walk(&mut m);
        debug_assert_eq!(m.changes, Changes::default());
        let failed = m.out_of_scope;
        if failed {
            for k in self.staged_open.drain(..) {
                self.visited_open.remove(&k);
            }
            for p in self.staged_found.drain(..) {
                self.found.remove(&p);
            }
            Err(GlobalPositionError::OutOfScope)
        } else {
            self.staged_open.clear();
            self.staged_found.clear();
            Ok(())
        }
    }

    /// Record an explicit absolute Ψ position directly.
    #[inline]
    pub fn insert_position(&mut self, pos: usize) {
        self.found.insert(pos, ());
    }

    pub fn collect_closed_ty_rc(&mut self, t: &'a Rc<Type>) -> Result<(), GlobalPositionError> {
        self.run_const(|m| {
            let _ = sub_ty_opt(t, m, Depths::default());
        })
    }

    pub fn collect_closed_tm_rc(&mut self, t: &'a Rc<Term>) -> Result<(), GlobalPositionError> {
        self.run_const(|m| {
            let _ = sub_tm_opt(t, m, Depths::default());
        })
    }

    pub fn collect_closed_ty(&mut self, t: &'a Type) -> Result<(), GlobalPositionError> {
        self.run_const(|m| {
            let _ = map_type_opt(t, m, Depths::default());
        })
    }

    pub fn collect_closed_tm(&mut self, t: &'a Term) -> Result<(), GlobalPositionError> {
        self.run_const(|m| {
            let _ = map_term_opt(t, m, Depths::default());
        })
    }

    pub fn collect_ty_rc(&mut self, scope: usize, t: &'a Rc<Type>) -> Result<(), GlobalPositionError> {
        match self.collect_closed_ty_rc(t) {
            Ok(()) => Ok(()),
            Err(GlobalPositionError::FreeVar) => self.run_scoped(scope, |m| {
                let _ = sub_ty_opt(t, m, Depths::default());
            }),
            Err(e) => Err(e),
        }
    }

    pub fn collect_tm_rc(&mut self, scope: usize, t: &'a Rc<Term>) -> Result<(), GlobalPositionError> {
        match self.collect_closed_tm_rc(t) {
            Ok(()) => Ok(()),
            Err(GlobalPositionError::FreeVar) => self.run_scoped(scope, |m| {
                let _ = sub_tm_opt(t, m, Depths::default());
            }),
            Err(e) => Err(e),
        }
    }

    pub fn collect_ty(&mut self, scope: usize, t: &'a Type) -> Result<(), GlobalPositionError> {
        match self.collect_closed_ty(t) {
            Ok(()) => Ok(()),
            Err(GlobalPositionError::FreeVar) => self.run_scoped(scope, |m| {
                let _ = map_type_opt(t, m, Depths::default());
            }),
            Err(e) => Err(e),
        }
    }

    pub fn collect_tm(&mut self, scope: usize, t: &'a Term) -> Result<(), GlobalPositionError> {
        match self.collect_closed_tm(t) {
            Ok(()) => Ok(()),
            Err(GlobalPositionError::FreeVar) => self.run_scoped(scope, |m| {
                let _ = map_term_opt(t, m, Depths::default());
            }),
            Err(e) => Err(e),
        }
    }

    pub fn collect_binding(&mut self, scope: usize, b: &'a GlobalBinding) -> Result<(), GlobalPositionError> {
        let at = Depths::default();
        let res = self.run_const(|m| match b {
            GlobalBinding::Ctx => {}
            GlobalBinding::Ty { ctx, .. } => {
                let _ = map_ctx_opt(ctx, m, at);
            }
            GlobalBinding::Tm { ctx, ty, body, .. } => {
                let _ = map_ctx_opt(ctx, m, at);
                let _ = sub_ty_opt(ty, m, at);
                if let Some(body) = body {
                    let _ = sub_tm_opt(body, m, at);
                }
            }
        });
        match res {
            Ok(()) => Ok(()),
            Err(GlobalPositionError::FreeVar) => self.run_scoped(scope, |m| match b {
                GlobalBinding::Ctx => {}
                GlobalBinding::Ty { ctx, .. } => {
                    let _ = map_ctx_opt(ctx, m, at);
                }
                GlobalBinding::Tm { ctx, ty, body, .. } => {
                    let _ = map_ctx_opt(ctx, m, at);
                    let _ = sub_ty_opt(ty, m, at);
                    if let Some(body) = body {
                        let _ = sub_tm_opt(body, m, at);
                    }
                }
            }),
            Err(e) => Err(e),
        }
    }

    /// Sorted, deduplicated absolute Ψ positions collected across all visits.
    pub fn into_positions(self) -> Vec<usize> {
        let mut out: Vec<usize> = self.found.into_keys().collect();
        out.sort_unstable();
        out
    }

    /// All collected absolute Ψ positions strictly below `limit`.
    pub fn into_positions_below(self, limit: usize) -> std::collections::BTreeSet<usize> {
        self.found.into_keys().filter(|&p| p < limit).collect()
    }
}

/// Number of innermost local binders unused by `t` (`u32::MAX` if locally
/// closed; `0` if `Var(0)` or a weakening tail occurs).
pub fn unused_innermost_ty(t: &Type) -> u32 {
    bounds::unused_innermost(bounds::type_ref_local_use(t))
}

/// [`unused_innermost_ty`] for a term.
pub fn unused_innermost_tm(t: &Term) -> u32 {
    bounds::unused_innermost(bounds::term_ref_local_use(t))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::UnivVar;

    fn rt(t: Term) -> Rc<Term> {
        Rc::new(t)
    }

    fn nat_entry() -> CtxEntry {
        CtxEntry { ty: Rc::new(Type::Nat), level: Level::Zero }
    }

    fn nil_ctx(n: u32) -> LocalCtx {
        LocalCtx::from_vec(CtxBase::Nil, (0..n).map(|_| nat_entry()).collect())
    }

    /// §Keeping a shared DAG shared: a chain whose every link holds the
    /// previous one as both children is `k` nodes in memory and `2^k` as a
    /// tree. A shift and a substitution each visit it in O(k) and return it
    /// exactly as shared as it was.
    #[test]
    fn a_shared_chain_stays_shared_through_shift_and_substitution() {
        const K: u32 = 24;
        let nat = Rc::new(Type::Nat);
        let mut t = rt(Term::Var(LocalVar(0)));
        for _ in 0..K {
            t = rt(Term::App {
                fun: Rc::clone(&t),
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom: Rc::clone(&nat),
                cod: Rc::clone(&nat),
                arg: t,
            });
        }
        let gamma = nil_ctx(1);
        let succ = |v: u32| Term::Succ(rt(Term::Var(LocalVar(v))));
        let delta = LocalSubst::id(&gamma).extended(rt(succ(0)));
        let ops: [(&str, &dyn Fn(&Term) -> Term, Term); 2] = [
            ("shift_local", &|t: &Term| t.shift_local(1), Term::Var(LocalVar(1))),
            ("apply_local", &|t: &Term| t.apply_local(&delta), succ(0)),
        ];
        for (name, op, leaf) in ops {
            let before = crate::stats::snapshot();
            let out = op(&t);
            let d = crate::stats::snapshot().since(&before);
            assert!(d.local_subst_nodes <= 8 * K as u64, "{name} visited {} nodes", d.local_subst_nodes);
            assert!(d.subst_memo_hits >= K as u64 - 1, "{name} hit its memo {} times", d.subst_memo_hits);
            let mut node: &Term = &out;
            for _ in 0..K {
                let Term::App { fun, arg, .. } = node else { panic!("{name} changed the chain's shape") };
                assert!(Rc::ptr_eq(fun, arg), "{name} copied a shared child apart");
                node = &**fun;
            }
            assert_eq!(*node, leaf, "{name} at the leaf");
        }
    }

    /// [`reshare`] (issues/elaborated-let-sharing-lost.md): a chain built the
    /// way the elaborator inlines a `let`, each link holding two copies of
    /// the previous link's root, comes back as the chain with each link one
    /// node; the syntax is unchanged, and a node equal to a held value's
    /// syntax that is not a copy of its root (the same call written twice)
    /// is still restored only where it is a copy.
    #[test]
    fn reshare_restores_each_held_value_at_its_copies() {
        const K: usize = 16;
        let nat = Rc::new(Type::Nat);
        let app = |f: Rc<Term>, a: Rc<Term>| {
            rt(Term::App { fun: f, dom_level: Level::Zero, cod_level: Level::Zero, dom: Rc::clone(&nat), cod: Rc::clone(&nat), arg: a })
        };
        let mut values = SharedValues::new();
        let mut held = Vec::new();
        let mut v = app(rt(Term::Var(LocalVar(0))), rt(Term::Var(LocalVar(1))));
        for _ in 0..K {
            values.insert(&v);
            held.push(Rc::clone(&v));
            // Two uses, each a copy of the value's root.
            v = app(rt((*v).clone()), rt((*v).clone()));
        }
        let out = reshare(&v, &values);
        assert!(*out == *v, "reshare changed the syntax");
        let mut node = &out;
        for i in (0..K).rev() {
            let Term::App { fun, arg, .. } = &**node else { panic!("the chain's shape changed") };
            assert!(Rc::ptr_eq(fun, arg), "link {i}: its two uses are two nodes");
            // A held value built from copies of another is rebuilt once
            // (its children restored); the innermost, whose children are
            // leaves, is the held node itself.
            assert!(i > 0 || Rc::ptr_eq(fun, &held[0]), "the innermost value is the held node");
            node = fun;
        }
        // Nothing held: the term is returned as it is.
        assert!(Rc::ptr_eq(&reshare(&v, &SharedValues::new()), &v));
        // A leaf is not held: equal leaves are equal wherever they sit.
        let mut leaves = SharedValues::new();
        leaves.insert(&rt(Term::Var(LocalVar(0))));
        assert!(leaves.is_empty());
    }

    /// A substituted variable is a node the substitution already had, never
    /// a copy of one: the payload itself under no binder and wherever
    /// lifting does not change it, and one lifted node per depth otherwise.
    /// Stated on pointers, since a copy is equal: a copy of the payload's
    /// root would lose its identity, and with it its bounds and every memo
    /// entry keyed by its address.
    #[test]
    fn a_substituted_variable_is_the_payloads_own_node() {
        crate::checks::set_skip_verification(crate::checks::SkipVerification::Full);
        let nat = Rc::new(Type::Nat);
        let app = |fun: Rc<Term>, arg: Rc<Term>| {
            rt(Term::App {
                fun,
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom: Rc::clone(&nat),
                cod: Rc::clone(&nat),
                arg,
            })
        };
        let lam = |body: Rc<Term>| {
            rt(Term::Lam { dom_level: Level::Zero, cod_level: Level::Zero, dom: Rc::clone(&nat), body })
        };
        // Two leaves of one variable that are two nodes, so that nothing
        // but the mapper can make their images one.
        let var = |i: u32| Rc::new(Term::Var(LocalVar(i)));
        let children = |t: &Rc<Term>| match &**t {
            Term::App { fun, arg, .. } => (Rc::clone(fun), Rc::clone(arg)),
            _ => panic!("the application's shape changed"),
        };
        let body_of = |t: &Rc<Term>| match &**t {
            Term::Lam { body, .. } => Rc::clone(body),
            _ => panic!("the binder's shape changed"),
        };
        // `x x` at depth zero and under one binder, in `·, y, x`.
        let flat = app(var(0), var(0));
        let under = lam(app(var(1), var(1)));
        let gamma = nil_ctx(1);

        // A closed payload is itself at every depth.
        let closed = rt(Term::Succ(rt(Term::Zero)));
        let delta = LocalSubst::id(&gamma).extended(Rc::clone(&closed));
        let (f, a) = children(&sub_tm(&flat, &mut subst_local(&delta), Depths::default()));
        assert!(Rc::ptr_eq(&f, &closed) && Rc::ptr_eq(&a, &closed), "a payload was copied under no binder");
        let (f, a) = children(&body_of(&sub_tm(&under, &mut subst_local(&delta), Depths::default())));
        assert!(Rc::ptr_eq(&f, &closed) && Rc::ptr_eq(&a, &closed), "a closed payload was copied under a binder");

        // An open one is itself under no binder, and one lifted node for
        // both occurrences under the binder.
        let open = rt(Term::Succ(var(0)));
        let delta = LocalSubst::id(&gamma).extended(Rc::clone(&open));
        let (f, a) = children(&sub_tm(&flat, &mut subst_local(&delta), Depths::default()));
        assert!(Rc::ptr_eq(&f, &open) && Rc::ptr_eq(&a, &open), "an open payload was copied under no binder");
        let (f, a) = children(&body_of(&sub_tm(&under, &mut subst_local(&delta), Depths::default())));
        assert!(Rc::ptr_eq(&f, &a), "an open payload was lifted once per occurrence");
        assert_eq!(*f, Term::Succ(var(1)));
        assert!(!Rc::ptr_eq(&f, &open));

        // `inst_top` has one payload, by value: one node for it per depth.
        let top = |t: &Rc<Term>| {
            let mut m = InstTop::new(&open, 1);
            sub_tm(t, &mut m, Depths::default())
        };
        let (f, a) = children(&top(&flat));
        assert!(Rc::ptr_eq(&f, &a) && *f == *open, "inst_top copied its payload per occurrence");
        let (f, a) = children(&body_of(&top(&under)));
        assert!(Rc::ptr_eq(&f, &a) && *f == Term::Succ(var(1)), "inst_top lifted its payload per occurrence");

        // A variable payload is the shared leaf, and the identity is no
        // change at all.
        let delta = LocalSubst::id(&nil_ctx(2)).extended(var(1));
        let (f, _) = children(&body_of(&sub_tm(&under, &mut subst_local(&delta), Depths::default())));
        assert!(Rc::ptr_eq(&f, &Term::var_rc(2)));
        let id = LocalSubst::id(&nil_ctx(2));
        assert!(Rc::ptr_eq(&sub_tm(&under, &mut subst_local(&id), Depths::default()), &under), "t[id] is not t");
    }

    fn subst_local(delta: &LocalSubst) -> SubstLocal<'_> {
        SubstLocal::new(delta)
    }

    #[test]
    fn single_instantiation() {
        // Body scoped in (·, x0, x1, x2); substitute s for x2 (= Var 0).
        let gamma = nil_ctx(2);
        let s = rt(Term::Zero);
        let delta = LocalSubst::id(&gamma).extended(s);
        assert_eq!(Term::Var(LocalVar(0)).apply_local(&delta), Term::Zero);
        assert_eq!(
            Term::Var(LocalVar(1)).apply_local(&delta),
            Term::Var(LocalVar(0))
        );
        assert_eq!(
            Term::Var(LocalVar(2)).apply_local(&delta),
            Term::Var(LocalVar(1))
        );
    }

    #[test]
    fn beta_under_binder_shifts_payload() {
        // (Γ, x) ⊢ λy. x — substituting s for x must shift s under the λ.
        let gamma = nil_ctx(1);
        let s = rt(Term::Var(LocalVar(0))); // refers to Γ's entry
        let delta = LocalSubst::id(&gamma).extended(s);
        let body = Term::Lam {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(Type::Nat),
            body: rt(Term::Var(LocalVar(1))), // x, under the λ binder
        };
        let expect = Term::Lam {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(Type::Nat),
            body: rt(Term::Var(LocalVar(1))), // Γ's entry, shifted under λ
        };
        assert_eq!(body.apply_local(&delta), expect);
    }

    #[test]
    fn box_blocks_local_substitution() {
        let gamma = nil_ctx(0);
        let delta = LocalSubst::id(&gamma).extended(rt(Term::Zero));
        let boxed = Term::BoxTm(rt(Term::Var(LocalVar(0))));
        assert_eq!(boxed.apply_local(&delta), boxed);
    }

    #[test]
    fn local_payload_univ_shifted_under_ulam() {
        // Substituting Ty ℓ0 for x under Λℓ. …: the payload's level must
        // become ℓ1 inside.
        let delta = LocalSubst {
            tail: SubstTail::Empty,
            terms: vec![rt(Term::TmTy(Level::Var(UnivVar(0))))],
        };
        let t = Term::ULam {
            num_vars: 1,
            level: Level::Zero,
            body: rt(Term::Var(LocalVar(0))),
        };
        let expect = Term::ULam {
            num_vars: 1,
            level: Level::Zero,
            body: rt(Term::TmTy(Level::Var(UnivVar(1)))),
        };
        assert_eq!(t.apply_local(&delta), expect);
    }

    #[test]
    fn ctx_binder_capture_avoidance() {
        // (Πg. □(g ⊢ Ty 0))[σ]: the bound g (Var 0 under the binder) must
        // survive; a free context variable (Var 1 under the binder) is
        // substituted, splicing the payload's entries.
        let payload = GlobalSubst::single(GlobalEntry::Ctx(nil_ctx(1)));
        let bound = Type::CtxPi {
            level: Level::Zero,
            body: Rc::new(Type::CodeTy {
                ctx: LocalCtx::ctx_var(GlobalVar::index(0)),
                level: Level::Zero,
            }),
        };
        assert_eq!(bound.apply_global(&payload), bound);

        let free = Type::CtxPi {
            level: Level::Zero,
            body: Rc::new(Type::CodeTy {
                ctx: LocalCtx::ctx_var(GlobalVar::index(1)),
                level: Level::Zero,
            }),
        };
        let expect = Type::CtxPi {
            level: Level::Zero,
            body: Rc::new(Type::CodeTy { ctx: nil_ctx(1), level: Level::Zero }),
        };
        assert_eq!(free.apply_global(&payload), expect);
    }

    #[test]
    fn sigma_expands_weakening_tail() {
        // Ψ = (g : Ctx, u : Trm(g ⊢ …)); current local context (g, 1 entry).
        // t = u^{wk¹_g}. σ substitutes Γ' = (·, 2 entries) for g and
        // s = Var 0 (innermost of Γ') for u.
        // Expected: δ' = {·³; [Var 2, Var 1]} and result s[δ'] = Var 1.
        let t = Term::GlobalTm {
            var: GlobalVar::index(0),
            subst: LocalSubst {
                tail: SubstTail::Wk { len: 1, ctx_var: GlobalVar::index(1) },
                terms: vec![],
            },
        };
        let sigma = GlobalSubst {
            entries: vec![
                GlobalEntry::Ctx(nil_ctx(2)),
                GlobalEntry::Tm(rt(Term::Var(LocalVar(0)))),
            ],
        };
        assert_eq!(t.apply_global(&sigma), Term::Var(LocalVar(1)));

        // The same, but keeping the substitution un-consumed: a variable
        // payload deeper than Γ' maps through the expanded weakening.
        let t2 = Term::GlobalTm {
            var: GlobalVar::index(0),
            subst: LocalSubst {
                tail: SubstTail::Wk { len: 1, ctx_var: GlobalVar::index(1) },
                terms: vec![],
            },
        };
        let sigma2 = GlobalSubst {
            entries: vec![
                GlobalEntry::Ctx(nil_ctx(2)),
                GlobalEntry::Tm(rt(Term::Var(LocalVar(1)))), // outer entry of Γ'
            ],
        };
        assert_eq!(t2.apply_global(&sigma2), Term::Var(LocalVar(2)));
    }

    #[test]
    fn reindex_global_maps_free_and_keeps_bound() {
        // □(g' ⊢ Ty 0) → Πg. □(g ⊢ Ty 0): the bound g (Var 0 under its
        // binder) stays, the free g' goes through the map, which sees it
        // counted from outside the term.
        let ty = |bound: u32, free: u32| Type::Pi {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(Type::CodeTy { ctx: LocalCtx::ctx_var(GlobalVar::index(free)), level: Level::Zero }),
            cod: Rc::new(Type::CtxPi {
                level: Level::Zero,
                body: Rc::new(Type::CodeTy { ctx: LocalCtx::ctx_var(GlobalVar::index(bound)), level: Level::Zero }),
            }),
        };
        let t = ty(0, 0);
        let mut seen = Vec::new();
        let out = t.reindex_global(&mut |r| {
            r.map_var(|i| {
                seen.push(i);
                Some(i + 3)
            })
        });
        assert_eq!(seen, vec![0], "the bound variable is not the map's");
        assert_eq!(out, Some(ty(0, 3)));
        // Under the binder the free index is GlobalVar::index(1), seen as 0.
        let under = |g: u32| Type::CtxPi {
            level: Level::Zero,
            body: Rc::new(Type::CodeTy { ctx: LocalCtx::ctx_var(GlobalVar::index(g)), level: Level::Zero }),
        };
        assert_eq!(under(1).reindex_global(&mut |r| Some(r)), Some(under(1)));
        assert_eq!(under(1).reindex_global(&mut |r| r.map_var(|i| Some(i + 2))), Some(under(3)));
        // A refusal anywhere refuses the whole term.
        assert_eq!(t.reindex_global(&mut |_| None), None);
    }

    #[test]
    fn reindex_global_reaches_substitution_tails() {
        // u^{wk¹_g}: both the head and the weakening's context variable are
        // free globals.
        let t = |u: u32, g: u32| Term::GlobalTm {
            var: GlobalVar::index(u),
            subst: LocalSubst { tail: SubstTail::Wk { len: 1, ctx_var: GlobalVar::index(g) }, terms: vec![] },
        };
        assert_eq!(t(0, 1).reindex_global(&mut |r| r.map_var(|i| Some(i * 10))), Some(t(0, 10)));
        assert_eq!(t(0, 1).reindex_global(&mut |r| r.map_var(|i| (i == 0).then_some(5))), None);
    }

    #[test]
    fn global_positions_tm_matches_reindex_global_across_shared_dags_and_binders() {
        let empty = LocalSubst { tail: SubstTail::Empty, terms: vec![] };
        let c2 = rt(Term::GlobalTm { var: GlobalVar::constant(2), subst: empty.clone() });
        let c5 = rt(Term::GlobalTm { var: GlobalVar::constant(5), subst: empty.clone() });
        let v0 = rt(Term::GlobalTm { var: GlobalVar::index(0), subst: empty.clone() });
        let v1 = rt(Term::GlobalTm { var: GlobalVar::index(1), subst: empty });
        // Shared const-only DAG appearing under multiple local depths.
        let shared_const = rt(Term::AppAt { fun: Rc::clone(&c2), arg: Rc::clone(&c5) });
        // Shared open DAG appearing both outside and inside a global binder (`CtxLam`).
        let shared_open = rt(Term::AppAt { fun: Rc::clone(&v0), arg: Rc::clone(&v1) });
        let under_local = rt(Term::Lam {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(Type::Nat),
            body: Rc::clone(&shared_const),
        });
        let under_global = rt(Term::CtxLam {
            level: Level::Zero,
            body: Rc::clone(&shared_open),
        });
        let root = Term::AppAt {
            fun: rt(Term::AppAt { fun: Rc::clone(&shared_const), arg: under_local }),
            arg: rt(Term::AppAt { fun: Rc::clone(&shared_open), arg: under_global }),
        };
        let scope: usize = 10;
        let mut expected = std::collections::BTreeSet::new();
        let _ = root.reindex_global(&mut |r| {
            let pos = match r {
                crate::term::GlobalRef::Var(i) => scope.checked_sub(1 + i as usize),
                crate::term::GlobalRef::Const(p) => Some(p as usize),
            };
            expected.extend(pos);
            Some(r)
        });
        let expected: Vec<usize> = expected.into_iter().collect();
        assert_eq!(global_positions_tm(&root, scope), expected);
        assert_eq!(expected, vec![2, 5, 8, 9]);
    }

    #[test]
    fn prune_local_ctx_drops_unused_and_preserves_roundtrip() {
        // Context: x0 : Nat, x1 : Nat (unused), x2 : Id(Nat, x0, x0), x3 : Nat (unused)
        // Goal: Id(Nat, x0, x0), Body: x2
        let nat = Rc::new(Type::Nat);
        let id_x0 = Rc::new(Type::Id {
            ty: Rc::clone(&nat),
            level: Level::Zero,
            lhs: Term::var_rc(1), // x0 in prefix [x0, x1]
            rhs: Term::var_rc(1),
        });
        let gamma = LocalCtx::nil()
            .extended(Rc::clone(&nat), Level::Zero) // pos 0: x0
            .extended(Rc::clone(&nat), Level::Zero) // pos 1: x1 (unused)
            .extended(id_x0, Level::Zero) // pos 2: x2 (depends on x0)
            .extended(Rc::clone(&nat), Level::Zero); // pos 3: x3 (unused)
        let ty = Type::Id {
            ty: Rc::clone(&nat),
            level: Level::Zero,
            lhs: Term::var_rc(3), // x0 in [x0, x1, x2, x3]
            rhs: Term::var_rc(3),
        };
        let body = Term::Var(LocalVar(1)); // x2 in [x0, x1, x2, x3]

        let (gamma_p, ty_p, body_p, call_subst) =
            prune_local_ctx(&gamma, &ty, &body).expect("unused binders pruned");
        assert_eq!(gamma_p.len(), 2, "only x0 and x2 survive");
        // x2's type in [x0] now references LocalVar(0) (x0).
        let x2_ty = &gamma_p.entries.get(1).unwrap().ty;
        assert_eq!(
            **x2_ty,
            Type::Id {
                ty: Rc::clone(&nat),
                level: Level::Zero,
                lhs: Term::var_rc(0),
                rhs: Term::var_rc(0),
            }
        );
        // Round-trip via call_subst recovers exact original ty and body.
        assert_eq!(ty_p.apply_local(&call_subst), ty);
        assert_eq!(body_p.apply_local(&call_subst), body);
        // Already-minimal context returns None.
        assert!(prune_local_ctx(&gamma_p, &ty_p, &body_p).is_none());
    }

    #[test]
    fn global_position_collector_matches_reindex_global_and_reports_errors() {
        let empty = LocalSubst { tail: SubstTail::Empty, terms: vec![] };
        let c2 = rt(Term::GlobalTm { var: GlobalVar::constant(2), subst: empty.clone() });
        let c5 = rt(Term::GlobalTm { var: GlobalVar::constant(5), subst: empty.clone() });
        let c99 = rt(Term::GlobalTm { var: GlobalVar::constant(99), subst: empty.clone() });
        let v0 = rt(Term::GlobalTm { var: GlobalVar::index(0), subst: empty.clone() });
        let v1 = rt(Term::GlobalTm { var: GlobalVar::index(1), subst: empty.clone() });
        let wk = rt(Term::GlobalTm {
            var: GlobalVar::constant(7),
            subst: LocalSubst { tail: SubstTail::Wk { len: 1, ctx_var: GlobalVar::index(0) }, terms: vec![] },
        });
        let shared_const = rt(Term::AppAt { fun: Rc::clone(&c2), arg: Rc::clone(&c5) });
        let shared_open = rt(Term::AppAt { fun: Rc::clone(&v0), arg: Rc::clone(&v1) });
        // Bound var inside CtxLam is closed (not a free var).
        let bound_only = rt(Term::CtxLam {
            level: Level::Zero,
            body: rt(Term::AppAt { fun: Rc::clone(&v0), arg: Rc::clone(&c99) }),
        });
        let binding_const = GlobalBinding::Tm {
            ctx: LocalCtx::nil(),
            layer: crate::layer::Layer::Prog,
            ty: Rc::new(Type::Nat),
            level: Level::Zero,
            body: Some(rt(Term::AppAt { fun: Rc::clone(&shared_const), arg: Rc::clone(&bound_only) })),
        };
        let binding_open = GlobalBinding::Tm {
            ctx: LocalCtx::ctx_var(GlobalVar::constant(3)),
            layer: crate::layer::Layer::Prog,
            ty: Rc::new(Type::Nat),
            level: Level::Zero,
            body: Some(rt(Term::AppAt { fun: Rc::clone(&shared_open), arg: Rc::clone(&wk) })),
        };

        let mut col = GlobalPositionCollector::new();
        // Closed payload containing a free var is refused and rolled back cleanly.
        assert_eq!(col.collect_closed_tm_rc(&shared_open), Err(GlobalPositionError::FreeVar));
        // Bound-only payload is accepted as closed.
        assert_eq!(col.collect_closed_tm_rc(&bound_only), Ok(()));
        // Out-of-scope free var is refused and rolled back cleanly.
        assert_eq!(col.collect_tm_rc(1, &shared_open), Err(GlobalPositionError::OutOfScope));
        // Now collect both bindings at distinct scopes.
        assert_eq!(col.collect_binding(10, &binding_const), Ok(()));
        assert_eq!(col.collect_binding(12, &binding_open), Ok(()));
        // `shared_open` at scope 12 names positions 11 (v0) and 10 (v1); `wk` names 7 and 11;
        // `binding_open.ctx` names 3; `shared_const` names 2, 5; `bound_only` names 99.
        assert_eq!(col.into_positions_below(50).into_iter().collect::<Vec<_>>(), vec![2, 3, 5, 7, 10, 11]);
    }

    #[test]
    fn reindex_and_collector_stay_linear_on_exponential_shared_dag() {
        let empty = LocalSubst { tail: SubstTail::Empty, terms: vec![] };
        let depth = 40usize;

        // 1. Constant-only exponential DAG (2^40 tree paths, 41 Rc nodes).
        let mut dag_const = rt(Term::GlobalTm { var: GlobalVar::constant(3), subst: empty.clone() });
        for _ in 0..depth {
            dag_const = rt(Term::AppAt { fun: Rc::clone(&dag_const), arg: Rc::clone(&dag_const) });
        }

        // GlobalReindexer moves it in O(depth) and preserves exact Rc sharing.
        let _pin_root = Rc::clone(&dag_const);
        let mut reindexer = GlobalReindexer::new();
        let moved = reindexer
            .try_reindex_tm_rc(&dag_const, &mut |a| Some(a + 10))
            .expect("constant-only DAG succeeds");
        if let Term::AppAt { fun, arg } = &*moved {
            assert!(Rc::ptr_eq(fun, arg), "GlobalReindexer must preserve DAG sharing");
        } else {
            panic!("expected AppAt");
        }
        // Second call hits persistent memo on the shared root and returns the exact same Rc.
        let moved_again = reindexer
            .try_reindex_tm_rc(&dag_const, &mut |a| Some(a + 10))
            .expect("second call hits memo");
        assert!(Rc::ptr_eq(&moved, &moved_again));

        // Missing counterpart aborts immediately without exponential blowup.
        let mut reindexer_fail = GlobalReindexer::new();
        let mut calls = 0usize;
        let miss = reindexer_fail.try_reindex_tm_rc(&dag_const, &mut |_| {
            calls += 1;
            None
        });
        assert_eq!(miss, Err(ReindexConstMiss::NoCounterpart));
        assert_eq!(calls, 1, "ReindexConst must short-circuit on first miss");

        // GlobalPositionCollector visits the exponential DAG in O(depth).
        let mut col = GlobalPositionCollector::new();
        assert_eq!(col.collect_closed_tm_rc(&dag_const), Ok(()));
        assert_eq!(col.into_positions(), vec![3]);

        // 2. Open exponential DAG with a free GlobalRef::Var (2^40 paths).
        let mut dag_open = rt(Term::AppAt {
            fun: rt(Term::GlobalTm { var: GlobalVar::index(0), subst: empty.clone() }),
            arg: rt(Term::GlobalTm { var: GlobalVar::constant(4), subst: empty }),
        });
        for _ in 0..depth {
            dag_open = rt(Term::AppAt { fun: Rc::clone(&dag_open), arg: Rc::clone(&dag_open) });
        }

        // ReindexConst detects FreeVar and short-circuits in O(depth) instead of
        // walking the remaining 2^40 paths unmemoized.
        let mut reindexer_open = GlobalReindexer::new();
        assert_eq!(
            reindexer_open.try_reindex_tm_rc(&dag_open, &mut |a| Some(a + 1)),
            Err(ReindexConstMiss::FreeVar)
        );

        // ReindexGlobal handles the open exponential DAG in O(depth) via NodeMemo
        // and preserves sharing.
        let moved_open = dag_open
            .reindex_global(&mut |r| match r {
                crate::term::GlobalRef::Var(i) => Some(crate::term::GlobalRef::Var(i + 2)),
                crate::term::GlobalRef::Const(p) => Some(crate::term::GlobalRef::Const(p + 10)),
            })
            .expect("open DAG reindexes");
        if let Term::AppAt { fun, arg } = &moved_open {
            assert!(Rc::ptr_eq(fun, arg), "ReindexGlobal must preserve DAG sharing");
        } else {
            panic!("expected AppAt");
        }

        // ReindexGlobal refusal short-circuits on the first refusal.
        let mut refuse_calls = 0usize;
        assert_eq!(
            dag_open.reindex_global(&mut |_| {
                refuse_calls += 1;
                None
            }),
            None
        );
        assert_eq!(refuse_calls, 1, "ReindexGlobal must short-circuit on first refusal");

        // GlobalPositionCollector collects the open exponential DAG in O(depth).
        let mut col_open = GlobalPositionCollector::new();
        assert_eq!(col_open.collect_tm_rc(10, &dag_open), Ok(()));
        assert_eq!(col_open.into_positions(), vec![4, 9]);
    }
}

// -- restoring a value's identity (issues/elaborated-let-sharing-lost.md) --------

/// The addresses of `t`'s direct children (terms and types), in the order
/// [`map_term`] meets them: a node's identity one level down. Every child is
/// skipped, so the walk is one level and builds a root whose children are
/// `t`'s own.
struct ChildAddrs {
    out: Vec<usize>,
    changes: Changes,
}

impl Mapper for ChildAddrs {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "child_addrs";
    // A skip here records the child and claims nothing about it.
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn skip_ty(&mut self, t: &Rc<Type>, _at: Depths) -> bool {
        self.out.push(Rc::as_ptr(t) as *const () as usize);
        true
    }

    fn skip_tm(&mut self, t: &Rc<Term>, _at: Depths) -> bool {
        self.out.push(Rc::as_ptr(t) as *const () as usize);
        true
    }
}

/// A node's form and one child's address: equal for a node and a copy of
/// its root (`(*rc).clone()`), whose children are the same `Rc`s, and
/// enough to set most other nodes apart without comparing them. Read
/// directly for the common forms, so a node that is no copy costs a table
/// probe and no allocation.
type RootKey = (std::mem::Discriminant<Term>, usize);

fn root_key(t: &Rc<Term>) -> Option<RootKey> {
    let addr = |c: &Rc<Term>| Rc::as_ptr(c) as *const () as usize;
    let child = match &**t {
        Term::App { arg, .. } => addr(arg),
        Term::Lam { body, .. } => addr(body),
        Term::GlobalTm { subst, .. } => addr(subst.terms.last()?),
        // A leaf (a variable, a literal, a constant) has no identity worth
        // restoring: equal leaves are equal wherever they sit.
        Term::Var(_) | Term::Zero | Term::NatLit(_) => return None,
        _ => {
            let mut m = ChildAddrs { out: Vec::new(), changes: Changes::default() };
            drop(map_term(t, &mut m, Depths::default()));
            *m.out.first()?
        }
    };
    Some((std::mem::discriminant(&**t), child))
}

/// The nodes whose identity [`reshare`] restores: the values the elaborator
/// handed out more than once by copying their root, a block `let`'s value
/// at each use (docs/language/let-and-blocks-design.md §4.4). One node per
/// syntax: a value equal to one already held is not held again, so every
/// copy of either becomes the first.
#[derive(Default)]
pub struct SharedValues {
    by_root: std::collections::HashMap<RootKey, Vec<Rc<Term>>>,
}

impl SharedValues {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.by_root.is_empty()
    }

    /// Hold `value` as the node its root copies become.
    pub fn insert(&mut self, value: &Rc<Term>) {
        let Some(key) = root_key(value) else { return };
        let held = self.by_root.entry(key).or_default();
        if !held.iter().any(|h| Rc::ptr_eq(h, value) || **h == **value) {
            held.push(Rc::clone(value));
        }
    }

    /// The held node `t` is a copy of, if it is one and is not that node.
    fn original(&self, t: &Rc<Term>) -> Option<Rc<Term>> {
        let held = self.by_root.get(&root_key(t)?)?;
        let found = held.iter().find(|h| ***h == **t)?;
        (!Rc::ptr_eq(found, t)).then(|| Rc::clone(found))
    }
}

/// [`reshare`]'s mapper: a node that copies a held value's root is replaced
/// by that value, itself reshared (a value built from another's uses holds
/// copies of it too). Memoized, so a held value is walked once.
struct Reshare<'a> {
    values: &'a SharedValues,
    changes: Changes,
    memo: NodeMemo,
}

impl Mapper for Reshare<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "reshare";
    // Types are not walked (below): the skip says nothing about what a walk
    // of them would restore, so it is not one to verify.
    const VERIFY_SKIPS: bool = false;

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn pre_tm_rc(&mut self, t: &Rc<Term>, at: Depths) -> Option<Rc<Term>> {
        let original = self.values.original(t)?;
        Some(sub_tm(&original, self, at))
    }

    /// A type is left as it is: the readers keyed on identity that this is
    /// for walk terms, and a type (an application's `dom` and `cod`) is
    /// mostly a declaration's statement copied out, shared already and
    /// large, which walking for the rare value in it costs more than it
    /// restores.
    fn skip_ty(&mut self, _t: &Rc<Type>, _at: Depths) -> bool {
        true
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }
}

/// `t` with every copy of a held value's root replaced by the value: the
/// same syntax (each replacement is `==` to what it replaces), with each
/// value one node wherever it occurs in a term position (types are left as
/// they are, [`Reshare::skip_ty`]). What the elaborator runs over a
/// declaration's body so that a `let`-bound value, inlined at each use as a
/// copy of its root, is one shared subterm for every reader keyed on node
/// identity (the tactic host's handles, the kernel's memos).
pub fn reshare(t: &Rc<Term>, values: &SharedValues) -> Rc<Term> {
    if values.is_empty() {
        return Rc::clone(t);
    }
    let mut m = Reshare { values, changes: Changes::default(), memo: NodeMemo::default() };
    sub_tm(t, &mut m, Depths::default())
}

// -- the quote boundary's rebuild (docs/elaborator/intro-by-type-design.md §2.3) ------

/// [`crate::typing::spell_checked_in_code`]'s second half: every checked
/// spelling the eager checker recorded is replaced by its component form,
/// children first mapped the same way. `base` is the Γ length the record was
/// keyed at the root. A checked spelling with no record is left in place and
/// counted, so the caller can tell "nothing to do" from "could not".
struct RebuildChecked<'a> {
    spelled: &'a std::collections::HashMap<(usize, u32), Option<crate::typing::Spelled>>,
    base: u32,
    /// Whether every checked spelling is rewritten (and counted), or only
    /// the introductions `pair@`, `inl@`, `inr@`: the exporter's spelling
    /// leaves `app@`, `fst@` and `snd@`, which its targets read as an
    /// application and as projections without annotations.
    all: bool,
    replaced: u64,
    changes: Changes,
    /// Shared-node memo, active for every node that does not reach an
    /// ambiguous (`None`) split entry in `spelled`.
    memo: NodeMemo,
    /// Nodes that are (or transitively contain) an ambiguous `None` split
    /// entry; only these nodes bypass memoization so they unshare cleanly
    /// without exploding unrelated shared sub-DAGs.
    split_anc_tm: std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    split_anc_ty: std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    /// Memo for non-split `pre_tm_rc` rewrites (keyed by `(ptr, depth)`),
    /// keeping shared `PairAt`/`InlAt`/`InrAt`/`VecLit`/`VecItems` nodes
    /// shared after spelling.
    rebuilt_tm: std::collections::HashMap<(usize, u32), Rc<Term>>,
}

impl Mapper for RebuildChecked<'_> {
    const LOCAL_OP: bool = false;
    const NAME: &'static str = "rebuild_checked_spellings";

    fn changes(&mut self) -> &mut Changes {
        &mut self.changes
    }

    fn memo(&mut self) -> Option<&mut NodeMemo> {
        Some(&mut self.memo)
    }

    #[inline]
    fn memo_tm(&self, t: &Rc<Term>) -> bool {
        self.split_anc_tm.is_empty() || !self.split_anc_tm.contains(&(Rc::as_ptr(t) as usize))
    }

    #[inline]
    fn memo_ty(&self, t: &Rc<Type>) -> bool {
        self.split_anc_ty.is_empty() || !self.split_anc_ty.contains(&(Rc::as_ptr(t) as usize))
    }

    fn pre_tm_rc(&mut self, t: &Rc<Term>, at: Depths) -> Option<Rc<Term>> {
        use crate::typing::Spelled;
        let ptr = Rc::as_ptr(t) as usize;
        let key = (ptr, self.base + at.local);
        let cacheable = self.memo_tm(t);
        // A packed vector literal is a compact spelling too, and needs no
        // recorded view: it carries its own annotations, so its chain is
        // written out directly (`term::vec_lit_chain`).
        if let Term::VecLit { level, elem, zero, one, width, bits } = &**t {
            if !crate::term::vec_lit_in_range(*width, *bits) {
                return None;
            }
            if cacheable
                && let Some(hit) = self.rebuilt_tm.get(&key)
            {
                self.replaced += 1;
                return Some(Rc::clone(hit));
            }
            self.replaced += 1;
            let elem = sub_ty(elem, self, at);
            let (zero, one) = (sub_tm(zero, self, at), sub_tm(one, self, at));
            let out = crate::term::vec_lit_chain(level, &elem, &zero, &one, *width, *bits).into_rc();
            if cacheable {
                self.rebuilt_tm.insert(key, Rc::clone(&out));
            }
            return Some(out);
        }
        // Likewise an items node (`term::vec_items_chain`): the chain is as
        // deep as the literal is long, which a reader of components asks for.
        if let Term::VecItems { level, elem, items, from } = &**t {
            let live = crate::term::vec_items_live(items, *from)?;
            if cacheable
                && let Some(hit) = self.rebuilt_tm.get(&key)
            {
                self.replaced += 1;
                return Some(Rc::clone(hit));
            }
            self.replaced += 1;
            let elem = sub_ty(elem, self, at);
            let live: Vec<Rc<Term>> = live.iter().map(|item| sub_tm(item, self, at)).collect();
            let out = crate::term::vec_items_chain(level, &elem, &live).into_rc();
            if cacheable {
                self.rebuilt_tm.insert(key, Rc::clone(&out));
            }
            return Some(out);
        }
        if !matches!(
            &**t,
            Term::PairAt { .. }
                | Term::InlAt { .. }
                | Term::InrAt { .. }
                | Term::FstAt { .. }
                | Term::SndAt { .. }
                | Term::AppAt { .. }
        ) || (!self.all && matches!(&**t, Term::AppAt { .. } | Term::FstAt { .. } | Term::SndAt { .. }))
        {
            return None;
        }
        let Some(spelled) = self.spelled.get(&key)?.clone() else {
            // Viewed at two formers: the node is shared between places
            // that mean different things. Each occurrence gets a node of
            // its own, which the next pass records apart.
            self.replaced += 1;
            return Some((**t).clone().into_rc());
        };
        if cacheable
            && let Some(hit) = self.rebuilt_tm.get(&key)
        {
            self.replaced += 1;
            return Some(Rc::clone(hit));
        }
        let out = match (&**t, spelled) {
            (Term::PairAt { fst, snd, .. }, Spelled::Sigma { fst_level, snd_level, fst: s, snd: u }) => {
                Term::Pair {
                    fst_level,
                    snd_level,
                    fst_ty: s,
                    snd_ty: u,
                    fst: sub_tm(fst, self, at),
                    snd: sub_tm(snd, self, at),
                }
            }
            (Term::FstAt { pair }, Spelled::Sigma { fst_level, snd_level, fst: s, snd: u }) => {
                Term::Fst { fst_level, snd_level, fst_ty: s, snd_ty: u, pair: sub_tm(pair, self, at) }
            }
            (Term::SndAt { pair }, Spelled::Sigma { fst_level, snd_level, fst: s, snd: u }) => {
                Term::Snd { fst_level, snd_level, fst_ty: s, snd_ty: u, pair: sub_tm(pair, self, at) }
            }
            (Term::InlAt { val, .. }, Spelled::Sum { lhs_level, rhs_level, lhs, rhs }) => Term::Inl {
                lhs_level,
                rhs_level,
                lhs,
                rhs,
                val: sub_tm(val, self, at),
            },
            (Term::InrAt { val, .. }, Spelled::Sum { lhs_level, rhs_level, lhs, rhs }) => Term::Inr {
                lhs_level,
                rhs_level,
                lhs,
                rhs,
                val: sub_tm(val, self, at),
            },
            (Term::AppAt { fun, arg }, Spelled::Pi { dom_level, cod_level, dom, cod }) => Term::App {
                fun: sub_tm(fun, self, at),
                dom_level,
                cod_level,
                dom,
                cod,
                arg: sub_tm(arg, self, at),
            },
            _ => return None,
        };
        let out = out.into_rc();
        if cacheable {
            self.rebuilt_tm.insert(key, Rc::clone(&out));
        }
        self.replaced += 1;
        Some(out)
    }
}

/// Rebuild `t` with every recorded checked spelling in its component form;
/// returns the term and how many were replaced. When `narrow_splits` is true,
/// split unsharing only propagates through checking-only forms (not through
/// inferrable `GlobalTm`/`App`/`Pair`/etc. nodes), keeping `let`-chain DAGs
/// shared.
pub(crate) fn rebuild_checked_spellings(
    t: &Rc<Term>,
    spelled: &std::collections::HashMap<(usize, u32), Option<crate::typing::Spelled>>,
    base: u32,
    all: bool,
    narrow_splits: bool,
) -> (Rc<Term>, u64) {
    let (split_anc_tm, split_anc_ty) = split_ancestors(CleanNode::Tm(t), spelled, narrow_splits);
    let mut m = RebuildChecked {
        spelled,
        base,
        all,
        replaced: 0,
        changes: Changes::default(),
        memo: NodeMemo::default(),
        split_anc_tm,
        split_anc_ty,
        rebuilt_tm: std::collections::HashMap::new(),
    };
    let out = sub_tm(t, &mut m, Depths::default());
    (out, m.replaced)
}

/// [`rebuild_checked_spellings`] over a type.
pub(crate) fn rebuild_checked_spellings_ty(
    t: &Rc<Type>,
    spelled: &std::collections::HashMap<(usize, u32), Option<crate::typing::Spelled>>,
    base: u32,
    all: bool,
    narrow_splits: bool,
) -> (Rc<Type>, u64) {
    let (split_anc_tm, split_anc_ty) = split_ancestors(CleanNode::Ty(t), spelled, narrow_splits);
    let mut m = RebuildChecked {
        spelled,
        base,
        all,
        replaced: 0,
        changes: Changes::default(),
        memo: NodeMemo::default(),
        split_anc_tm,
        split_anc_ty,
        rebuilt_tm: std::collections::HashMap::new(),
    };
    let out = sub_ty(t, &mut m, Depths::default());
    (out, m.replaced)
}

/// Iterative, pointer-deduplicated scan for whether any node reachable from
/// the worklist holds a checked spelling (or packed vector literal) that
/// [`RebuildChecked`] would rewrite. Generated from `shape.rs` so no child is
/// missed, short-circuits on the first match, and visits each shared `Rc` at
/// most once regardless of binder depth.
macro_rules! scan_field {
    ($scan:ident, $f:ident, ty $([$u:expr, $g:expr, $l:expr])?) => { $scan.push_ty($f); };
    ($scan:ident, $f:ident, other_ty) => { $scan.push_ty($f); };
    ($scan:ident, $f:ident, opt_ty) => { if let Some(ty) = $f { $scan.push_ty(ty); } };
    ($scan:ident, $f:ident, tm $([$u:expr, $g:expr, $l:expr])?) => { $scan.push_tm($f); };
    ($scan:ident, $f:ident, spine) => { $scan.push_tm($f); };
    ($scan:ident, $f:ident, other_tm) => { $scan.push_tm($f); };
    ($scan:ident, $f:ident, other_ctx) => {
        for e in &$f.entries {
            $scan.push_ty(&e.ty);
        }
    };
    ($scan:ident, $f:ident, other_ctx_box) => {
        for e in &$f.entries {
            $scan.push_ty(&e.ty);
        }
    };
    ($scan:ident, $f:ident, iwf_sig) => {
        $scan.push_ty(&$f.idx);
        $scan.push_ty(&$f.shape);
        $scan.push_tm(&$f.arity);
        $scan.push_tm(&$f.out);
        $scan.push_tm(&$f.child);
    };
    ($scan:ident, $f:ident, m_sig) => {
        $scan.push_ty(&$f.idx);
        $scan.push_ty(&$f.shape);
        $scan.push_ty(&$f.pos);
        $scan.push_tm(&$f.next);
    };
    ($scan:ident, $f:ident, motives) => {
        $scan.push_ty(&$f.ty_motive);
        $scan.push_ty(&$f.tm_motive);
    };
    ($scan:ident, $f:ident, branches) => {
        for br in rec::branch_terms($f) {
            $scan.push_tm(br);
        }
    };
    ($scan:ident, $f:ident, lv) => { let _ = $f; };
    ($scan:ident, $f:ident, lv_under[$u:expr]) => { let _ = $f; };
    ($scan:ident, $f:ident, levels) => { let _ = $f; };
    ($scan:ident, $f:ident, copy) => { let _ = $f; };
}

macro_rules! scan_match {
    (
        $Enum:ident, $val:ident, $scan:ident, { $($extra:tt)* }
        @shape
        $( $Variant:ident { $( $field:ident : $kind:ident $( [ $($arg:expr),* ] )? ),* $(,)? } )*
    ) => {
        match $val {
            $($extra)*
            $(
                $Enum::$Variant { $( $field ),* } => {
                    $( scan_field!($scan, $field, $kind $( [ $($arg),* ] )? ); )*
                }
            )*
        }
    };
}

struct SpellingScan<'a> {
    all: bool,
    seen_ty: std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    seen_tm: std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    todo_ty: Vec<&'a Rc<Type>>,
    todo_tm: Vec<&'a Rc<Term>>,
}

impl<'a> SpellingScan<'a> {
    fn new(all: bool) -> Self {
        Self {
            all,
            seen_ty: Default::default(),
            seen_tm: Default::default(),
            todo_ty: Vec::new(),
            todo_tm: Vec::new(),
        }
    }

    #[inline]
    fn push_ty(&mut self, t: &'a Rc<Type>) {
        if self.seen_ty.insert(Rc::as_ptr(t) as usize) {
            self.todo_ty.push(t);
        }
    }

    #[inline]
    fn push_tm(&mut self, t: &'a Rc<Term>) {
        if self.seen_tm.insert(Rc::as_ptr(t) as usize) {
            self.todo_tm.push(t);
        }
    }

    fn run(&mut self) -> bool {
        loop {
            if let Some(t) = self.todo_tm.pop() {
                match &**t {
                    Term::PairAt { .. } | Term::InlAt { .. } | Term::InrAt { .. } => return true,
                    Term::FstAt { .. } | Term::SndAt { .. } | Term::AppAt { .. } if self.all => return true,
                    Term::VecLit { width, bits, .. } if crate::term::vec_lit_in_range(*width, *bits) => {
                        return true;
                    }
                    Term::VecItems { items, from, .. }
                        if crate::term::vec_items_live(items, *from).is_some() =>
                    {
                        return true;
                    }
                    _ => {}
                }
                let val: &'a Term = t;
                crate::shape::term_shape!(scan_match! { Term, val, self, {
                    Term::TmNat | Term::Zero | Term::NatLit(_) | Term::Var(_) | Term::TmTy(_) => {}
                    Term::Succ(n) => self.push_tm(n),
                    Term::BoxTy(ty) => self.push_ty(ty),
                    Term::BoxTm(tm) => self.push_tm(tm),
                    Term::GlobalTm { subst, .. } => {
                        for arg in &subst.terms {
                            self.push_tm(arg);
                        }
                    }
                    Term::VecItems { elem, items, from, .. } => {
                        self.push_ty(elem);
                        if let Some(live) = items.get(*from as usize..) {
                            for item in live {
                                self.push_tm(item);
                            }
                        }
                    }
                } });
            } else if let Some(t) = self.todo_ty.pop() {
                let val: &'a Type = t;
                crate::shape::type_shape!(scan_match! { Type, val, self, {
                    Type::Nat | Type::Ty(_) => {}
                    Type::GlobalTy { subst, .. } => {
                        for arg in &subst.terms {
                            self.push_tm(arg);
                        }
                    }
                } });
            } else {
                return false;
            }
        }
    }
}

/// Whether `t` holds any checked spelling (all forms if `all`, or introductions
/// and packed vector literals only if `!all`).
pub(crate) fn has_checked_spelling(t: &Rc<Term>, all: bool) -> bool {
    let mut scan = SpellingScan::new(all);
    scan.push_tm(t);
    scan.run()
}

/// [`has_checked_spelling`] over a type.
pub(crate) fn has_checked_spelling_ty(t: &Rc<Type>, all: bool) -> bool {
    let mut scan = SpellingScan::new(all);
    scan.push_ty(t);
    scan.run()
}

/// Bottom-up set of `Rc<Term>` / `Rc<Type>` node pointers in a DAG that contain
/// no export-checked introduction spellings (`PairAt`, `InlAt`, `InrAt`).
/// Used by `spell_checked_for_export` (whose input is already kernel-checked)
/// to skip `tm_check` and `ty_check` on spelling-free subtrees in O(1).
pub(crate) struct SpellingClean {
    tm: std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    ty: std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
}

#[derive(Clone, Copy)]
enum CleanNode<'a> {
    Tm(&'a Rc<Term>),
    Ty(&'a Rc<Type>),
}

struct CleanPush<'a, 'b> {
    stack: &'b mut Vec<(CleanNode<'a>, bool)>,
    visited_tm: &'b std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    visited_ty: &'b std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
}

impl<'a> CleanPush<'a, '_> {
    #[inline]
    fn push_ty(&mut self, t: &'a Rc<Type>) {
        if !self.visited_ty.contains(&(Rc::as_ptr(t) as usize)) {
            self.stack.push((CleanNode::Ty(t), false));
        }
    }

    #[inline]
    fn push_tm(&mut self, t: &'a Rc<Term>) {
        if !self.visited_tm.contains(&(Rc::as_ptr(t) as usize)) {
            self.stack.push((CleanNode::Tm(t), false));
        }
    }
}

struct CleanCheck<'b> {
    dirty: bool,
    dirty_tm: &'b std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    dirty_ty: &'b std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
}

impl CleanCheck<'_> {
    #[inline]
    fn push_ty(&mut self, t: &Rc<Type>) {
        if self.dirty_ty.contains(&(Rc::as_ptr(t) as usize)) {
            self.dirty = true;
        }
    }

    #[inline]
    fn push_tm(&mut self, t: &Rc<Term>) {
        if self.dirty_tm.contains(&(Rc::as_ptr(t) as usize)) {
            self.dirty = true;
        }
    }
}

impl SpellingClean {
    pub(crate) fn for_tm(root: &Rc<Term>) -> Self {
        Self::build(CleanNode::Tm(root))
    }

    pub(crate) fn for_ty(root: &Rc<Type>) -> Self {
        Self::build(CleanNode::Ty(root))
    }

    #[inline]
    pub(crate) fn is_clean_tm(&self, t: &Rc<Term>) -> bool {
        self.tm.contains(&(Rc::as_ptr(t) as usize))
    }

    #[inline]
    pub(crate) fn is_clean_ty(&self, t: &Rc<Type>) -> bool {
        self.ty.contains(&(Rc::as_ptr(t) as usize))
    }

    fn build(root: CleanNode<'_>) -> Self {
        type PtrSet = std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>;
        let mut visited_tm = PtrSet::default();
        let mut visited_ty = PtrSet::default();
        let mut dirty_tm = PtrSet::default();
        let mut dirty_ty = PtrSet::default();
        let mut clean_tm = PtrSet::default();
        let mut clean_ty = PtrSet::default();
        let mut stack = vec![(root, false)];

        while let Some((node, expanded)) = stack.pop() {
            match node {
                CleanNode::Tm(t) => {
                    let ptr = Rc::as_ptr(t) as usize;
                    if !expanded {
                        if !visited_tm.insert(ptr) {
                            continue;
                        }
                        stack.push((CleanNode::Tm(t), true));
                        let mut push = CleanPush {
                            stack: &mut stack,
                            visited_tm: &visited_tm,
                            visited_ty: &visited_ty,
                        };
                        let val: &Term = t;
                        crate::shape::term_shape!(scan_match! { Term, val, push, {
                            Term::TmNat | Term::Zero | Term::NatLit(_) | Term::Var(_) | Term::TmTy(_) => {}
                            Term::Succ(n) => push.push_tm(n),
                            Term::BoxTy(ty) => push.push_ty(ty),
                            Term::BoxTm(tm) => push.push_tm(tm),
                            Term::GlobalTm { subst, .. } => {
                                for arg in &subst.terms {
                                    push.push_tm(arg);
                                }
                            }
                            Term::VecItems { elem, items, from, .. } => {
                                push.push_ty(elem);
                                if let Some(live) = items.get(*from as usize..) {
                                    for item in live {
                                        push.push_tm(item);
                                    }
                                }
                            }
                        } });
                    } else {
                        let self_dirty = matches!(
                            &**t,
                            Term::PairAt { .. } | Term::InlAt { .. } | Term::InrAt { .. }
                        );
                        let mut chk = CleanCheck {
                            dirty: self_dirty,
                            dirty_tm: &dirty_tm,
                            dirty_ty: &dirty_ty,
                        };
                        if !chk.dirty {
                            let val: &Term = t;
                            crate::shape::term_shape!(scan_match! { Term, val, chk, {
                                Term::TmNat | Term::Zero | Term::NatLit(_) | Term::Var(_) | Term::TmTy(_) => {}
                                Term::Succ(n) => chk.push_tm(n),
                                Term::BoxTy(ty) => chk.push_ty(ty),
                                Term::BoxTm(tm) => chk.push_tm(tm),
                                Term::GlobalTm { subst, .. } => {
                                    for arg in &subst.terms {
                                        chk.push_tm(arg);
                                    }
                                }
                                Term::VecItems { elem, items, from, .. } => {
                                    chk.push_ty(elem);
                                    if let Some(live) = items.get(*from as usize..) {
                                        for item in live {
                                            chk.push_tm(item);
                                        }
                                    }
                                }
                            } });
                        }
                        if chk.dirty {
                            dirty_tm.insert(ptr);
                        } else {
                            clean_tm.insert(ptr);
                        }
                    }
                }
                CleanNode::Ty(t) => {
                    let ptr = Rc::as_ptr(t) as usize;
                    if !expanded {
                        if !visited_ty.insert(ptr) {
                            continue;
                        }
                        stack.push((CleanNode::Ty(t), true));
                        let mut push = CleanPush {
                            stack: &mut stack,
                            visited_tm: &visited_tm,
                            visited_ty: &visited_ty,
                        };
                        let val: &Type = t;
                        crate::shape::type_shape!(scan_match! { Type, val, push, {
                            Type::Nat | Type::Ty(_) => {}
                            Type::GlobalTy { subst, .. } => {
                                for arg in &subst.terms {
                                    push.push_tm(arg);
                                }
                            }
                        } });
                    } else {
                        let mut chk = CleanCheck {
                            dirty: false,
                            dirty_tm: &dirty_tm,
                            dirty_ty: &dirty_ty,
                        };
                        let val: &Type = t;
                        crate::shape::type_shape!(scan_match! { Type, val, chk, {
                            Type::Nat | Type::Ty(_) => {}
                            Type::GlobalTy { subst, .. } => {
                                for arg in &subst.terms {
                                    chk.push_tm(arg);
                                }
                            }
                        } });
                        if chk.dirty {
                            dirty_ty.insert(ptr);
                        } else {
                            clean_ty.insert(ptr);
                        }
                    }
                }
            }
        }
        Self { tm: clean_tm, ty: clean_ty }
    }
}

/// Compute the set of `Rc<Term>` and `Rc<Type>` pointers reachable from `root`
/// that must bypass memoization so ambiguous (`None`) split nodes unshare.
/// When `narrow` is true, only checking-only `Term` forms propagate upward
/// (inferrable nodes determine their children's expected types independently of
/// the outer expected type, so they stay memoized and preserve `let`-chain DAGs).
fn split_ancestors(
    root: CleanNode<'_>,
    spelled: &std::collections::HashMap<(usize, u32), Option<crate::typing::Spelled>>,
    narrow: bool,
) -> (
    std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
    std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>,
) {
    type PtrSet = std::collections::HashSet<usize, std::hash::BuildHasherDefault<crate::value::PtrHasher>>;
    let mut split_ptrs = PtrSet::default();
    for (&(ptr, _), val) in spelled {
        if val.is_none() {
            split_ptrs.insert(ptr);
        }
    }
    if split_ptrs.is_empty() {
        return (PtrSet::default(), PtrSet::default());
    }
    let mut visited_tm = PtrSet::default();
    let mut visited_ty = PtrSet::default();
    let mut anc_tm = PtrSet::default();
    let mut anc_ty = PtrSet::default();
    let mut stack = vec![(root, false)];

    while let Some((node, expanded)) = stack.pop() {
        match node {
            CleanNode::Tm(t) => {
                let ptr = Rc::as_ptr(t) as usize;
                if !expanded {
                    if !visited_tm.insert(ptr) {
                        continue;
                    }
                    stack.push((CleanNode::Tm(t), true));
                    let mut push = CleanPush {
                        stack: &mut stack,
                        visited_tm: &visited_tm,
                        visited_ty: &visited_ty,
                    };
                    let val: &Term = t;
                    crate::shape::term_shape!(scan_match! { Term, val, push, {
                        Term::TmNat | Term::Zero | Term::NatLit(_) | Term::Var(_) | Term::TmTy(_) => {}
                        Term::Succ(n) => push.push_tm(n),
                        Term::BoxTy(ty) => push.push_ty(ty),
                        Term::BoxTm(tm) => push.push_tm(tm),
                        Term::GlobalTm { subst, .. } => {
                            for arg in &subst.terms {
                                push.push_tm(arg);
                            }
                        }
                        Term::VecItems { elem, items, from, .. } => {
                            push.push_ty(elem);
                            if let Some(live) = items.get(*from as usize..) {
                                for item in live {
                                    push.push_tm(item);
                                }
                            }
                        }
                    } });
                } else {
                    let is_checking_form = !narrow
                        || matches!(
                            &**t,
                            Term::PairAt { ty: None, .. }
                                | Term::InlAt { ty: None, .. }
                                | Term::InrAt { ty: None, .. }
                                | Term::Lam { .. }
                                | Term::BoxTy(_)
                                | Term::BoxTm(_)
                                | Term::ULam { .. }
                                | Term::CtxLam { .. }
                                | Term::TyLam { .. }
                        );
                    let mut chk = CleanCheck {
                        dirty: split_ptrs.contains(&ptr),
                        dirty_tm: &anc_tm,
                        dirty_ty: &anc_ty,
                    };
                    if !chk.dirty && is_checking_form {
                        let val: &Term = t;
                        crate::shape::term_shape!(scan_match! { Term, val, chk, {
                            Term::TmNat | Term::Zero | Term::NatLit(_) | Term::Var(_) | Term::TmTy(_) => {}
                            Term::Succ(n) => chk.push_tm(n),
                            Term::BoxTy(ty) => chk.push_ty(ty),
                            Term::BoxTm(tm) => chk.push_tm(tm),
                            Term::GlobalTm { subst, .. } => {
                                for arg in &subst.terms {
                                    chk.push_tm(arg);
                                }
                            }
                            Term::VecItems { elem, items, from, .. } => {
                                chk.push_ty(elem);
                                if let Some(live) = items.get(*from as usize..) {
                                    for item in live {
                                        chk.push_tm(item);
                                    }
                                }
                            }
                        } });
                    }
                    if chk.dirty {
                        anc_tm.insert(ptr);
                    }
                }
            }
            CleanNode::Ty(t) => {
                let ptr = Rc::as_ptr(t) as usize;
                if !expanded {
                    if !visited_ty.insert(ptr) {
                        continue;
                    }
                    stack.push((CleanNode::Ty(t), true));
                    let mut push = CleanPush {
                        stack: &mut stack,
                        visited_tm: &visited_tm,
                        visited_ty: &visited_ty,
                    };
                    let val: &Type = t;
                    crate::shape::type_shape!(scan_match! { Type, val, push, {
                        Type::Nat | Type::Ty(_) => {}
                        Type::GlobalTy { subst, .. } => {
                            for arg in &subst.terms {
                                push.push_tm(arg);
                            }
                        }
                    } });
                } else if !narrow {
                    let mut chk = CleanCheck {
                        dirty: false,
                        dirty_tm: &anc_tm,
                        dirty_ty: &anc_ty,
                    };
                    let val: &Type = t;
                    crate::shape::type_shape!(scan_match! { Type, val, chk, {
                        Type::Nat | Type::Ty(_) => {}
                        Type::GlobalTy { subst, .. } => {
                            for arg in &subst.terms {
                                chk.push_tm(arg);
                            }
                        }
                    } });
                    if chk.dirty {
                        anc_ty.insert(ptr);
                    }
                }
            }
        }
    }
    (anc_tm, anc_ty)
}

/// Whether `t` holds a checked spelling anywhere — the cheap question a caller
/// asks before paying for [`crate::typing::spell_checked_in_code`].
pub fn holds_checked_spelling(t: &Rc<Term>) -> bool {
    has_checked_spelling(t, true)
}

/// [`holds_checked_spelling`] over a type.
pub fn holds_checked_spelling_ty(t: &Rc<Type>) -> bool {
    has_checked_spelling_ty(t, true)
}

/// 1 + the largest free local de Bruijn index of `t` (0 when it is locally
/// closed), from the bounds the node keeps for the local traversals
/// (`bounds.rs`). For a reader outside the kernel that pairs syntax with
/// captured entries — the elaborator's readback of a closure — and must not
/// pay for the entries the syntax cannot reach.
pub fn local_bound(t: &Rc<Term>) -> u32 {
    bounds::term_captures(t)
}

/// [`local_bound`] over a type.
pub fn local_bound_ty(t: &Rc<Type>) -> u32 {
    bounds::type_captures(t)
}
