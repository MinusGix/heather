//! The **value domain**: weak head normal forms with environments and
//! closures (docs/kernel/nbe-conversion-design.md §3).
//!
//! A value is a term (or type) reduced to weak head normal form, with every
//! sub-structure kept as an *environment plus syntax* rather than as a
//! substituted term. That is the point of the domain: an eliminator's β
//! extends an environment instead of copying a branch
//! (`issues/whnf-sharing-term-growth.md`).
//!
//! The domain is shaped so that the kernel's invariants are
//! **unrepresentable**, not merely unviolated:
//!
//! - [`Type::El`] has no value: it either decodes (and the value is the
//!   decoded former) or its encoding is stuck, in which case the value is
//!   [`VNeTy::El`]. Ch. 06's normal-form grammar `V := U^δ | El^l ν`, made
//!   structural.
//! - [`VTy::Vec`] / [`VTy::Fin`] / [`VTy::DVec`] exist only over a
//!   **non-canonical** length: at a canonical one they step, so the
//!   evaluator never builds them.
//! - `box` values ([`Val::BoxTy`], [`Val::BoxTm`]) carry raw syntax with
//!   **no environment**, so there is no environment in which the payload
//!   *could* be evaluated. Ch. 06's "reduction never enters a box", made
//!   structural (design §3.5).
//! - Variables have a two-part identity ([`Head::Var`] / [`Head::BaseVar`]):
//!   a de Bruijn **level** into the concrete entries of Γ, and a **depth**
//!   into the abstract prefix `g` of a [`CtxBase::Var`](crate::term::CtxBase::Var) context. Both are
//!   stable under pushing binders on the right, which is the only thing
//!   conversion ever does (design §3.2).
//!
//! Three namespaces, treated differently (design §3.1): locals go through
//! the environment; universe levels and globals stay **syntax**. A global
//! variable becomes a *glued* neutral ([`VNeutral::unfold`]).
//!
//! **Forcing is fallible everywhere.** There is no `Deref`, no infallible
//! accessor, no `unwrap`: laziness introduces new places an `OutOfFuel` can
//! originate and each one must be able to propagate (design §6). All forcing
//! lives in [`crate::eval`], which owns the fuel.
//!
//! `Debug` on every recursive type here is budget-bounded through
//! [`crate::fmt`]'s `node()` gate, per `CLAUDE.md`: an accidental `{:?}` on
//! a value must not OOM the machine. Closures print their *body syntax*
//! (itself bounded) and never force anything.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
#[cfg(feature = "value-metrics")]
use std::collections::BTreeMap;
use std::fmt;
use crate::rc::Rc;
use std::sync::Arc;
use typed_arena::Arena;

use crate::few_map::FewMap;
use crate::fmt::node;
use crate::level::Level;
use crate::term::{Branches, GlobalRef, GlobalVar, LocalCtx, LocalLevel, Motives, SubstTail, Term, Type};

pub mod algebra;
pub mod program;
pub mod shift;
pub mod transducer;

use self::transducer::Transducer;

use program::ContextProgram;

// ---------------------------------------------------------------------------
// Environments
// ---------------------------------------------------------------------------

/// A local environment: one entry per **concrete** binder in scope,
/// innermost first, as a region-backed persistent list so that pushing a
/// binder is one allocation and capturing it in a closure is a pointer copy.
///
/// The list may stop short of `len`: the entries it does not hold are the
/// outermost ones, and each is **the neutral variable at its own level**
/// ([`ValueArena::var`]). So the identity environment of a Γ is a length and
/// no list ([`Env::identity`]), every conversion starts from one without
/// allocating, and a binder pushed onto one with its own variable is the
/// next identity environment and not a cell ([`Env::push`]): there is one
/// spelling of each, which is what [`Env::ptr_eq`] compares.
///
/// De Bruijn *indices* resolve against it from the inside; anything past the
/// end is a variable of the abstract prefix `g` (see [`Lookup`]). Because
/// the list only ever grows on the right, the *level* `len - 1 - i` assigned
/// to an entry never changes — which is exactly why closures need no
/// shifting. The query arena is deliberately not repeated in this handle;
/// operations that allocate a new persistent cell receive it explicitly.
/// The handle also carries the **global-index offset** `gshift` of the syntax
/// read under it: the amount to add to a free global index of a body paired
/// with this environment to name the same Ψ binding ambiently
/// (`docs/kernel/lazy-global-offset-design.md`). It rides here rather than on the
/// closure because every site in the kernel that pairs syntax with an
/// environment does so through this handle, because it fits in the padding
/// (a closure is four words and its memo), and because [`Env::ident`]/[`Env::ptr_eq`] are
/// the identity of a syntactic closure — so two closures over the same body
/// at different offsets are already different objects to every memo.
///
/// The offset is always at **cutoff 0**: a closure whose body sits under a
/// global binder is built with its offset materialized (design §4), so a
/// global index read by the machine is always free in the body.
///
/// A **constant's** body is read at offset 0, since it mentions no global
/// variable (`DESIGN.md`, "Constants are addressed from the start of Ψ"). So
/// that the environment still says whose body it reads, the word that holds
/// the offset holds the constant's position instead, tagged
/// ([`Env::of_binding`], [`Env::binding`]). It is part of the identity like
/// the offset is, and a hint like the offset is: nothing in the kernel reads
/// it back.
#[derive(Clone, Copy)]
pub struct Env<'v> {
    node: Option<&'v EnvNode<'v>>,
    len: u32,
    /// The global offset, or with [`OWNER`] set the position of the constant
    /// whose body this environment reads (offset 0).
    scope: u32,
}

/// The projections [`ValueArena::subject`] passes before it needs a vector.
const NEAR: usize = 8;

/// How far past the levels already asked for [`ValueArena::var`] extends its
/// table in one request.
const VAR_TABLE_STEP: usize = 1 << 12;

/// The tag on [`Env::scope`] for "a constant's body": the same bit
/// [`GlobalVar`] spells a constant with.
const OWNER: u32 = 1 << 31;

struct EnvNode<'v> {
    val: &'v TmClo<'v>,
    rest: Option<&'v EnvNode<'v>>,
}

/// The result of resolving a de Bruijn index against an [`Env`].
pub enum Lookup<'v> {
    /// A concrete entry.
    Bound(&'v TmClo<'v>),
    /// A variable of the abstract prefix, at `depth` counted from the
    /// prefix's inner end.
    Base(u32),
}

impl<'v> Env<'v> {
    pub fn empty() -> Env<'v> {
        Env { node: None, len: 0, scope: 0 }
    }

    /// The empty environment at global offset `gshift` — the scope a
    /// definition's **unshifted** body is read in (design §5).
    pub fn at(gshift: u32) -> Env<'v> {
        debug_assert!(gshift & OWNER == 0, "a global offset past 2^31");
        Env { node: None, len: 0, scope: gshift }
    }

    /// The empty environment the stored body of the binding `var` names is
    /// read in: a variable's at the offset past it, a constant's at none.
    pub fn of_binding(var: GlobalVar) -> Env<'v> {
        match var.view() {
            GlobalRef::Var(i) => Env::at(i + 1),
            GlobalRef::Const(p) => Env { node: None, len: 0, scope: OWNER | p },
        }
    }

    /// The global-index offset of syntax read under this environment.
    pub fn gshift(&self) -> u32 {
        if self.scope & OWNER != 0 { 0 } else { self.scope }
    }

    /// The binding whose stored body this environment was made to read
    /// ([`Env::of_binding`]), in the ambient Ψ, if it was made for one. A
    /// **candidate** only: an environment built at a bare offset
    /// ([`Env::at`]) answers the variable that offset is one past, whether
    /// or not it reads that variable's body. A reader that acts on it
    /// checks the syntax it holds against the binding by identity.
    pub fn binding(&self) -> Option<GlobalVar> {
        if self.scope & OWNER != 0 {
            Some(GlobalVar::constant(self.scope & !OWNER))
        } else {
            self.scope.checked_sub(1).map(GlobalVar::index)
        }
    }

    /// The same entries, for syntax that is **already** ambient — what the
    /// materializing sites of design §5 pair their shifted syntax with.
    pub fn with_gshift(&self, gshift: u32) -> Env<'v> {
        debug_assert!(gshift & OWNER == 0, "a global offset past 2^31");
        Env { scope: gshift, ..*self }
    }

    /// The number of concrete entries.
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// True when this is `Env::identity(self.len)` with no extended frames and
    /// no global shift or constant owner tag (pure ambient identity scope).
    #[inline]
    pub(crate) fn is_ambient_identity(&self) -> bool {
        self.node.is_none() && self.scope == 0
    }

    /// Object identity as a hashable key: the head node's address and the
    /// length, which is exactly what [`Env::ptr_eq`] compares. Two closures
    /// with the same body and the same key denote the same value, so a
    /// verdict about one is a verdict about the other.
    pub fn ident(&self) -> (usize, u32, u32) {
        (self.node.map_or(0, |n| n as *const EnvNode<'v> as usize), self.len, self.scope)
    }

    /// Object identity: the same spine (both empty, or one shared head
    /// node). Two identical environments answer every lookup identically,
    /// so a closure body evaluated under either denotes the same value.
    pub fn ptr_eq(a: &Env<'v>, b: &Env<'v>) -> bool {
        a.len == b.len
            && a.scope == b.scope
            && match (&a.node, &b.node) {
                (None, None) => true,
                (Some(x), Some(y)) => std::ptr::eq(*x, *y),
                _ => false,
            }
    }

    /// Pointwise object identity of two environment spines. Shared tails end
    /// the walk immediately; otherwise every corresponding captured value
    /// must be the same arena-owned closure. This is stronger than semantic
    /// equality but cheaper than conversion, and is stable for the lifetime
    /// of the query's arena.
    pub fn values_ptr_eq(a: &Env<'v>, b: &Env<'v>) -> bool {
        Self::values_ptr_eq_prefix(a, b, a.len())
    }

    /// Pointwise identity for only the `used` innermost entries.
    ///
    /// A closure body whose largest free de Bruijn index is below `used`
    /// cannot observe the older captured tail. Equal-length environments are
    /// still required so the same index denotes the same binder/base slot.
    pub fn values_ptr_eq_prefix(a: &Env<'v>, b: &Env<'v>, used: u32) -> bool {
        let len = a.len;
        if len != b.len {
            return false;
        }
        let (mut x, mut y) = (a.node, b.node);
        let mut remaining = used.min(len);
        while remaining > 0 {
            match (x, y) {
                (None, None) => return true,
                (Some(nx), Some(ny)) if std::ptr::eq(nx, ny) => return true,
                (Some(nx), Some(ny)) if std::ptr::eq(nx.val, ny.val) => {
                    x = nx.rest;
                    y = ny.rest;
                    remaining -= 1;
                }
                _ => return false,
            }
        }
        true
    }

    /// `ρ, v` — one more binder, innermost.
    pub fn push(&self, arena: &'v ValueArena<'v>, val: &'v TmClo<'v>) -> Env<'v> {
        // An identity environment extended by its own next variable is the
        // next identity environment.
        if self.node.is_none() && arena.is_var(val, self.len) {
            return Env { node: None, len: self.len + 1, scope: self.scope };
        }
        #[cfg(feature = "value-metrics")]
        if let Some(m) = arena.metrics {
            ValueMetrics::bump(&m.inner.env_nodes);
        }
        let node = EnvNode { val, rest: self.node };
        Env {
            node: Some(arena.envs.alloc(&arena.tally, node)),
            len: self.len + 1,
            scope: self.scope,
        }
    }

    /// Push several binders, `vals[0]` outermost (the order the branch
    /// telescopes and the β-rules write them).
    pub fn extend(&self, arena: &'v ValueArena<'v>, vals: &[&'v TmClo<'v>]) -> Env<'v> {
        let mut e = *self;
        for v in vals {
            e = e.push(arena, v);
        }
        e
    }

    /// Resolve a de Bruijn index (0 = innermost). An entry the list does not
    /// hold is the variable at its level, as the arena's one closure of it.
    pub fn lookup(&self, arena: &'v ValueArena<'v>, i: u32) -> Lookup<'v> {
        let len = self.len();
        if i >= len {
            return Lookup::Base(i - len);
        }
        let mut cur = self.node;
        let mut k = i;
        loop {
            let Some(n) = cur else {
                return Lookup::Bound(arena.var(LocalLevel(len - 1 - i)));
            };
            if k == 0 {
                return Lookup::Bound(n.val);
            }
            k -= 1;
            cur = n.rest;
        }
    }

    /// Pure lookup of a bound de Bruijn index without allocating in an arena:
    /// returns `Some(Ok(clo))` for an explicit closure entry, `Some(Err(lvl))`
    /// for the identity prefix, or `None` for a base variable.
    #[inline]
    pub fn lookup_bound(&self, i: u32) -> Option<Result<&'v TmClo<'v>, LocalLevel>> {
        let len = self.len();
        if i >= len {
            return None;
        }
        let mut cur = self.node;
        let mut k = i;
        loop {
            let Some(n) = cur else {
                return Some(Err(LocalLevel(len - 1 - i)));
            };
            if k == 0 {
                return Some(Ok(n.val));
            }
            k -= 1;
            cur = n.rest;
        }
    }

    /// The identity environment of a Γ with `n` concrete entries: entry `j`
    /// (counted from the *outer* end) is the neutral variable at level `j`.
    /// This is the environment at the root of a conversion.
    ///
    /// It is a length: no cell is allocated, every identity environment is a
    /// prefix of every longer one, and two of one length are one object.
    pub fn identity(n: u32) -> Env<'v> {
        Env { node: None, len: n, scope: 0 }
    }

    /// The outermost `n` entries — the identity environment of a Γ-prefix.
    pub fn prefix(&self, n: u32) -> Env<'v> {
        let mut cur = *self;
        while cur.len() > n {
            match cur.node {
                Some(node) => {
                    cur.node = node.rest;
                    cur.len -= 1;
                }
                None => {
                    cur.len = n;
                    break;
                }
            }
        }
        cur
    }

    /// The entries the list holds, **outermost first** — the order
    /// [`Env::extend`] wants — and the length of the identity prefix under
    /// them. Used by the outer-namespace maps, which have to rebuild the
    /// list; the prefix is variables, which those maps leave alone.
    pub fn held(&self) -> (u32, Vec<&'v TmClo<'v>>) {
        let mut out = Vec::new();
        let mut cur = self.node;
        while let Some(n) = cur {
            out.push(n.val);
            cur = n.rest;
        }
        out.reverse();
        (self.len - out.len() as u32, out)
    }
}

/// Structural identity of a pushed binder's type closure for
/// [`ValueArena::push_scope_id`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ScopeTyKey {
    Nat,
    Unit(Level),
    Empty(Level),
    SEmpty(Level),
    Ty(Level),
    /// Closed `El(level, Global(Const(p), []))`: a non-polymorphic named type
    /// (`Bool`, `Int`, `Rat`, `Dyadic`, ...), canonical across `Rc` allocations
    /// and `Syn`/`El` representations.
    ElConst(Level, u32),
    /// Syntactic closure `(body_ptr, scope_env_id, gshift)`.
    Syn(usize, u64, u32),
    Val(usize),
    El(Level, usize),
    Vec(Level, usize, usize),
}

/// Region storage for one conversion/evaluation query. Semantic graph edges
/// borrow this region, so releasing a query drops flat arena storage rather
/// than recursively walking a reference-counted graph.
pub struct ValueArena<'v> {
    #[cfg(feature = "value-metrics")]
    metrics: Option<&'v ValueMetrics>,
    /// How many closures of each sort hold a value, for the metrics' peaks.
    #[cfg(feature = "value-metrics")]
    forced: (Cell<usize>, Cell<usize>),
    /// The probed class of each `Nat` fold step (`eval/probe.rs`), by the
    /// step's [`TmClo::ident_under`] its two binders: the class depends on
    /// nothing but what the step's body reads and the definitions, which are
    /// fixed for one arena. Not the closure's address: every unfolding of a
    /// definition whose body holds the fold allocates a fresh step closure
    /// over that call's arguments, and a step that reads none of them would be
    /// re-probed once per call (issues/native-certificate-pieces-remaining-cost.md).
    /// The key's addresses are kept alive by the arena's closures, as for
    /// `transducers`'.
    fold_classes: RefCell<PtrMap<CloId, Rc<algebra::FoldClass>>>,
    /// How many fold probes are running, one inside another
    /// (`eval/probe.rs`): each takes the block of reserved levels at its
    /// depth, so no probe reads another's variables as its own.
    probe_depth: Cell<u32>,
    /// Monotonic counter assigning a distinct id to each `Γ`/`Ψ` branch in
    /// conversion (`conv::Env::scope_id`), preventing conversion memo hits
    /// from crossing between unrelated binder branches that share an
    /// `Env::identity(depth)` closure.
    scope_gen: Cell<u64>,
    /// Structural interning of `push_entry` scopes: `(parent_scope_id,
    /// entry_type_identity, level) -> scope_id`. Two pushes of the exact same
    /// binder type under one parent scope represent the exact same `Γ` and
    /// share verdicts, while pushes of different binder types stay distinct
    /// (`issues/soundness-fixes-x86-fuel-regression.md`).
    scope_intern: RefCell<PtrMap<(u64, ScopeTyKey, Level), u64>>,
    /// Structural interning of the observable local-env prefix for
    /// [`ScopeTyKey::Syn`]: `(parent_env_id, tm_clo_ptr) -> env_id`.
    scope_env_intern: RefCell<PtrMap<(u64, usize), u64>>,
    /// Closed closures' values, by [`TmClo::closed_ident`]
    /// ([`ValueArena::memo_closed`]); kept, like a closure's own memo, for
    /// the query, and alive by the same argument as `transducers`' keys.
    closed_values: RefCell<PtrMap<CloId, &'v Val<'v>>>,
    closed_any: Cell<bool>,
    /// Whether each element type satisfies the bit criterion, and with what
    /// injections (`docs/kernel/native-bitvector-values-design.md` §3.1), by the
    /// element closure's identity. Decided once per type, beside the fold
    /// classes and for the same reason: the verdict depends on nothing but
    /// the closure and the definitions, both fixed for one arena.
    bit_types: RefCell<PtrMap<*const TyClo<'v>, Option<&'v BitTy<'v>>>>,
    bit_tys: Region<BitTy<'v>>,
    /// The transducer class of a width fold, keyed on **both** the step and
    /// the motive: the argument modes are read off the motive, so two
    /// eliminations sharing a step but not a motive are two questions
    /// (`eval/transduce.rs`).
    ///
    /// The key is the closures' [`TmClo::ident_under`] their binders, not
    /// their addresses: the evaluator allocates a fresh closure cell at
    /// every `Term::ElimNat` it evaluates, so an address key re-probes the
    /// same fold once per occurrence — which for this class is a walk of
    /// the motive and one application of the step per table entry; the
    /// environment's entries are left out when the step reads none of them,
    /// as `take_low`'s and `drop_low`'s do not, each call's unfolding
    /// otherwise being a new identity. The identity's addresses are a
    /// syntax `Rc` and an environment node, both of which the arena's own
    /// closures keep alive for as long as this map lives, so neither can be
    /// freed and reused underneath it. A [`PtrMap`], because the lookup sits
    /// on every opaque `Nat` fold's step, where the default hasher over five
    /// words is a visible constant.
    transducers: RefCell<PtrMap<(CloId, CloId), Option<Rc<Transducer>>>>,
    /// The closures that glue a sealed theorem proof to its use
    /// (`Eval::unseal`), with the proof's absolute Ψ index: forcing one is
    /// the unsealing, recorded then (`crate::unseal`). Rare — one per stuck
    /// elimination on a sealed theorem — so a list, and `sealed_any` keeps
    /// the check off every other force.
    sealed_glues: RefCell<Vec<(*const TmClo<'v>, usize)>>,
    sealed_any: Cell<bool>,
    /// [`Eval::fire_elim_w`](crate::eval::Eval)'s environment-free syntax —
    /// the recursive eliminator and the ih's domain, both weakened past the
    /// `a`/`f` slots — by the identity of the eliminator's four bodies.
    /// Building it shifts the whole step (a `match`'s every arm), and an
    /// eliminator fires once per node it walks, so without this a run over a
    /// tier-2 tree would pay a copy of its matches at every step. The entry holds
    /// the bodies it is keyed on, so no address is freed and reused under it.
    w_ih: RefCell<PtrMap<[usize; 4], Rc<WIhSyntax>>>,
    /// The value of an application `k y` that a projection eliminates, by
    /// the closures `k` and `y` are bound to (`Eval::eval_projected`): the
    /// two halves of a tier-2 function child, `λy. fst(k y)` and
    /// `λy. snd(k y)`, read one application instead of evaluating it twice
    /// (issues/tier2-left-nested-bind-cost.md). The keys are arena closures,
    /// which live as long as this map, so no address is freed and reused
    /// under it; kept for the query like the force cache.
    shared_apps: RefCell<ValueCache<(usize, usize), &'v Val<'v>>>,
    /// The neutral variable at each concrete level, as one closure
    /// ([`ValueArena::var`]).
    vars: RefCell<Vec<&'v TmClo<'v>>>,
    /// The closure of each term a description is instantiated at, by the
    /// term's node and the Γ-length it is scoped at
    /// ([`ValueArena::subject`]). The entry holds the node, so its address
    /// stays its own while the arena lives.
    subjects: RefCell<FewMap<(usize, u32), (Rc<Term>, &'v TmClo<'v>)>>,
    /// Shared-DAG syntactic term closures (`ValueArena::tm_syn`): when a
    /// compound `Rc<Term>` has `strong_count > 1`, intern `(scope_id,
    /// env.ident(), Rc::as_ptr(body))` in a compact lossless 16-byte/slot
    /// open-addressing table so evaluation forces shared DAG subterms once
    /// and conversion's memo hits on every reuse within the same `Γ` branch
    /// (while distinct `Γ` branches get distinct `TmClo`s via `scope_id`).
    /// The arena-owned `TmClo::Syn` retains `Rc::clone(body)` for `'v`,
    /// preventing pointer ABA.
    shared_syn: RefCell<SharedSynTable<'v>>,
    /// The two eliminations [`ValueArena::subject`] pends, made once.
    projections: [Cell<Option<&'v Elim<'v>>>; 2],
    /// An evaluation run's emptied continuation and owned-elimination stacks,
    /// kept in one `RefCell` so `Eval::new` / `Drop` pay a single borrow
    /// ([`ValueArena::lend_stacks`]).
    stacks: RefCell<(Vec<crate::eval::Frame<'v>>, Vec<Elim<'v>>)>,
    tally: Tally,
    envs: Region<EnvNode<'v>>,
    /// The forced values themselves (`issues/value-cache-memo-in-arena.md`):
    /// a value is born here, so forcing a node is a bump of this region
    /// rather than a heap allocation beside it, and the memo above holds a
    /// borrow of it rather than a reference count.
    vals: Region<Val<'v>>,
    vtys: Region<VTy<'v>>,
    neutrals: Region<VNeutral<'v>>,
    elim_cells: Region<Elim<'v>>,
    elims: Region<ElimNode<'v>>,
    terms: Region<TmClo<'v>>,
    types: Region<TyClo<'v>>,
    sig_anns: Region<SigAnn<'v>>,
    pair_anns: Region<PairAnn<'v>>,
    sum_anns: Region<SumAnn<'v>>,
    pi_anns: Region<PiAnn<'v>>,
    elim_nats: Region<ElimNatElim<'v>>,
    elim_squashes: Region<ElimSquashElim<'v>>,
    elim_cases: Region<CaseElim<'v>>,
    elim_ws: Region<ElimWElim<'v>>,
    elim_wfs: Region<ElimWfElim<'v>>,
    elim_iwfs: Region<ElimIWfElim<'v>>,
    elim_js: Region<JElim<'v>>,
    ty_vecs: Region<TyCloVec<'v>>,
    bit_runs: Region<BitRunVal<'v>>,
    sups: Region<SupVal<'v>>,
    supfs: Region<SupfVal<'v>>,
    corecs: Region<CorecVal<'v>>,
}

/// One of a [`ValueArena`]'s typed regions: a `typed_arena::Arena` made at
/// its first allocation.
///
/// `Arena::new` allocates its first chunk up front. A value arena is built
/// per conversion query and holds ten regions, most queries are small and
/// put something in a few of them, and the rest would be chunks allocated
/// and freed unread, a visible constant on a query as small as one β-step.
/// A region that is used grows exactly as the arena under it does.
struct Region<T>(std::cell::OnceCell<Arena<T>>);

impl<T> Region<T> {
    fn new() -> Region<T> {
        Region(std::cell::OnceCell::new())
    }

    #[inline(always)]
    #[allow(clippy::mut_from_ref)]
    fn alloc(&self, tally: &Tally, value: T) -> &mut T {
        tally.0.set(tally.0.get() + std::mem::size_of::<T>());
        let arena = match self.0.get() {
            Some(a) => a,
            None => self.init(),
        };
        arena.alloc(value)
    }

    #[cold]
    #[inline(never)]
    fn init(&self) -> &Arena<T> {
        self.0.get_or_init(Arena::new)
    }

    /// How many values it holds.
    #[cfg(test)]
    fn len(&self) -> usize {
        self.0.get().map_or(0, Arena::len)
    }
}

/// The bytes a [`ValueArena`]'s regions hold, counted as they are allocated,
/// and reported to [`crate::stats::arena_peak_bytes`] when the arena is
/// released. A field of its own because the arena's other fields borrow the
/// arena: a `Drop` on the arena itself would make the borrow checker demand
/// that `'v` outlive it.
#[derive(Default)]
struct Tally(Cell<usize>);

impl Drop for Tally {
    fn drop(&mut self) {
        crate::stats::arena_peak_bytes(self.0.get() as u64);
    }
}

/// Aggregate, observational counters for value-machine regions.
///
/// A caller explicitly lends this collector to every region it wants to
/// measure. The ordinary [`ValueArena::new`] path has no collector, so it
/// measures nothing. The `value-metrics` feature compiles the counters in; ordinary
/// builds contain neither the collector pointer nor counted-event branches.
/// There is no global or thread-local instrumentation state.
#[derive(Clone, Default)]
pub struct ValueMetrics {
    inner: Rc<ValueMetricCells>,
}

#[derive(Default)]
struct ValueMetricCells {
    /// The typing seam's conversion **misses** — every `Tc::conv_ty` query
    /// that got past the syntactic shortcut and the gate memo and paid for a
    /// value-domain comparison — bucketed by the (expected, inferred) head
    /// pair, with the count, the total wall nanoseconds, and an exact
    /// first-difference excerpt of the first miss in each bucket
    /// (issues/perf-profile-build-target.md). Compiled in only with the
    /// feature; the ordinary build has neither the table nor the clock.
    #[cfg(feature = "value-metrics")]
    conv_misses: RefCell<BTreeMap<(&'static str, &'static str), ConvMissBucket>>,
    /// The declaration currently being checked, as the elaborator names it
    /// around its item bracket (`Elaborator::elab_module_source`); every miss
    /// recorded while it is set is attributed to it
    /// (issues/conv-miss-sampler-item-attribution.md). `None` outside any
    /// item, and always `None` without the feature.
    #[cfg(feature = "value-metrics")]
    current_item: RefCell<Option<Arc<str>>>,
    arenas: Cell<u64>,
    env_nodes: Cell<u64>,
    term_closures: Cell<u64>,
    type_closures: Cell<u64>,
    /// The memo counters count table events: a lookup, a hit, a new key.
    /// They are not allocation counts — the value an insert records was
    /// born in the arena when it was forced, memoized or not
    /// (`issues/value-cache-memo-in-arena.md`).
    term_cache_lookups: Cell<u64>,
    term_cache_hits: Cell<u64>,
    term_cache_inserts: Cell<u64>,
    term_cache_peak: Cell<u64>,
    type_cache_lookups: Cell<u64>,
    type_cache_hits: Cell<u64>,
    type_cache_inserts: Cell<u64>,
    type_cache_peak: Cell<u64>,
}

/// One bucket of [`ValueMetrics`]'s conversion-miss table.
#[cfg(feature = "value-metrics")]
#[derive(Default)]
struct ConvMissBucket {
    count: u64,
    ns: u64,
    first: Option<String>,
    /// Per-item share of this bucket: (count, total ns) keyed by the item
    /// name current when the miss was recorded. Misses outside any item
    /// (imports, replay, generated definitions minted between items) are
    /// keyed by the empty name.
    items: BTreeMap<Arc<str>, (u64, u64)>,
}

/// A copyable snapshot of [`ValueMetrics`]. Counts aggregate every profiled
/// region since the collector was created or last reset; cache peaks are the
/// largest resident set in any one region, not a sum across regions.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct ValueMetricsSnapshot {
    pub arenas: u64,
    pub env_nodes: u64,
    pub term_closures: u64,
    pub type_closures: u64,
    pub term_cache_lookups: u64,
    pub term_cache_hits: u64,
    pub term_cache_inserts: u64,
    pub term_cache_peak: u64,
    pub type_cache_lookups: u64,
    pub type_cache_hits: u64,
    pub type_cache_inserts: u64,
    pub type_cache_peak: u64,
}

impl ValueMetrics {
    pub fn snapshot(&self) -> ValueMetricsSnapshot {
        ValueMetricsSnapshot {
            arenas: self.inner.arenas.get(),
            env_nodes: self.inner.env_nodes.get(),
            term_closures: self.inner.term_closures.get(),
            type_closures: self.inner.type_closures.get(),
            term_cache_lookups: self.inner.term_cache_lookups.get(),
            term_cache_hits: self.inner.term_cache_hits.get(),
            term_cache_inserts: self.inner.term_cache_inserts.get(),
            term_cache_peak: self.inner.term_cache_peak.get(),
            type_cache_lookups: self.inner.type_cache_lookups.get(),
            type_cache_hits: self.inner.type_cache_hits.get(),
            type_cache_inserts: self.inner.type_cache_inserts.get(),
            type_cache_peak: self.inner.type_cache_peak.get(),
        }
    }

    pub fn reset(&self) {
        let zero = ValueMetricsSnapshot::default();
        self.inner.arenas.set(zero.arenas);
        self.inner.env_nodes.set(zero.env_nodes);
        self.inner.term_closures.set(zero.term_closures);
        self.inner.type_closures.set(zero.type_closures);
        self.inner.term_cache_lookups.set(zero.term_cache_lookups);
        self.inner.term_cache_hits.set(zero.term_cache_hits);
        self.inner.term_cache_inserts.set(zero.term_cache_inserts);
        self.inner.term_cache_peak.set(zero.term_cache_peak);
        self.inner.type_cache_lookups.set(zero.type_cache_lookups);
        self.inner.type_cache_hits.set(zero.type_cache_hits);
        self.inner.type_cache_inserts.set(zero.type_cache_inserts);
        self.inner.type_cache_peak.set(zero.type_cache_peak);
        #[cfg(feature = "value-metrics")]
        self.inner.conv_misses.borrow_mut().clear();
    }

    /// Record one typing-seam conversion miss (see
    /// [`ValueMetricCells::conv_misses`]). `excerpt` is rendered only for the
    /// first miss of a bucket, so its cost is paid once per head pair.
    #[cfg(feature = "value-metrics")]
    pub fn record_conv_miss(
        &self,
        heads: (&'static str, &'static str),
        ns: u64,
        excerpt: impl FnOnce() -> String,
    ) {
        let mut misses = self.inner.conv_misses.borrow_mut();
        let bucket = misses.entry(heads).or_default();
        bucket.count += 1;
        bucket.ns = bucket.ns.saturating_add(ns);
        if bucket.first.is_none() {
            bucket.first = Some(excerpt());
        }
        let item = self
            .inner
            .current_item
            .borrow()
            .clone()
            .unwrap_or_else(|| Arc::from(""));
        let share = bucket.items.entry(item).or_default();
        share.0 += 1;
        share.1 = share.1.saturating_add(ns);
    }

    /// The item named by [`ValueMetrics::set_current_item`], if any.
    #[cfg(feature = "value-metrics")]
    pub fn current_item(&self) -> Option<Arc<str>> {
        self.inner.current_item.borrow().clone()
    }

    /// Name the declaration whose misses are recorded from now on (`None`
    /// between items). A no-op without the `value-metrics` feature, so the
    /// elaborator's item bracket can call it unconditionally when a
    /// collector is enabled.
    pub fn set_current_item(&self, item: Option<Arc<str>>) {
        #[cfg(feature = "value-metrics")]
        {
            *self.inner.current_item.borrow_mut() = item;
        }
        #[cfg(not(feature = "value-metrics"))]
        let _ = item;
    }

    /// The conversion-miss table as text, heaviest bucket first: one line per
    /// (expected, inferred) head pair with its count and total seconds, then
    /// the first miss's exact first-difference excerpt. Empty without the
    /// feature.
    pub fn conv_miss_report(&self) -> String {
        #[cfg(feature = "value-metrics")]
        {
            use std::fmt::Write as _;
            let misses = self.inner.conv_misses.borrow();
            let mut rows: Vec<_> = misses.iter().collect();
            rows.sort_by_key(|(_, b)| std::cmp::Reverse(b.ns));
            let mut out = String::new();
            // Per item: its heaviest bucket, gathered while walking the
            // buckets below. Keyed by name; the value is (ns in that bucket,
            // its heads, count) so the print is one line per item.
            let mut per_item: BTreeMap<Arc<str>, (u64, (&str, &str), u64, u64)> = BTreeMap::new();
            for ((expected, inferred), bucket) in rows {
                let _ = writeln!(
                    out,
                    "conv miss expected={expected} inferred={inferred} count={} total={:.3}s",
                    bucket.count,
                    bucket.ns as f64 / 1e9,
                );
                let mut items: Vec<_> = bucket.items.iter().collect();
                items.sort_by_key(|(_, (_, ns))| std::cmp::Reverse(*ns));
                for (item, (count, ns)) in items.iter().take(3) {
                    let name = if item.is_empty() { "<no item>" } else { item };
                    let _ = writeln!(
                        out,
                        "    item {name} count={count} total={:.3}s",
                        *ns as f64 / 1e9,
                    );
                }
                for (item, (count, ns)) in &bucket.items {
                    let entry = per_item
                        .entry(item.clone())
                        .or_insert((0, (expected, inferred), 0, 0));
                    entry.3 = entry.3.saturating_add(*ns);
                    if *ns > entry.0 {
                        *entry = (*ns, (expected, inferred), *count, entry.3);
                    }
                }
                if let Some(first) = &bucket.first {
                    for line in first.lines() {
                        let _ = writeln!(out, "    {line}");
                    }
                }
            }
            let mut items: Vec<_> = per_item.into_iter().collect();
            items.sort_by_key(|(_, (_, _, _, total))| std::cmp::Reverse(*total));
            for (item, (ns, (expected, inferred), count, total)) in items {
                let name = if item.is_empty() { "<no item>" } else { &item };
                let _ = writeln!(
                    out,
                    "conv miss item {name} total={:.3}s top expected={expected} inferred={inferred} count={count} total={:.3}s",
                    total as f64 / 1e9,
                    ns as f64 / 1e9,
                );
            }
            out
        }
        #[cfg(not(feature = "value-metrics"))]
        {
            String::new()
        }
    }

    #[cfg(feature = "value-metrics")]
    fn bump(cell: &Cell<u64>) {
        cell.set(cell.get().saturating_add(1));
    }

    #[cfg(feature = "value-metrics")]
    fn record_peak(cell: &Cell<u64>, resident: usize) {
        cell.set(cell.get().max(resident as u64));
    }
}

impl ValueMetricsSnapshot {
    /// Per-counter delta between two snapshots of the same collector.
    ///
    /// Cache peaks are high-water marks rather than event counters, so their
    /// delta records only growth beyond the previous high-water mark.
    pub fn saturating_sub(self, earlier: ValueMetricsSnapshot) -> ValueMetricsSnapshot {
        macro_rules! delta {
            ($field:ident) => {
                self.$field.saturating_sub(earlier.$field)
            };
        }
        ValueMetricsSnapshot {
            arenas: delta!(arenas),
            env_nodes: delta!(env_nodes),
            term_closures: delta!(term_closures),
            type_closures: delta!(type_closures),
            term_cache_lookups: delta!(term_cache_lookups),
            term_cache_hits: delta!(term_cache_hits),
            term_cache_inserts: delta!(term_cache_inserts),
            term_cache_peak: delta!(term_cache_peak),
            type_cache_lookups: delta!(type_cache_lookups),
            type_cache_hits: delta!(type_cache_hits),
            type_cache_inserts: delta!(type_cache_inserts),
            type_cache_peak: delta!(type_cache_peak),
        }
    }
}

/// The hasher for tables keyed by this kernel's own addresses and small
/// integers (closure addresses, scope lengths, node addresses).
/// `RandomState`'s SipHash on such a key costs more than the lookup it
/// protects, and there is nothing to protect: the keys are this process's
/// own allocations, not attacker-chosen input, so a multiply mix is exactly
/// as good a hash and an order of magnitude cheaper.
///
/// `finish` rotates the product. A product's low bits depend only on its
/// factors' low bits, an aligned address has four that are zero, and the
/// table picks a bucket by the hash's low bits: returned unrotated, every
/// key would start its probe at a multiple of sixteen.
#[derive(Default, Clone, Copy)]
pub(crate) struct PtrHasher(u64);

impl std::hash::Hasher for PtrHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }
    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }
}

pub(crate) type PtrMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<PtrHasher>>;

/// A memo from an arena's own closures (or pairs of them) to the values
/// they forced to. It keeps every entry for as long as the arena lives: see
/// [`ValueArena::cache_tm`] for why that is a constant factor over the arena
/// and not a bound to choose.
struct ValueCache<K, V> {
    values: PtrMap<K, V>,
}

impl<K: Copy + Eq + std::hash::Hash, V: Copy> ValueCache<K, V> {
    fn new() -> ValueCache<K, V> {
        ValueCache { values: PtrMap::default() }
    }

    fn get(&self, key: K) -> Option<V> {
        self.values.get(&key).copied()
    }

    /// Remember `value` for `key`; whether it was new.
    fn insert(&mut self, key: K, value: V) -> bool {
        match self.values.entry(key) {
            std::collections::hash_map::Entry::Occupied(_) => false,
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(value);
                true
            }
        }
    }
}

#[derive(Clone, Copy)]
struct SharedSynSlot<'v> {
    hash32: u32,
    scope: u32,
    clo: Option<&'v TmClo<'v>>,
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(std::mem::size_of::<SharedSynSlot<'_>>() == 16);
};

impl<'v> SharedSynSlot<'v> {
    const EMPTY: Self = Self { hash32: 0, scope: 0, clo: None };
}

/// Compact lossless open-addressing table for [`ValueArena::tm_syn`].
///
/// Storing `(hash32: u32, scope: u32, clo: Option<&TmClo>)` is 16 bytes/slot
/// (4 slots per cache line, 3× denser than `PtrMap`'s 48-byte entry) because
/// the key's `(env, body)` already lives inside `TmClo::Syn` in the arena.
/// Probing checks `hash32` and `scope` before touching `clo` (avoiding
/// pointer chases on misses), and `grow_and_insert` re-buckets straight from
/// `slot.hash32` with zero `TmClo` dereferences or rehashing.
struct SharedSynTable<'v> {
    slots: Vec<SharedSynSlot<'v>>,
    used: usize,
}

impl<'v> SharedSynTable<'v> {
    const INIT_SLOTS: usize = 16;

    const fn new() -> Self {
        Self { slots: Vec::new(), used: 0 }
    }

    #[inline(always)]
    fn hash32(body_ptr: usize, env_node: usize, env_meta: u64, scope: u32) -> u32 {
        let mut h = (body_ptr as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        h ^= (env_node as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h ^= env_meta.wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= u64::from(scope).wrapping_mul(0x517c_c1b7_2722_0a95);
        h ^= h >> 30;
        ((h.wrapping_mul(0xbf58_476d_1ce4_e5b9)) >> 32) as u32
    }

    #[inline]
    fn get_or_insert(
        &mut self,
        body_ptr: usize,
        env: Env<'v>,
        scope: u32,
        make: impl FnOnce() -> &'v TmClo<'v>,
    ) -> &'v TmClo<'v> {
        let (env_node, env_len, env_scope) = env.ident();
        let env_meta = (u64::from(env_len) << 32) | u64::from(env_scope);
        let hash32 = Self::hash32(body_ptr, env_node, env_meta, scope);

        let len = self.slots.len();
        if len == 0 {
            let clo = make();
            self.slots = vec![SharedSynSlot::EMPTY; Self::INIT_SLOTS];
            let idx = (hash32 as usize) & (Self::INIT_SLOTS - 1);
            self.slots[idx] = SharedSynSlot { hash32, scope, clo: Some(clo) };
            self.used = 1;
            return clo;
        }
        let mask = len - 1;
        let mut idx = (hash32 as usize) & mask;
        loop {
            let slot = self.slots[idx];
            let Some(clo) = slot.clo else {
                let clo = make();
                if (self.used + 1) * 2 > len {
                    self.grow_and_insert(hash32, scope, clo);
                } else {
                    self.slots[idx] = SharedSynSlot { hash32, scope, clo: Some(clo) };
                    self.used += 1;
                }
                return clo;
            };
            if slot.hash32 == hash32 && slot.scope == scope && clo.matches_syn(env, body_ptr) {
                return clo;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn grow_and_insert(&mut self, hash32: u32, scope: u32, clo: &'v TmClo<'v>) {
        let new_len = self.slots.len() * 4;
        let mask = new_len - 1;
        let old = std::mem::replace(&mut self.slots, vec![SharedSynSlot::EMPTY; new_len]);
        for slot in old {
            if slot.clo.is_none() {
                continue;
            }
            let mut idx = (slot.hash32 as usize) & mask;
            while self.slots[idx].clo.is_some() {
                idx = (idx + 1) & mask;
            }
            self.slots[idx] = slot;
        }
        let mut idx = (hash32 as usize) & mask;
        while self.slots[idx].clo.is_some() {
            idx = (idx + 1) & mask;
        }
        self.slots[idx] = SharedSynSlot { hash32, scope, clo: Some(clo) };
        self.used += 1;
    }
}

/// One [`ValueArena`] `w_ih` entry: the syntax it was built from, and what
/// was built.
pub(crate) struct WIhSyntax {
    pub(crate) levels: [Level; 3],
    /// The bodies the entry is keyed on, held so their addresses stay theirs.
    pub(crate) _keep: (Rc<Type>, Rc<Type>, Rc<Type>, Rc<Term>),
    /// `elim_W` at `f y`, in `(Γ, a, f, y)`.
    pub(crate) rec: Rc<Term>,
    /// The ih's domain `T[a/x]`, in `(Γ, a, f)`.
    pub(crate) dom: Rc<Type>,
}

impl<'v> ValueArena<'v> {
    /// The memoized [`WIhSyntax`] for these bodies at these levels, or the
    /// one `build` makes, remembered.
    pub(crate) fn w_ih_syntax(
        &self,
        levels: [&Level; 3],
        bodies: (&Rc<Type>, &Rc<Type>, &Rc<Type>, &Rc<Term>),
        build: impl FnOnce() -> WIhSyntax,
    ) -> Rc<WIhSyntax> {
        let (shape, pos, motive, step) = bodies;
        let key = [
            Rc::as_ptr(shape) as usize,
            Rc::as_ptr(pos) as usize,
            Rc::as_ptr(motive) as usize,
            Rc::as_ptr(step) as usize,
        ];
        if let Some(hit) = self.w_ih.borrow().get(&key) {
            if hit.levels.iter().zip(levels).all(|(a, b)| a == b) {
                return Rc::clone(hit);
            }
        }
        let built = Rc::new(build());
        self.w_ih.borrow_mut().insert(key, Rc::clone(&built));
        built
    }

    /// See `shared_apps`.
    pub(crate) fn shared_app(&self, key: (usize, usize)) -> Option<&'v Val<'v>> {
        self.shared_apps.borrow().get(key)
    }

    pub(crate) fn cache_shared_app(&self, key: (usize, usize), value: &'v Val<'v>) {
        self.shared_apps.borrow_mut().insert(key, value);
    }

    /// The continuation and owned-elimination stacks for one evaluation run:
    /// the ones the last run handed back, with their capacities, or empty ones
    /// while another run holds them (a run made inside a run).
    #[inline]
    pub(crate) fn lend_stacks(&self) -> (Vec<crate::eval::Frame<'v>>, Vec<Elim<'v>>) {
        std::mem::take(&mut *self.stacks.borrow_mut())
    }

    /// A finished run's stacks. Whatever a failed run left on them is dropped
    /// here; for each stack, the larger capacity of this and the one already
    /// kept is retained.
    #[inline]
    pub(crate) fn return_stacks(
        &self,
        mut frames: Vec<crate::eval::Frame<'v>>,
        mut elims: Vec<Elim<'v>>,
    ) {
        if !frames.is_empty() {
            frames.clear();
        }
        if !elims.is_empty() {
            elims.clear();
        }
        if frames.capacity() == 0 && elims.capacity() == 0 {
            return;
        }
        let mut kept = self.stacks.borrow_mut();
        if frames.capacity() > kept.0.capacity() {
            kept.0 = frames;
        }
        if elims.capacity() > kept.1.capacity() {
            kept.1 = elims;
        }
    }

    pub fn new() -> ValueArena<'v> {
        ValueArena {
            #[cfg(feature = "value-metrics")]
            metrics: None,
            #[cfg(feature = "value-metrics")]
            forced: (Cell::new(0), Cell::new(0)),
            fold_classes: RefCell::new(PtrMap::default()),
            probe_depth: Cell::new(0),
            scope_gen: Cell::new(0),
            scope_intern: RefCell::new(PtrMap::default()),
            scope_env_intern: RefCell::new(PtrMap::default()),
            closed_values: RefCell::new(PtrMap::default()),
            closed_any: Cell::new(false),
            bit_types: RefCell::new(PtrMap::default()),
            bit_tys: Region::new(),
            transducers: RefCell::new(PtrMap::default()),
            sealed_glues: RefCell::new(Vec::new()),
            sealed_any: Cell::new(false),
            w_ih: RefCell::new(PtrMap::default()),
            shared_apps: RefCell::new(ValueCache::new()),
            vars: RefCell::new(Vec::new()),
            subjects: RefCell::new(FewMap::default()),
            shared_syn: RefCell::new(SharedSynTable::new()),
            projections: [Cell::new(None), Cell::new(None)],
            stacks: RefCell::new((Vec::new(), Vec::new())),
            tally: Tally::default(),
            envs: Region::new(),
            vals: Region::new(),
            vtys: Region::new(),
            neutrals: Region::new(),
            elim_cells: Region::new(),
            elims: Region::new(),
            terms: Region::new(),
            types: Region::new(),
            sig_anns: Region::new(),
            pair_anns: Region::new(),
            sum_anns: Region::new(),
            pi_anns: Region::new(),
            elim_nats: Region::new(),
            elim_squashes: Region::new(),
            elim_cases: Region::new(),
            elim_ws: Region::new(),
            elim_wfs: Region::new(),
            elim_iwfs: Region::new(),
            elim_js: Region::new(),
            ty_vecs: Region::new(),
            bit_runs: Region::new(),
            sups: Region::new(),
            supfs: Region::new(),
            corecs: Region::new(),
        }
    }

    /// Make a region whose activity contributes to `metrics`.
    pub fn profiled(metrics: &'v ValueMetrics) -> ValueArena<'v> {
        #[cfg(feature = "value-metrics")]
        {
            ValueMetrics::bump(&metrics.inner.arenas);
            ValueArena {
                metrics: Some(metrics),
                #[cfg(feature = "value-metrics")]
                forced: (Cell::new(0), Cell::new(0)),
                fold_classes: RefCell::new(PtrMap::default()),
                probe_depth: Cell::new(0),
                scope_gen: Cell::new(0),
                scope_intern: RefCell::new(PtrMap::default()),
                scope_env_intern: RefCell::new(PtrMap::default()),
                closed_values: RefCell::new(PtrMap::default()),
                closed_any: Cell::new(false),
                bit_types: RefCell::new(PtrMap::default()),
                bit_tys: Region::new(),
                transducers: RefCell::new(PtrMap::default()),
                sealed_glues: RefCell::new(Vec::new()),
                sealed_any: Cell::new(false),
                w_ih: RefCell::new(PtrMap::default()),
                shared_apps: RefCell::new(ValueCache::new()),
                vars: RefCell::new(Vec::new()),
            subjects: RefCell::new(FewMap::default()),
            shared_syn: RefCell::new(SharedSynTable::new()),
            projections: [Cell::new(None), Cell::new(None)],
            stacks: RefCell::new((Vec::new(), Vec::new())),
            tally: Tally::default(),
            envs: Region::new(),
                vals: Region::new(),
                vtys: Region::new(),
                neutrals: Region::new(),
                elim_cells: Region::new(),
                elims: Region::new(),
                terms: Region::new(),
                types: Region::new(),
                sig_anns: Region::new(),
                pair_anns: Region::new(),
                sum_anns: Region::new(),
                pi_anns: Region::new(),
                elim_nats: Region::new(),
                elim_squashes: Region::new(),
                elim_cases: Region::new(),
                elim_ws: Region::new(),
                elim_wfs: Region::new(),
                elim_iwfs: Region::new(),
                elim_js: Region::new(),
                ty_vecs: Region::new(),
                bit_runs: Region::new(),
                sups: Region::new(),
                supfs: Region::new(),
                corecs: Region::new(),
            }
        }
        #[cfg(not(feature = "value-metrics"))]
        {
            let _ = metrics;
            Self::new()
        }
    }

    #[inline]
    pub fn tm(&'v self, value: TmClo<'v>) -> &'v TmClo<'v> {
        #[cfg(feature = "value-metrics")]
        if let Some(m) = self.metrics {
            ValueMetrics::bump(&m.inner.term_closures);
        }
        self.terms.alloc(&self.tally, value)
    }

    /// The neutral variable at concrete level `lvl`, as this arena's one
    /// closure of it: an identity environment's entry ([`Env::lookup`]) and
    /// the variable a binder is opened with are the same object, so two
    /// closures over the same variables are the same to every identity
    /// check, whoever built them.
    pub fn var(&'v self, level: LocalLevel) -> &'v TmClo<'v> {
        let lvl = level.0;
        let mut vars = self.vars.borrow_mut();
        if lvl as usize >= vars.len() {
            // Levels are Γ's length plus the binders a query is under. One
            // far past what has been asked for is not worth a table that
            // long, and is answered apart.
            if lvl as usize > vars.len() + VAR_TABLE_STEP {
                return self.tm(TmClo::val(self.val(Val::var(self, level))));
            }
            for l in vars.len() as u32..=lvl {
                vars.push(self.tm(TmClo::val(self.val(Val::var(self, LocalLevel(l))))));
            }
        }
        vars[lvl as usize]
    }

    /// Whether `c` is [`ValueArena::var`]'s closure for `lvl`.
    fn is_var(&self, c: &'v TmClo<'v>, lvl: u32) -> bool {
        self.vars.borrow().get(lvl as usize).is_some_and(|v| std::ptr::eq(*v, c))
    }

    /// The closure of `t` in the identity environment of a Γ of length
    /// `depth`: the term a description's selection is instantiated at
    /// (`Sel::Snd`, `Sel::App` of `typing/ity.rs`), unevaluated, and one
    /// closure per node for the query.
    ///
    /// A checked projection `fst@(p)` or `snd@(p)` is the pending
    /// elimination of `p`'s closure, which is what evaluating it does
    /// (`Eval::elim_of` pushes the same unannotated elimination). The
    /// selections of a projection spine are instantiated at
    /// `fst@(p)`, `fst@(snd@(p))`, `fst@(snd@(snd@(p)))`, … over shared
    /// nodes, so with one closure per node each is one elimination of a
    /// value the query already holds, where evaluating each term by itself
    /// walked its whole spine again: the type of a record's `k`-th field
    /// cost `k²` eliminations to describe, per query
    /// (`issues/projection-description-quadratic.md`).
    /// Allocate a 0-binder syntactic term closure (e.g. an application
    /// argument or constructor field): if `body` is a `Term::Var` already
    /// bound to a non-`Val` closure in `env`, reuse that closure directly
    /// instead of allocating an indirection wrapper; otherwise intern shared
    /// DAG subterms via [`Self::tm_syn`].
    #[inline]
    pub fn tm_arg(&'v self, scope_id: u64, env: Env<'v>, body: &Rc<Term>) -> &'v TmClo<'v> {
        if let Term::Var(x) = &**body
            && let Lookup::Bound(c) = env.lookup(self, x.0)
            && !c.is_val()
        {
            return c;
        }
        self.tm_syn(scope_id, env, body)
    }

    /// Allocate a syntactic term closure, interning compound `Rc`-shared DAG
    /// nodes (`Rc::strong_count(body) > 1`) per `(scope_id, env.ident(),
    /// Rc::as_ptr(body))` so shared subterms evaluate once and conversion's
    /// memo hits on reuse within the same `Γ` branch without aliasing across
    /// unrelated binder branches.
    #[inline]
    pub fn tm_syn(&'v self, scope_id: u64, env: Env<'v>, body: &Rc<Term>) -> &'v TmClo<'v> {
        if Rc::strong_count(body) > 1
            && !matches!(
                &**body,
                Term::Var(_)
                    | Term::Zero
                    | Term::NatLit(_)
                    | Term::Triv { .. }
                    | Term::TmNat
                    | Term::TmTy(_)
                    | Term::TmUnit { .. }
                    | Term::TmEmpty { .. }
                    | Term::TmSEmpty { .. }
            )
        {
            if let Ok(scope) = u32::try_from(scope_id) {
                let body_ptr = Rc::as_ptr(body) as usize;
                return self.shared_syn.borrow_mut().get_or_insert(
                    body_ptr,
                    env,
                    scope,
                    || self.tm(TmClo::syn(env, Rc::clone(body))),
                );
            }
        }
        self.tm(TmClo::syn(env, Rc::clone(body)))
    }

    pub(crate) fn subject(&'v self, t: &Rc<Term>, depth: u32) -> &'v TmClo<'v> {
        if let Term::Var(v) = &**t {
            if let Some(level) = v.to_level(depth) {
                return self.var(level);
            }
        }
        let key = |t: &Rc<Term>| (Rc::as_ptr(t) as usize, depth);
        if !matches!(&**t, Term::FstAt { .. } | Term::SndAt { .. }) {
            if let Some((_, c)) = self.subjects.borrow().get(&key(t)) {
                return *c;
            }
            let c = self.tm(TmClo::syn(Env::identity(depth), Rc::clone(t)));
            self.subjects.borrow_mut().insert(key(t), (Rc::clone(t), c));
            return c;
        }
        // Down the projections to a node the query has met, or to their
        // head; a loop, since a spine is as long as its author made it.
        // The projections passed are few, so they wait in an array and only
        // a long spine's in a vector.
        let mut near: [&Rc<Term>; NEAR] = [t; NEAR];
        let mut far: Vec<&Rc<Term>> = Vec::new();
        let mut passed = 0;
        let mut at = t;
        let mut clo = loop {
            if let Some((_, c)) = self.subjects.borrow().get(&key(at)) {
                break *c;
            }
            match &**at {
                Term::FstAt { pair } | Term::SndAt { pair } => {
                    match near.get_mut(passed) {
                        Some(slot) => *slot = at,
                        None => far.push(at),
                    }
                    passed += 1;
                    at = pair;
                }
                Term::Var(v) if v.0 < depth => {
                    break self.var(LocalLevel(depth - 1 - v.0));
                }
                _ => {
                    let c = self.tm(TmClo::syn(Env::identity(depth), Rc::clone(at)));
                    self.subjects.borrow_mut().insert(key(at), (Rc::clone(at), c));
                    break c;
                }
            }
        };
        while passed > 0 {
            passed -= 1;
            let node = if passed < NEAR { near[passed] } else { far[passed - NEAR] };
            let second = matches!(&**node, Term::SndAt { .. });
            let cell = &self.projections[second as usize];
            let elim = match cell.get() {
                Some(elim) => elim,
                None => {
                    let elim = self.elim_cell(match second {
                        true => Elim::Snd { ann: None },
                        false => Elim::Fst { ann: None },
                    });
                    cell.set(Some(elim));
                    elim
                }
            };
            clo = self.tm(TmClo::elim(clo, elim));
            self.subjects.borrow_mut().insert(key(node), (Rc::clone(node), clo));
        }
        clo
    }

    /// A value, born in this region.
    /// The bytes the arena's regions hold: what one query's values have
    /// taken so far, one read ([`Eval`](crate::eval::Eval) bounds it,
    /// [`crate::eval::ARENA_BYTES_LIMIT`]). The side tables are left out:
    /// they hold a word or two per value the regions hold.
    pub fn bytes(&self) -> usize {
        self.tally.0.get()
    }

    #[inline]
    pub fn val(&'v self, value: Val<'v>) -> &'v Val<'v> {
        self.vals.alloc(&self.tally, value)
    }

    /// A neutral's head, spine and glue, born in this region.
    #[inline]
    pub fn neutral(&'v self, value: VNeutral<'v>) -> &'v VNeutral<'v> {
        self.neutrals.alloc(&self.tally, value)
    }

    /// An elimination that is not a spine node — a frame's, a glued
    /// unfolding's, an induction hypothesis's — born in this region.
    #[inline]
    pub fn elim_cell(&'v self, value: Elim<'v>) -> &'v Elim<'v> {
        self.elim_cells.alloc(&self.tally, value)
    }

    /// A type value, born in this region.
    #[inline]
    pub fn vty(&'v self, value: VTy<'v>) -> &'v VTy<'v> {
        self.vtys.alloc(&self.tally, value)
    }

    /// A Σ annotation for an annotated projection elimination, born in this region.
    #[inline]
    pub fn sig_ann(&'v self, ann: SigAnn<'v>) -> &'v SigAnn<'v> {
        self.sig_anns.alloc(&self.tally, ann)
    }

    /// A lazy annotation for an annotated pair value, born in this region.
    #[inline]
    pub fn pair_ann(&'v self, ann: PairAnn<'v>) -> &'v PairAnn<'v> {
        self.pair_anns.alloc(&self.tally, ann)
    }

    /// A sum annotation for an annotated injection value, born in this region.
    #[inline]
    pub fn sum_ann(&'v self, ann: SumAnn<'v>) -> &'v SumAnn<'v> {
        self.sum_anns.alloc(&self.tally, ann)
    }

    /// A Π annotation for an annotated application elimination, born in this region.
    #[inline]
    pub fn pi_ann(&'v self, ann: PiAnn<'v>) -> &'v PiAnn<'v> {
        self.pi_anns.alloc(&self.tally, ann)
    }

    #[inline]
    pub fn elim_nat(&'v self, e: ElimNatElim<'v>) -> Elim<'v> {
        Elim::ElimNat(self.elim_nats.alloc(&self.tally, e))
    }

    #[inline]
    pub fn elim_squash(&'v self, e: ElimSquashElim<'v>) -> Elim<'v> {
        Elim::ElimSquash(self.elim_squashes.alloc(&self.tally, e))
    }

    #[inline]
    pub fn elim_case(&'v self, e: CaseElim<'v>) -> Elim<'v> {
        Elim::Case(self.elim_cases.alloc(&self.tally, e))
    }

    #[inline]
    pub fn elim_w(&'v self, e: ElimWElim<'v>) -> Elim<'v> {
        Elim::ElimW(self.elim_ws.alloc(&self.tally, e))
    }

    #[inline]
    pub fn elim_wf(&'v self, e: ElimWfElim<'v>) -> Elim<'v> {
        Elim::ElimWf(self.elim_wfs.alloc(&self.tally, e))
    }

    #[inline]
    pub fn elim_iwf(&'v self, e: ElimIWfElim<'v>) -> Elim<'v> {
        Elim::ElimIWf(self.elim_iwfs.alloc(&self.tally, e))
    }

    #[inline]
    pub fn elim_j(&'v self, e: JElim<'v>) -> Elim<'v> {
        Elim::J(self.elim_js.alloc(&self.tally, e))
    }

    #[inline]
    pub fn bit_run(&'v self, v: BitRunVal<'v>) -> Val<'v> {
        Val::BitRun(self.bit_runs.alloc(&self.tally, v))
    }

    #[inline]
    pub fn sup(&'v self, v: SupVal<'v>) -> Val<'v> {
        Val::Sup(self.sups.alloc(&self.tally, v))
    }

    #[inline]
    pub fn supf(&'v self, v: SupfVal<'v>) -> Val<'v> {
        Val::Supf(self.supfs.alloc(&self.tally, v))
    }

    #[inline]
    pub fn corec(&'v self, v: CorecVal<'v>) -> Val<'v> {
        Val::Corec(self.corecs.alloc(&self.tally, v))
    }

    #[inline]
    pub fn ty(&'v self, value: TyClo<'v>) -> &'v TyClo<'v> {
        #[cfg(feature = "value-metrics")]
        if let Some(m) = self.metrics {
            ValueMetrics::bump(&m.inner.type_closures);
        }
        self.types.alloc(&self.tally, value)
    }

    /// Build one of the uncommon synthesized type forms.
    pub fn ty_vec(
        &'v self,
        level: Level,
        elem: &'v TyClo<'v>,
        len: &'v TmClo<'v>,
    ) -> &'v TyClo<'v> {
        let data = self.ty_vecs.alloc(&self.tally, TyCloVec { level, elem, len });
        self.ty(TyClo::vec(data))
    }

    /// The `El` counterpart of [`ValueArena::ty_vec`].
    pub fn ty_el(&'v self, level: Level, tm: &'v TmClo<'v>) -> &'v TyClo<'v> {
        self.ty(TyClo::el(level, tm))
    }

    /// Extend a neutral elimination spine in constant time. Spine nodes live
    /// in the query region, so sharing a prefix needs neither a `Vec` copy nor
    /// reference-count bookkeeping.
    #[inline]
    pub fn elim(&'v self, prev: ElimSpine<'v>, elim: Elim<'v>) -> ElimSpine<'v> {
        ElimSpine(Some(self.elims.alloc(&self.tally, ElimNode { elim, prev: prev.0 })))
    }

    /// The probed class of `step`, if it has been probed (`fold_classes`).
    pub fn fold_class(&self, step: &'v TmClo<'v>) -> Option<Rc<algebra::FoldClass>> {
        self.fold_classes.borrow().get(&step.ident_under(2)).cloned()
    }

    pub fn cache_fold_class(&self, step: &'v TmClo<'v>, class: Rc<algebra::FoldClass>) {
        self.fold_classes.borrow_mut().insert(step.ident_under(2), class);
    }

    /// The depth of the probe running now; `0` outside every probe.
    pub(crate) fn probe_depth(&self) -> u32 {
        self.probe_depth.get()
    }

    pub(crate) fn set_probe_depth(&self, depth: u32) {
        self.probe_depth.set(depth);
    }

    #[inline]
    pub(crate) fn next_scope_id(&self) -> u64 {
        let next = self.scope_gen.get().wrapping_add(1);
        self.scope_gen.set(next);
        next
    }

    /// Structural id for the slice of `env` observable by a syntax node with
    /// `used = type_local_use(body)`. Two environments with the same id answer
    /// every `env.lookup(arena, i)` identically for `i < used.bound` (and agree
    /// on `env.len()` whenever `used.has_wk` or `used.bound > env.len()`), so
    /// re-opening the same type closure via `open_ty` / `extend_vars` produces
    /// the same scope key instead of minting a fresh scope per `EnvNode`.
    fn scope_env_id(&'v self, env: Env<'v>, used: crate::bounds::LocalUse) -> u64 {
        if used.bound == 0 && !used.has_wk {
            return 0;
        }
        let len = env.len();
        let k = if used.has_wk { len } else { used.bound.min(len) } as usize;
        // Tag bit 63 separates base tags from interned trie ids (1, 2, ...).
        let base_tag: u64 = if used.has_wk || used.bound > len {
            (1u64 << 63) | (len as u64 + 1)
        } else {
            1u64 << 63
        };
        if k == 0 {
            return base_tag;
        }
        let mut stack_buf = [0usize; 16];
        let mut heap_buf: Vec<usize> = Vec::new();
        let entries: &mut [usize] = if k <= stack_buf.len() {
            &mut stack_buf[..k]
        } else {
            heap_buf.resize(k, 0);
            &mut heap_buf[..k]
        };
        let mut cur = env.node;
        for (i, slot) in entries.iter_mut().enumerate() {
            let clo = match cur {
                Some(n) => {
                    cur = n.rest;
                    n.val
                }
                None => self.var(LocalLevel(len - 1 - i as u32)),
            };
            *slot = clo as *const TmClo<'v> as usize;
        }
        let mut map = self.scope_env_intern.borrow_mut();
        let mut id = base_tag;
        for &ptr in entries.iter().rev() {
            if let Some(&next) = map.get(&(id, ptr)) {
                id = next;
            } else {
                let next = (map.len() as u64) + 1;
                map.insert((id, ptr), next);
                id = next;
            }
        }
        id
    }

    /// Structural scope id for `Env::push_entry`: interns `(parent, vty, level)`
    /// so re-entering the same binder type under the same parent scope reuses
    /// the same scope id (and conversion verdicts), while distinct binder types
    /// receive distinct ids.
    #[inline]
    pub(crate) fn push_scope_id(&'v self, parent: u64, vty: &'v TyClo<'v>, level: Level) -> u64 {
        let key = (parent, vty.scope_key(self), level);
        let mut map = self.scope_intern.borrow_mut();
        if let Some(&id) = map.get(&key) {
            return id;
        }
        let id = self.next_scope_id();
        map.insert(key, id);
        id
    }

    /// The decided bit criterion for `elem`, if it has been decided; the
    /// inner `None` is a type that is *not* a bit type, which is worth
    /// remembering too.
    pub fn bit_type(&self, elem: &'v TyClo<'v>) -> Option<Option<&'v BitTy<'v>>> {
        self.bit_types.borrow().get(&(elem as *const TyClo<'v>)).copied()
    }

    pub fn cache_bit_type(&self, elem: &'v TyClo<'v>, ty: Option<&'v BitTy<'v>>) {
        self.bit_types.borrow_mut().insert(elem as *const TyClo<'v>, ty);
    }

    pub fn bit_ty(&'v self, ty: BitTy<'v>) -> &'v BitTy<'v> {
        self.bit_tys.alloc(&self.tally, ty)
    }

    pub fn transducer(
        &self,
        step: &'v TmClo<'v>,
        motive: &'v TyClo<'v>,
    ) -> Option<Option<Rc<Transducer>>> {
        self.transducers.borrow().get(&(step.ident_under(2), motive.ident_under(1))).cloned()
    }

    pub fn cache_transducer(
        &self,
        step: &'v TmClo<'v>,
        motive: &'v TyClo<'v>,
        class: Option<Rc<Transducer>>,
    ) {
        self.transducers.borrow_mut().insert((step.ident_under(2), motive.ident_under(1)), class);
    }

    /// `clo` glues the sealed proof at absolute Ψ index `at`.
    pub(crate) fn mark_sealed(&self, clo: &'v TmClo<'v>, at: usize) {
        self.sealed_glues.borrow_mut().push((clo as *const TmClo<'v>, at));
        self.sealed_any.set(true);
    }

    /// The sealed proof `clo` glues, if it glues one.
    pub(crate) fn sealed_glue(&self, clo: &'v TmClo<'v>) -> Option<usize> {
        if !self.sealed_any.get() {
            return None;
        }
        let key = clo as *const TmClo<'v>;
        self.sealed_glues.borrow().iter().find(|(c, _)| *c == key).map(|(_, at)| *at)
    }

    #[inline]
    pub fn memo_tm(&self, clo: &'v TmClo<'v>) -> Option<&'v Val<'v>> {
        let found = clo.memo.get();
        #[cfg(feature = "value-metrics")]
        if !clo.is_val() {
            if let Some(m) = self.metrics {
                ValueMetrics::bump(&m.inner.term_cache_lookups);
                if found.is_some() {
                    ValueMetrics::bump(&m.inner.term_cache_hits);
                }
            }
        }
        found
    }

    /// The value of a closure whose body reads nothing of its environment
    /// ([`TmClo::closed_ident`]), forced under any other closure over the
    /// same body: such a body denotes one value wherever it is read, so it
    /// is evaluated once per query. Without it, a constant written inside a
    /// definition — `Nat::pow(2, 32)` in `near_rel`, an opcode's
    /// `ofNat(0x89)` — is recomputed at every unfolding, the closure being
    /// allocated afresh over each call's arguments. A bare variable is never
    /// closed, and is skipped before the footprint is asked.
    #[inline]
    pub fn memo_closed(&self, clo: &'v TmClo<'v>) -> Option<&'v Val<'v>> {
        if !self.closed_any.get() {
            return None;
        }
        let key = Self::closed_key(clo)?;
        self.closed_values.borrow().get(&key).copied()
    }

    #[inline]
    pub fn cache_closed(&self, clo: &'v TmClo<'v>, value: &'v Val<'v>) {
        if clo.as_syn().is_none() {
            return;
        }
        if let Some(key) = Self::closed_key(clo) {
            self.closed_any.set(true);
            self.closed_values.borrow_mut().entry(key).or_insert(value);
        }
    }

    /// The former the annotation `ty` unfolded to in an environment like
    /// `env`, when `ty` reads none of its entries. A constructor written
    /// with its type (`pair@(T; a; b)`, `inl@(T; a)`) evaluates `T` to the
    /// Σ or sum it names, to build the value the annotated spelling builds;
    /// a declaration's `T` is a call of its type code, closed wherever the
    /// declaration has no parameters, and would be unfolded and decoded again
    /// at every constructor a computation builds. The same argument as
    /// [`ValueArena::memo_closed`]: a closed type denotes one former
    /// wherever it is read.
    fn closed_key(clo: &TmClo<'v>) -> Option<CloId> {
        let (_, body) = clo.as_syn()?;
        if !matches!(
            &**body,
            Term::Var(_)
                | Term::Zero
                | Term::NatLit(_)
                | Term::Triv { .. }
                | Term::TmNat
                | Term::TmTy(_)
                | Term::TmUnit { .. }
                | Term::TmEmpty { .. }
                | Term::TmSEmpty { .. }
                | Term::BoxTy(_)
                | Term::BoxTm(_)
        ) {
            clo.closed_ident(0)
        } else {
            None
        }
    }

    #[inline]
    pub(crate) fn memo_ty(&self, clo: &'v TyClo<'v>) -> Option<&'v VTy<'v>> {
        let found = clo.memo.get();
        #[cfg(feature = "value-metrics")]
        if !clo.is_val() {
            if let Some(m) = self.metrics {
                ValueMetrics::bump(&m.inner.type_cache_lookups);
                if found.is_some() {
                    ValueMetrics::bump(&m.inner.type_cache_hits);
                }
            }
        }
        found
    }

    /// Remember that `clo` forced to `value`, for the rest of the query.
    ///
    /// The memo keeps every entry: nothing is evicted while the arena lives.
    /// The value is held by the closure itself ([`Memo`]), which the arena
    /// already keeps until the query ends, together with its environment
    /// cells; one value per forced closure is a constant factor over that,
    /// the same order as the work the query did, which its fuel bounds. A bound
    /// below the query's live set, on the other hand, is not a constant
    /// factor of anything: whatever it evicts and the query reads again is
    /// forced again, and so are the evicted cells the re-force reads, back
    /// through the computation's history — a long evaluation by `refl` then
    /// spends its fuel re-forcing instead of growing linearly in its passes
    /// (issues/kernel-value-cache-evaluation-thrash.md).
    ///
    /// Policy changes the fuel a query spends, never its value: the memo is
    /// a function of the closure alone, and only successes are remembered.
    #[inline]
    pub(crate) fn cache_tm(&self, clo: &'v TmClo<'v>, value: &'v Val<'v>) {
        if !clo.is_val() {
            // The first value stands: a closure forces to one value, and
            // whoever read the first holds its address. (`recache_tm` is
            // the one exception, and what it puts is the same value.)
            if clo.memo.get().is_none() {
                clo.memo.set(Some(value));
                #[cfg(feature = "value-metrics")]
                if let Some(m) = self.metrics {
                    self.forced.0.set(self.forced.0.get() + 1);
                    ValueMetrics::bump(&m.inner.term_cache_inserts);
                    ValueMetrics::record_peak(&m.inner.term_cache_peak, self.forced.0.get());
                }
            }
        }
    }

    /// Replace what `clo` is remembered to evaluate to by `value`, which the
    /// caller knows to denote the same number in a more compact form
    /// (`Eval::forced_run`: a forced chain of successors as one run).
    /// The memo stays a function of the closure: only its representation of
    /// that value changes.
    #[inline]
    pub(crate) fn recache_tm(&self, clo: &'v TmClo<'v>, value: &'v Val<'v>) {
        if !clo.is_val() {
            clo.memo.set(Some(value));
        }
    }

    /// [`Self::cache_tm`] for types.
    #[inline]
    pub(crate) fn cache_ty(&self, clo: &'v TyClo<'v>, value: &'v VTy<'v>) {
        if !clo.is_val() {
            if clo.memo.get().is_none() {
                clo.memo.set(Some(value));
                #[cfg(feature = "value-metrics")]
                if let Some(m) = self.metrics {
                    self.forced.1.set(self.forced.1.get() + 1);
                    ValueMetrics::bump(&m.inner.type_cache_inserts);
                    ValueMetrics::record_peak(&m.inner.type_cache_peak, self.forced.1.get());
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Closures and lazy values
// ---------------------------------------------------------------------------

/// A term sub-structure of a value: an environment plus unevaluated syntax.
///
/// With `k > 0` pending binders it is a **closure** (applied by
/// [`crate::eval::Eval::apply`]); with none it is a **lazy value** (forced by
/// [`crate::eval::Eval::force`]). The two are the same object because the
/// binder count is determined by the position, exactly as in the syntax.
///
/// [`TmClo::Val`] is an already-computed value (a β payload, a δ payload) and
/// [`TmClo::Elim`] is a pending elimination — the shape the *glued* unfold of
/// a neutral takes as its spine grows (design §5).
///
/// **A thunk never memoizes a failure**: the memo is written only on `Ok`, so
/// a value graph forced under an insufficient budget and re-forced under a
/// larger one still succeeds (design §6). Successful results are born in the
/// query arena and remembered in the closure's own word ([`Memo`]), so a
/// forced graph is freed flat when the query ends, never by a recursive drop.
/// Compact 32-byte term closure (`memo` outside the inner enum so `TmCloInner`
/// exploits `Rc<Term>`'s NonNull niche, and `memo_tm` is a single branchless load).
pub struct TmClo<'v> {
    memo: Memo<&'v Val<'v>>,
    inner: TmCloInner<'v>,
}

enum TmCloInner<'v> {
    Syn { env: Env<'v>, body: Rc<Term> },
    /// `None` = pre-forced `Val` (the value lives in `TmClo::memo`);
    /// `Some((head, elim))` = pending elimination.
    Other(Option<(&'v TmClo<'v>, &'v Elim<'v>)>),
}

/// Borrowed view of a [`TmClo`] for pattern matching.
pub enum TmCloView<'a, 'v> {
    Syn { env: &'a Env<'v>, body: &'a Rc<Term> },
    Val(&'v Val<'v>),
    Elim { head: &'v TmClo<'v>, elim: &'v Elim<'v> },
}

/// What a closure forced to, once it has: the closure's own word, written
/// once ([`ValueArena::cache_tm`]) and read by [`ValueArena::memo_tm`].
///
/// A word in the closure rather than a table keyed by its address, which
/// would hash at every force and rehash as it grew
/// (`issues/value-domain-allocation-constant.md`): a value is found where
/// the closure is read.
pub type Memo<V> = Cell<Option<V>>;

impl<'v> TmClo<'v> {
    #[inline]
    pub fn syn(env: Env<'v>, body: Rc<Term>) -> TmClo<'v> {
        TmClo { memo: Cell::new(None), inner: TmCloInner::Syn { env, body } }
    }

    #[inline]
    pub fn val(v: &'v Val<'v>) -> TmClo<'v> {
        TmClo { memo: Cell::new(Some(v)), inner: TmCloInner::Other(None) }
    }

    #[inline]
    pub fn elim(head: &'v TmClo<'v>, elim: &'v Elim<'v>) -> TmClo<'v> {
        TmClo { memo: Cell::new(None), inner: TmCloInner::Other(Some((head, elim))) }
    }

    #[inline]
    pub fn is_val(&self) -> bool {
        matches!(self.inner, TmCloInner::Other(None))
    }

    #[inline(always)]
    pub(crate) fn matches_syn(&self, env: Env<'v>, body_ptr: usize) -> bool {
        matches!(
            &self.inner,
            TmCloInner::Syn { env: e, body }
                if Rc::as_ptr(body) as usize == body_ptr && Env::ptr_eq(e, &env)
        )
    }

    #[inline]
    pub fn as_val(&self) -> Option<&'v Val<'v>> {
        if self.is_val() { self.memo.get() } else { None }
    }

    #[inline]
    pub fn view(&self) -> TmCloView<'_, 'v> {
        match &self.inner {
            TmCloInner::Syn { env, body } => TmCloView::Syn { env, body },
            TmCloInner::Other(None) => TmCloView::Val(self.memo.get().expect("Val closure holds a value")),
            TmCloInner::Other(Some((head, elim))) => TmCloView::Elim { head: *head, elim: *elim },
        }
    }

    /// The environment and syntax, when this is a syntactic closure. Used
    /// where a *rule* needs the sub-structure's syntax rather than its value
    /// — the `El` decodes (which wrap the encoding's children in `El`) and
    /// the universe/global instantiations. Everything the evaluator builds
    /// from syntax is `Syn`; the fallback is a stuck value, never a panic.
    #[inline]
    pub fn as_syn(&self) -> Option<(&Env<'v>, &Rc<Term>)> {
        match &self.inner {
            TmCloInner::Syn { env, body } => Some((env, body)),
            _ => None,
        }
    }

    /// A hashable identity that survives re-evaluation: a syntactic closure
    /// is its body and its environment, both of which outlive the closure
    /// cell the evaluator allocates afresh at every `Term::ElimNat` it
    /// meets. Anything else is only itself.
    pub fn ident(&self) -> CloId {
        match &self.inner {
            TmCloInner::Syn { env, body } => {
                let (node, len, gshift) = env.ident();
                (Rc::as_ptr(body) as usize, node, len, gshift)
            }
            _ => (self as *const TmClo<'v> as usize, usize::MAX, u32::MAX, u32::MAX),
        }
    }

    /// [`TmClo::ident`] of a closure its user applies to `pending`
    /// arguments, as an eliminator applies its step: when the body reads no
    /// capture past those, the environment's entries are not part of the
    /// identity, and two closures over the same body differing only there
    /// are one ([`TmClo::closed_ident`]).
    pub fn ident_under(&self, pending: u32) -> CloId {
        self.closed_ident(pending).unwrap_or_else(|| self.ident())
    }

    /// The identity of a syntactic closure whose body reads no capture past
    /// its `pending` binders: the body and the global offset it is read at,
    /// whatever the entries. The length stays in it when the body holds a
    /// weakening `wk^k_g`, which counts the whole environment's length
    /// (`bounds.rs`; conversion's `env_identity` reads closures the same
    /// way). `None` for a body that reads a capture, and for anything
    /// that is not syntax.
    pub fn closed_ident(&self, pending: u32) -> Option<CloId> {
        let TmCloInner::Syn { env, body } = &self.inner else { return None };
        let used = crate::bounds::term_local_use(body);
        (used.bound <= pending).then(|| {
            let len = if used.has_wk { env.len() } else { 0 };
            (Rc::as_ptr(body) as usize, 0, len, env.gshift())
        })
    }
}

/// See [`TmClo::ident`].
pub type CloId = (usize, usize, u32, u32);

/// Arena-backed payload for a lazy [`TyClo`] `Vec` closure.
pub struct TyCloVec<'v> {
    pub level: Level,
    pub elem: &'v TyClo<'v>,
    pub len: &'v TmClo<'v>,
}

/// Compact 32-byte type closure (mirror of [`TmClo`]).
pub struct TyClo<'v> {
    memo: Memo<&'v VTy<'v>>,
    inner: TyCloInner<'v>,
}

enum TyCloInner<'v> {
    Syn { env: Env<'v>, body: Rc<Type> },
    Other(TyCloOther<'v>),
}

enum TyCloOther<'v> {
    Val,
    Vec(&'v TyCloVec<'v>),
    El { level: Level, tm: &'v TmClo<'v> },
}

/// Borrowed view of a [`TyClo`] for pattern matching.
pub enum TyCloView<'a, 'v> {
    Syn { env: &'a Env<'v>, body: &'a Rc<Type> },
    Val(&'v VTy<'v>),
    Vec { level: &'a Level, elem: &'v TyClo<'v>, len: &'v TmClo<'v> },
    El { level: &'a Level, tm: &'v TmClo<'v> },
}

impl<'v> TyClo<'v> {
    #[inline]
    pub fn new(env: Env<'v>, body: Rc<Type>) -> TyClo<'v> {
        TyClo { memo: Cell::new(None), inner: TyCloInner::Syn { env, body } }
    }

    #[inline]
    pub fn val(v: &'v VTy<'v>) -> TyClo<'v> {
        TyClo { memo: Cell::new(Some(v)), inner: TyCloInner::Other(TyCloOther::Val) }
    }

    #[inline]
    fn vec(data: &'v TyCloVec<'v>) -> TyClo<'v> {
        TyClo { memo: Cell::new(None), inner: TyCloInner::Other(TyCloOther::Vec(data)) }
    }

    #[inline]
    fn el(level: Level, tm: &'v TmClo<'v>) -> TyClo<'v> {
        TyClo { memo: Cell::new(None), inner: TyCloInner::Other(TyCloOther::El { level, tm }) }
    }

    #[inline]
    pub fn is_val(&self) -> bool {
        matches!(self.inner, TyCloInner::Other(TyCloOther::Val))
    }

    #[inline]
    pub fn view(&self) -> TyCloView<'_, 'v> {
        match &self.inner {
            TyCloInner::Syn { env, body } => TyCloView::Syn { env, body },
            TyCloInner::Other(TyCloOther::Val) => {
                TyCloView::Val(self.memo.get().expect("Val type closure holds a value"))
            }
            TyCloInner::Other(TyCloOther::Vec(v)) => {
                TyCloView::Vec { level: &v.level, elem: v.elem, len: v.len }
            }
            TyCloInner::Other(TyCloOther::El { level, tm }) => TyCloView::El { level, tm: *tm },
        }
    }

    /// See [`TmClo::ident`].
    pub fn ident(&self) -> CloId {
        match &self.inner {
            TyCloInner::Syn { env, body } => {
                let (node, len, gshift) = env.ident();
                (Rc::as_ptr(body) as usize, node, len, gshift)
            }
            _ => (self as *const TyClo<'v> as usize, usize::MAX, u32::MAX, u32::MAX),
        }
    }

    /// Structural key identifying this binder type closure for
    /// [`ValueArena::push_scope_id`]. Atomic closed types (`Nat`, `Unit`,
    /// `Empty`, `SEmpty`, `Ty`) and closed monomorphic `El(Global(Const(p)))`
    /// types canonicalize across representations; closed syntactic types ignore
    /// irrelevant local captures and `OWNER` tags (keying on `env.gshift()`).
    fn scope_key(&self, arena: &'v ValueArena<'v>) -> ScopeTyKey {
        match self.view() {
            TyCloView::Syn { env, body } => match &**body {
                Type::Nat => ScopeTyKey::Nat,
                Type::Unit { level } => ScopeTyKey::Unit(*level),
                Type::Empty { level } => ScopeTyKey::Empty(*level),
                Type::SEmpty { level } => ScopeTyKey::SEmpty(*level),
                Type::Ty(level) => ScopeTyKey::Ty(*level),
                Type::El { level, tm } => {
                    if let Term::GlobalTm { var, subst } = &**tm
                        && subst.terms.is_empty()
                        && matches!(subst.tail, crate::term::SubstTail::Empty)
                        && let GlobalRef::Const(p) = var.view()
                    {
                        return ScopeTyKey::ElConst(*level, p);
                    }
                    let used = crate::bounds::type_local_use(body);
                    let env_id = arena.scope_env_id(*env, used);
                    ScopeTyKey::Syn(Rc::as_ptr(body) as usize, env_id, env.gshift())
                }
                _ => {
                    let used = crate::bounds::type_local_use(body);
                    let env_id = arena.scope_env_id(*env, used);
                    ScopeTyKey::Syn(Rc::as_ptr(body) as usize, env_id, env.gshift())
                }
            },
            TyCloView::Val(v) => match v {
                VTy::Nat => ScopeTyKey::Nat,
                VTy::Unit { level } => ScopeTyKey::Unit(*level),
                VTy::Empty { level } => ScopeTyKey::Empty(*level),
                VTy::SEmpty { level } => ScopeTyKey::SEmpty(*level),
                VTy::Ty(level) => ScopeTyKey::Ty(*level),
                _ => ScopeTyKey::Val(v as *const VTy<'v> as usize),
            },
            TyCloView::El { level, tm } => {
                if let TmCloView::Syn { body, .. } = tm.view()
                    && let Term::GlobalTm { var, subst } = &**body
                    && subst.terms.is_empty()
                    && matches!(subst.tail, crate::term::SubstTail::Empty)
                    && let GlobalRef::Const(p) = var.view()
                {
                    return ScopeTyKey::ElConst(*level, p);
                }
                ScopeTyKey::El(*level, tm as *const TmClo<'v> as usize)
            }
            TyCloView::Vec { level, elem, len } => {
                ScopeTyKey::Vec(*level, elem as *const TyClo<'v> as usize, len as *const TmClo<'v> as usize)
            }
        }
    }

    /// See [`TmClo::ident_under`].
    pub fn ident_under(&self, pending: u32) -> CloId {
        if let TyCloInner::Syn { env, body } = &self.inner {
            let used = crate::bounds::type_local_use(body);
            if used.bound <= pending {
                let len = if used.has_wk { env.len() } else { 0 };
                return (Rc::as_ptr(body) as usize, 0, len, env.gshift());
            }
        }
        self.ident()
    }

    /// The environment and syntax, when this is a syntactic closure. See
    /// [`TmClo::as_syn`]: a rule that needs the sub-structure's *syntax*
    /// falls back to a stuck value rather than panicking.
    #[inline]
    pub fn as_syn(&self) -> Option<(&Env<'v>, &Rc<Type>)> {
        match &self.inner {
            TyCloInner::Syn { env, body } => Some((env, body)),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Neutrals
// ---------------------------------------------------------------------------

/// The tail of a local substitution inside a value: `·` or `wk_g`.
///
/// A weakening's `k` — δ̂, the *source* context's length — is deliberately
/// **dropped**. It is determined by the scope the value lives in, which is
/// common to the two sides of every comparison; and keeping it would make a
/// value disagree with its own reduct. The rewriter renormalizes it at
/// every `apply_local` (`wk^k_g ∘ δ = wk^δ̂_g`, `subst.rs`), which is a thing
/// an environment machine — having performed no substitution — has no
/// opportunity to do. (The syntax's own empty tail records nothing, for the
/// same reason: `term.rs`, `LocalSubst`.)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VTail {
    /// `·`.
    Empty,
    /// `wk^k_g`.
    Wk(GlobalVar),
}

/// A local substitution inside a value. The **terms are values** — evaluated
/// pointwise when the neutral is built — because a `δ` of unforced syntax is
/// the defect class reintroduced by the domain (design §3.4, the subtlest
/// correctness point in it).
///
/// Stored behind `Option<Box<...>>` so the overwhelming majority of global
/// references (empty tail, empty terms) occupy one null word (8 B) with zero
/// heap allocation, shrinking `Head` from 40 B -> 16 B and `VNeutral` from
/// 56 B -> 32 B.
#[derive(Clone)]
pub struct VSubst<'v>(Option<Box<VSubstData<'v>>>);

#[derive(Clone)]
struct VSubstData<'v> {
    tail: VTail,
    terms: Vec<&'v Val<'v>>,
}

impl<'v> VSubst<'v> {
    #[inline]
    pub fn empty() -> Self {
        Self(None)
    }

    #[inline]
    pub fn new(tail: VTail, terms: Vec<&'v Val<'v>>) -> Self {
        if tail == VTail::Empty && terms.is_empty() {
            Self(None)
        } else {
            Self(Some(Box::new(VSubstData { tail, terms })))
        }
    }

    #[inline]
    pub fn tail(&self) -> VTail {
        match &self.0 {
            None => VTail::Empty,
            Some(d) => d.tail,
        }
    }

    #[inline]
    pub fn terms(&self) -> &[&'v Val<'v>] {
        match &self.0 {
            None => &[],
            Some(d) => &d.terms,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
}

impl VTail {
    /// The tail of a syntactic substitution, read in a scope whose pending
    /// global offset is `gshift`. See [`VTail`] for why `len` is not carried;
    /// `wk_g`'s context variable is read off the syntax and takes the offset.
    pub fn of(tail: SubstTail, gshift: u32) -> VTail {
        match tail {
            SubstTail::Wk { ctx_var, .. } => VTail::Wk(ctx_var.shifted(gshift)),
            SubstTail::Empty => VTail::Empty,
        }
    }
}

/// The head of a neutral.
#[derive(Clone)]
pub enum Head<'v> {
    /// A concrete local, by de Bruijn **level** from the outer end of Γ.
    Var(LocalLevel),
    /// A local of the abstract prefix `g`, by **depth** from its inner end.
    BaseVar(u32),
    /// `u^δ` — a global term variable. Glued when it is a definition
    /// ([`VNeutral::unfold`]).
    Global { var: GlobalVar, subst: VSubst<'v> },
    /// `box (U^δ)` under a code recursor: canonical, but the recursor can
    /// never fire on it (ch. 06). Naming it a head is what keeps
    /// `reduce::is_neutral_term`'s special case from being re-derived.
    BoxedGlobalTy(Rc<Type>),
    /// `box (u^δ)` under a code recursor.
    BoxedGlobalTm(Rc<Term>),
    /// An eliminator applied to a value it cannot eliminate — reachable only
    /// on ill-typed input, where `reduce.rs` is likewise stuck without being
    /// neutral. Given a home here so that no input reaches a panic.
    Stuck(&'v Val<'v>),
}

impl Head<'_> {
    /// Whether this head makes the spine a genuine ch. 06 neutral (as
    /// opposed to an ill-typed stuck form).
    pub fn is_neutral(&self) -> bool {
        !matches!(self, Head::Stuck(_))
    }
}

/// A **glued** neutral: a head, a spine of eliminations applied
/// outermost-last, and — when the head is a defined global — the pending
/// δ-unfolding of the whole thing (design §5).
///
/// `unfold` is `Some` exactly when the head is a `Global` that `Defs` says is
/// defined; pushing an elimination onto a glued neutral extends the unfold by
/// the same elimination, so forcing it replays the spine. The δ-lazy
/// conversion order compares spines *without* forcing and only unfolds when
/// that fails.
pub struct VNeutral<'v> {
    pub head: Head<'v>,
    pub spine: ElimSpine<'v>,
    pub unfold: Option<&'v TmClo<'v>>,
}

/// Neutral **types**: ch. 06's `V := U^δ | El^l ν`.
pub enum VNeTy<'v> {
    /// `U^δ` — a global type variable. Never glued: type-level bindings have
    /// no bodies.
    Global { var: GlobalVar, subst: VSubst<'v> },
    /// `El^l ν` at an encoding that does not decode. Forced, so the payload
    /// is a weak head value: a neutral (the ch. 06 case) or — on ill-typed
    /// input — a stuck one.
    El { level: Level, tm: &'v Val<'v> },
}

// ---------------------------------------------------------------------------
// Type values
// ---------------------------------------------------------------------------

/// Weak head normal **types**. Every former keeps its levels as syntax
/// (§3.1: there is no level redex); a sub-structure under the former's own
/// local binder is a [`TyClo`]/[`TmClo`] with that binder pending.
pub enum VTy<'v> {
    Nat,
    Ty(Level),
    Unit { level: Level },
    Empty { level: Level },
    SEmpty { level: Level },
    Squash {
        level: Level,
        ty: &'v TyClo<'v>,
    },
    Pi {
        dom_level: Level,
        cod_level: Level,
        dom: &'v TyClo<'v>,
        cod: &'v TyClo<'v>,
    },
    Sigma {
        fst_level: Level,
        snd_level: Level,
        fst: &'v TyClo<'v>,
        snd: &'v TyClo<'v>,
    },
    W {
        shape_level: Level,
        pos_level: Level,
        shape: &'v TyClo<'v>,
        pos: &'v TyClo<'v>,
    },
    /// The arity is a `Nat` **term** under the shape binder, so it is a term
    /// closure, not a type one.
    Wf {
        level: Level,
        shape: &'v TyClo<'v>,
        arity: &'v TmClo<'v>,
    },
    /// The signature behind one pointer, as [`Type::IWf`]'s (see
    /// [`VIWfSig`]); the index has no pending binder.
    IWf { sig: Rc<VIWfSig<'v>>, index: &'v TmClo<'v> },
    /// The signature behind one pointer, as [`Type::M`]'s (see [`VMSig`]);
    /// the index has no pending binder.
    M { sig: Rc<VMSig<'v>>, index: &'v TmClo<'v> },
    /// Non-dependent: neither summand binds, so neither is a closure — both
    /// are lazy 0-binder sub-structures.
    Sum {
        lhs_level: Level,
        rhs_level: Level,
        lhs: &'v TyClo<'v>,
        rhs: &'v TyClo<'v>,
    },
    Id {
        level: Level,
        ty: &'v TyClo<'v>,
        lhs: &'v TmClo<'v>,
        rhs: &'v TmClo<'v>,
    },
    SEq {
        level: Level,
        ty: &'v TyClo<'v>,
        lhs: &'v TmClo<'v>,
        rhs: &'v TmClo<'v>,
    },
    /// **Only at a non-canonical length** — at `0`/`S k` the former steps, so
    /// the evaluator never builds this. `len` is therefore already forced.
    Vec {
        level: Level,
        elem: &'v TyClo<'v>,
        len: &'v Val<'v>,
    },
    /// See [`VTy::Vec`].
    Fin { len: &'v Val<'v> },
    /// See [`VTy::Vec`]; `fam` has one pending binder, `i : Fin len`.
    DVec {
        level: Level,
        len: &'v Val<'v>,
        fam: &'v TyClo<'v>,
    },
    /// Binds *universe* variables, not a local: entered by instantiating the
    /// body syntax and evaluating it in the **unchanged** environment
    /// (`inst_univ` renumbers the outer scope back down, so the captured
    /// environment is already in the post-instantiation scope).
    UPi {
        num_vars: u32,
        level: Level,
        body: &'v TyClo<'v>,
    },
    /// Binds a *global* (context) variable; see [`VTy::UPi`].
    CtxPi { level: Level, body: &'v TyClo<'v> },
    /// Binds a *global* (type) variable; `ctx` is the argument's local
    /// context Δ and stays syntax (design §3.4).
    TyPi {
        ctx: Box<LocalCtx>,
        arg_level: Level,
        body_level: Level,
        body: &'v TyClo<'v>,
    },
    CodeTy { ctx: Box<LocalCtx>, level: Level },
    /// `ty` is scoped in Δ — a *different* local scope — and therefore stays
    /// syntax.
    CodeTm {
        ctx: Box<LocalCtx>,
        ty: Rc<Type>,
        level: Level,
    },
    Neutral(VNeTy<'v>),
}

impl<'v> VTy<'v> {
    /// [`Val::ptr_eq`] for type values.
    pub fn ptr_eq(a: &VTy<'v>, b: &VTy<'v>) -> bool {
        std::ptr::eq(a, b)
    }
}

// ---------------------------------------------------------------------------
// Term values
// ---------------------------------------------------------------------------

/// The widest `Vec` prefix one [`Val::BitRun`] holds
/// (`docs/kernel/native-bitvector-values-design.md` §3.4, corrected by §11.1).
///
/// Not 128: a `u128` field raises `Val`'s alignment to 16 and grows *every*
/// value in the machine to widen one variant (§11.1). 64 covers the x86-64
/// library's operations; a wider word is a second `tail_len`-linked run, not
/// a wider field.
pub const BIT_RUN_WIDTH_CAP: u32 = 64;

/// An element type that satisfies the **bit criterion**
/// (`docs/kernel/native-bitvector-values-design.md` §3.1): its whnf is `Sum(L, R)`
/// with both halves *unit-like* — `Unit`, or a Σ-nest ending in `Unit`,
/// which is exactly what a `Tag_D`-prefixed nullary constructor lowers to
/// (`docs/inductives/inductive-tier0-lowering.md` §3) and is proof-irrelevant in
/// `conv.rs` by Unit and Σ η.
///
/// The two injections are built **once**, when the criterion is decided, and
/// a run unpacks to them verbatim. They are stored rather than rebuilt
/// (design §13) because reconstruction needs
/// the evaluator (to force the halves and build their canonical
/// inhabitants), and the consumers that unpack a run — `value/shift.rs`, the
/// conversion `TmView`, the `Fst`/`Snd` arms — have no evaluator in hand.
pub struct BitTy<'v> {
    /// The element type itself: the unpacked pair's `fst_ty`.
    pub elem: &'v TyClo<'v>,
    /// `inl` at `elem` over the left half's canonical inhabitant: bit `0`.
    pub zero: &'v TmClo<'v>,
    /// `inr` at `elem` over the right half's canonical inhabitant: bit `1`.
    pub one: &'v TmClo<'v>,
}

/// Weak head normal **terms**.
pub enum Val<'v> {
    // -- encodings of types (decoded by `El`) --
    TmNat,
    TmTy(Level),
    TmUnit { level: Level },
    TmEmpty { level: Level },
    TmSEmpty { level: Level },
    TmSquash {
        level: Level,
        ty: &'v TmClo<'v>,
    },
    TmPi {
        dom_level: Level,
        cod_level: Level,
        dom: &'v TmClo<'v>,
        cod: &'v TmClo<'v>,
    },
    TmSigma {
        fst_level: Level,
        snd_level: Level,
        fst: &'v TmClo<'v>,
        snd: &'v TmClo<'v>,
    },
    TmW {
        shape_level: Level,
        pos_level: Level,
        shape: &'v TmClo<'v>,
        pos: &'v TmClo<'v>,
    },
    TmWf {
        level: Level,
        shape: &'v TmClo<'v>,
        arity: &'v TmClo<'v>,
    },
    /// [`crate::term::Term::TmM`]'s value, behind one pointer as
    /// [`VMSig`] is, so the code does not widen every value.
    TmM(Rc<VTmM<'v>>),
    /// [`crate::term::Term::TmDVec`]'s value; `fam` has one pending binder
    /// (the position).
    TmDVec {
        level: Level,
        len: &'v TmClo<'v>,
        fam: &'v TmClo<'v>,
    },
    /// [`crate::term::Term::TmIWf`]'s value, behind one pointer as
    /// [`Val::TmM`]'s is.
    TmIWf(Rc<VTmIWf<'v>>),
    TmId {
        level: Level,
        ty: &'v TmClo<'v>,
        lhs: &'v TmClo<'v>,
        rhs: &'v TmClo<'v>,
    },
    TmSEq {
        level: Level,
        ty: &'v TmClo<'v>,
        lhs: &'v TmClo<'v>,
        rhs: &'v TmClo<'v>,
    },
    TmSum {
        lhs_level: Level,
        rhs_level: Level,
        lhs: &'v TmClo<'v>,
        rhs: &'v TmClo<'v>,
    },
    TmVec {
        level: Level,
        elem: &'v TmClo<'v>,
        len: &'v TmClo<'v>,
    },
    TmFin { len: &'v TmClo<'v> },

    // -- data --
    Zero,
    Succ(&'v TmClo<'v>),
    /// A saturated/shared program of `Succ` contexts over `tail`. It has the
    /// same one-step view as an ordinary `Succ`; the program is an evaluator
    /// representation and is not a new source constructor.
    NatRun {
        program: Rc<ContextProgram<()>>,
        tail: &'v TmClo<'v>,
    },
    /// A closed prefix of a `Vec` over a two-valued element type, held as a
    /// machine word (`docs/kernel/native-bitvector-values-design.md` §3.1). Its
    /// one-step view is the right-nested Σ-chain it stands for:
    /// [`Val::bit_run_unpack`] produces the `Pair` the `Vec` type rule
    /// itself builds, one bit at a time, so every consumer that matched on
    /// `Pair` sees what it saw before. Like [`Val::NatRun`] it is an
    /// evaluator representation and not a source constructor, and it names
    /// no library type — only the element type's own two injections, which
    /// [`BitTy`] holds.
    BitRun(&'v BitRunVal<'v>),
    /// A Nat fold whose successor algebra is a function that synchronously
    /// eliminates a second Nat. The exact algebraic witness is checked before
    /// constructing this value; application can therefore cancel matching
    /// constructor programs and resume the original fold at both residuals.
    NatSync {
        program: Rc<ContextProgram<()>>,
        tail: &'v TmClo<'v>,
        elim: &'v Elim<'v>,
    },
    /// A fold over a *width* whose step is a bit transducer
    /// (`eval/transduce.rs`), waiting for the arguments its class fires at.
    ///
    /// Every bitvector operation's motive is a Π, so the fold's own value is
    /// a function and no word can be produced until the vectors arrive.
    /// This is [`Val::NatSync`]'s shape for the other class: the run, its
    /// tail, the eliminator, and the applications collected so far. It is a
    /// function, so conversion compares it by η — which applies it, which is
    /// what makes it fire.
    BitFold(Box<BitFoldVal<'v>>),
    Refl {
        level: Level,
        ty: &'v TyClo<'v>,
        tm: &'v TmClo<'v>,
    },
    SRefl {
        level: Level,
        ty: &'v TyClo<'v>,
        tm: &'v TmClo<'v>,
    },
    Squash {
        level: Level,
        ty: &'v TyClo<'v>,
        tm: &'v TmClo<'v>,
    },
    Pair {
        /// Annotation on a pair value: `None` (`pair@(a; b)`), lazy checked
        /// type (`pair@(T; a; b)` — never unfolded during evaluation), explicit
        /// component form (`pair(S; T; a; b)`), or machine-synthesized.
        ann: Option<&'v PairAnn<'v>>,
        fst: &'v TmClo<'v>,
        snd: &'v TmClo<'v>,
    },
    Triv { level: Level },
    Inl {
        /// Annotation on a left injection; see [`Val::Pair`].
        ann: SumAnnRef<'v>,
        val: &'v TmClo<'v>,
    },
    Inr {
        /// Annotation on a right injection; see [`Val::Pair`].
        ann: SumAnnRef<'v>,
        val: &'v TmClo<'v>,
    },
    Sup(&'v SupVal<'v>),
    Supf(&'v SupfVal<'v>),
    /// The signature behind one pointer, as [`Term::Supi`]'s: nothing on a
    /// hot path reads it — β and comparison read the label and the children.
    Supi {
        sig: Rc<VIWfSig<'v>>,
        label: &'v TmClo<'v>,
        children: &'v TmClo<'v>,
    },
    /// A `corec`: canonical, observed only by [`Elim::Out`], whose β rebuilds
    /// syntax (`term::m_out_corec`) in the environment the coalgebra carries
    /// ([`VCorec`]). The index and the seed have no pending binder.
    Corec(&'v CorecVal<'v>),

    // -- functions --
    /// The induction hypothesis an `elim_Wf` β hands its step,
    /// `λ i. elim_Wf(e; nth(Wf; n[a/x]; cs; i))`, held as the eliminator and
    /// the children it was fired on instead of as that λ's syntax
    /// (`Eval::fire_elim_wf`). Building the syntax shifts the eliminator's
    /// whole motive and step under three binders, and the next β shifts that
    /// copy again, so every node of a structural recursion would pay for a fresh
    /// copy of the recursor and no memo keyed on syntax identity would ever
    /// hit twice. Applied to a canonical index over a canonical tuple it selects
    /// the child and fires `elim` on it directly, which is what the λ's body
    /// reduces to; applied to anything else it evaluates that body's child
    /// and eliminates it with the same `elim`, so the recursive call keeps
    /// the step's closure (`Eval::wf_ih_child`). A strategy change with no
    /// semantic content.
    WfIh {
        elim: &'v Elim<'v>,
        label: &'v TmClo<'v>,
        children: &'v TmClo<'v>,
    },
    /// The induction hypothesis an `elim_W` β hands its step,
    /// `λ y. elim_W(e; f y)`, held as the eliminator and the scrutinee's
    /// label and children instead of as that λ's syntax
    /// (`Eval::fire_elim_w`), for [`Val::WfIh`]'s reason: the syntax is the
    /// eliminator's whole motive and step shifted under three binders, and
    /// each level of a recursion fires on the previous level's copy, so
    /// every recursive call deeper than any before it would pay for a fresh
    /// copy of the recursor, most of a tactic request's cost
    /// (issues/tactic-strategy-step-cost.md). Applied, it fires `elim` on
    /// `f y` directly when `f` is a λ, which is what the λ's body reduces
    /// to; applied over any other `f`, and wherever it is inspected rather
    /// than applied, it is first built as the λ it stands for
    /// (`Eval::w_ih_lam`). A strategy change with no semantic content.
    WIh {
        elim: &'v Elim<'v>,
        label: &'v TmClo<'v>,
        children: &'v TmClo<'v>,
    },
    /// The induction hypothesis an `elim_IWf` β hands its step,
    /// `λ i. elim_IWf(e; c[a, i]; dnth(…; cs; i))`, held as the eliminator
    /// and the label and children it was fired on (`Eval::fire_elim_iwf`),
    /// for [`Val::WfIh`]'s reason. Here the copy also defeated conversion:
    /// a recursive call's step was a shifted copy of the step, under a
    /// longer environment, so comparing it with the same function's step
    /// reached from anywhere else normalized the whole step, case tree and
    /// annotations (issues/indexed-family-recursion-gate-cost.md). The
    /// recursive eliminator is `elim` with its index replaced by the child's,
    /// `c[a, i]`, so applied to a canonical index over a canonical tuple it
    /// selects the child and fires that re-indexed eliminator on it, sharing
    /// `elim`'s motive and step closures; applied to anything else, and
    /// wherever it is inspected rather than applied, it is first built as the
    /// λ it stands for (`Eval::iwf_ih_lam`). A strategy change with no
    /// semantic content.
    IWfIh {
        elim: &'v Elim<'v>,
        label: &'v TmClo<'v>,
        children: &'v TmClo<'v>,
    },
    Lam {
        dom_level: Level,
        cod_level: Level,
        dom: &'v TyClo<'v>,
        body: &'v TmClo<'v>,
    },
    /// Binds universe variables; see [`VTy::UPi`].
    ULam {
        num_vars: u32,
        level: Level,
        body: &'v TmClo<'v>,
    },
    CtxLam { level: Level, body: &'v TmClo<'v> },
    TyLam {
        ctx: Box<LocalCtx>,
        arg_level: Level,
        body_level: Level,
        body: &'v TmClo<'v>,
    },

    // -- code: inert atoms carrying syntax, with NO environment (§3.5) --
    BoxTy(Rc<Type>),
    BoxTm(Rc<Term>),

    Neutral(&'v VNeutral<'v>),
}

impl<'v> Val<'v> {
    /// Whether two values are one region object. Values are born in the
    /// query arena and never freed while it lives, so an address names one
    /// value for the whole query.
    pub fn ptr_eq(a: &Val<'v>, b: &Val<'v>) -> bool {
        std::ptr::eq(a, b)
    }
}

impl<'v> Val<'v> {
    /// The virtual predecessor of a compressed successor program.
    pub fn nat_run_pred(
        arena: &'v ValueArena<'v>,
        program: &Rc<ContextProgram<()>>,
        tail: &'v TmClo<'v>,
    ) -> &'v TmClo<'v> {
        let (_, rest) = ContextProgram::uncons(program);
        match rest {
            None => tail,
            Some(program) => arena.tm(TmClo::val(arena.val(Val::NatRun { program, tail }))),
        }
    }

    /// One step of a bitvector run (`docs/kernel/native-bitvector-values-design.md`
    /// §3.3): the `Pair` its first bit sits in.
    ///
    /// The bit is the element type's own injection at its canonical payload,
    /// and the Σ annotations are the ones [`crate::eval::Eval::vec_ty`]
    /// produces for a `Vec` at a successor length — `fst_level = snd_level =
    /// level`, `fst_ty = elem`, `snd_ty = Vec(elem; pred)`. The residual is a
    /// *freshly built* run, exactly as [`Val::nat_run_pred`] builds a fresh
    /// `NatRun` rather than reusing the value it came from; at width 1 it is
    /// the tail itself. Nothing here forces: the residual length is
    /// `Succ^{width-1}` over the stored tail length.
    pub fn bit_run_unpack(
        arena: &'v ValueArena<'v>,
        level: &Level,
        ty: &'v BitTy<'v>,
        width: u32,
        bits: u64,
        tail_len: &'v TmClo<'v>,
        tail: &'v TmClo<'v>,
    ) -> Val<'v> {
        debug_assert!(width >= 1 && width <= BIT_RUN_WIDTH_CAP);
        let head = if bits & 1 == 0 { ty.zero } else { ty.one };
        let (rest_len, rest) = match std::num::NonZeroU64::new(u64::from(width - 1)) {
            None => (tail_len, tail),
            Some(count) => (
                arena.tm(TmClo::val(arena.val(Val::NatRun {
                    program: ContextProgram::run((), count),
                    tail: tail_len,
                }))),
                arena.tm(TmClo::val(arena.val(arena.bit_run(BitRunVal {
                    level: level.clone(),
                    ty,
                    width: width - 1,
                    bits: bits >> 1,
                    tail_len,
                    tail,
                })))),
            ),
        };
        Val::Pair {
            ann: Some(arena.pair_ann(PairAnn::Synthesized(SigAnn {
                fst_level: level.clone(),
                snd_level: level.clone(),
                fst_ty: ty.elem,
                snd_ty: arena.ty_vec(level.clone(), ty.elem, rest_len),
            }))),
            fst: head,
            snd: rest,
        }
    }

    /// Push one more bit onto the head of a run — the merging step
    /// (design §3.2, route 1): a `Pair` whose `fst` is a bit value and whose
    /// `snd` already is a run is one bit wider, up to [`BIT_RUN_WIDTH_CAP`],
    /// above which the outer pair stays structural over a run tail.
    /// The tests' builder, checked against [`Val::bit_run_unpack`].
    #[cfg(test)]
    pub(crate) fn bit_run_cons(
        arena: &'v ValueArena<'v>,
        level: &Level,
        ty: &'v BitTy<'v>,
        bit: bool,
        width: u32,
        bits: u64,
        tail_len: &'v TmClo<'v>,
        tail: &'v TmClo<'v>,
    ) -> Option<Val<'v>> {
        if width >= BIT_RUN_WIDTH_CAP {
            return None;
        }
        Some(arena.bit_run(BitRunVal {
            level: level.clone(),
            ty,
            width: width + 1,
            bits: (bits << 1) | u64::from(bit),
            tail_len,
            tail,
        }))
    }

    /// The neutral variable at concrete level `lvl`.
    pub fn var(arena: &'v ValueArena<'v>, lvl: LocalLevel) -> Val<'v> {
        Val::Neutral(arena.neutral(VNeutral {
            head: Head::Var(lvl),
            spine: ElimSpine::empty(),
            unfold: None,
        }))
    }

    /// The neutral variable at abstract-prefix depth `depth`.
    pub fn base_var(arena: &'v ValueArena<'v>, depth: u32) -> Val<'v> {
        Val::Neutral(arena.neutral(VNeutral {
            head: Head::BaseVar(depth),
            spine: ElimSpine::empty(),
            unfold: None,
        }))
    }

    /// Whether this value is a ch. 06 neutral (as opposed to canonical or
    /// ill-typed-stuck).
    pub fn is_neutral(&self) -> bool {
        matches!(self, Val::Neutral(n) if n.head.is_neutral())
    }
}

// ---------------------------------------------------------------------------
// Eliminations
// ---------------------------------------------------------------------------

/// A persistent neutral-elimination spine, newest elimination first.
///
/// Extending a neutral and recovering its immediate head are both O(1); a
/// `Vec<Elim>` would clone the full spine for either, making nested
/// applications quadratic in the evaluator and conversion checker.
#[derive(Clone, Copy, Default)]
pub struct ElimSpine<'v>(Option<&'v ElimNode<'v>>);

struct ElimNode<'v> {
    elim: Elim<'v>,
    prev: Option<&'v ElimNode<'v>>,
}

impl<'v> ElimSpine<'v> {
    pub const fn empty() -> ElimSpine<'v> {
        ElimSpine(None)
    }

    pub fn is_empty(self) -> bool {
        self.0.is_none()
    }

    /// The outermost (last-pushed) elimination.
    pub fn last(self) -> Option<&'v Elim<'v>> {
        self.0.map(|node| &node.elim)
    }

    /// Remove the outermost elimination while sharing the whole prefix.
    pub fn pop(self) -> ElimSpine<'v> {
        ElimSpine(self.0.and_then(|node| node.prev))
    }

    pub fn split_last(self) -> Option<(&'v Elim<'v>, ElimSpine<'v>)> {
        self.0.map(|node| (&node.elim, ElimSpine(node.prev)))
    }

    /// Iterate outermost-to-innermost (newest-to-oldest).
    pub fn iter_rev(self) -> ElimSpineIter<'v> {
        ElimSpineIter(self.0)
    }
}

pub struct ElimSpineIter<'v>(Option<&'v ElimNode<'v>>);

impl<'v> Iterator for ElimSpineIter<'v> {
    type Item = &'v Elim<'v>;

    fn next(&mut self) -> Option<Self::Item> {
        let node = self.0?;
        self.0 = node.prev;
        Some(&node.elim)
    }
}

/// A Σ's annotation as a *value* carries: the two levels and the two
/// component closures, read off the `VTy::Sigma` the evaluator found.
///
/// It is one field rather than four so that "there is no annotation" is one
/// state and not a convention about which of four are `None`, and so that
/// `Option<SigAnn>` rides in the reference's niche and costs `Val` no
/// size.
/// Lazy annotation carried on [`Val::Pair`]. Checked introductions
/// (`pair@(T; a; b)`) store `T` unreduced as a [`TyClo`] rather than forcing
/// `El`/`Vec`/`Sigma` decoding during term evaluation
/// (`issues/kernel-word-op-interpretive-cost.md`).
/// Arena-backed payload for [`Val::BitRun`].
pub struct BitRunVal<'v> {
    pub level: Level,
    pub ty: &'v BitTy<'v>,
    pub width: u32,
    pub bits: u64,
    pub tail_len: &'v TmClo<'v>,
    pub tail: &'v TmClo<'v>,
}

/// Boxed payload for [`Val::BitFold`].
pub struct BitFoldVal<'v> {
    pub program: Rc<ContextProgram<()>>,
    pub tail: &'v TmClo<'v>,
    pub elim: &'v Elim<'v>,
    pub class: Rc<Transducer>,
    pub apps: Rc<Vec<&'v Elim<'v>>>,
}

/// Arena-backed payload for [`Val::Sup`].
pub struct SupVal<'v> {
    pub shape_level: Level,
    pub pos_level: Level,
    pub shape_ty: &'v TyClo<'v>,
    pub pos_ty: &'v TyClo<'v>,
    pub label: &'v TmClo<'v>,
    pub children: &'v TmClo<'v>,
}

/// Arena-backed payload for [`Val::Supf`].
pub struct SupfVal<'v> {
    pub level: Level,
    pub shape: &'v TyClo<'v>,
    pub arity: &'v TmClo<'v>,
    pub label: &'v TmClo<'v>,
    pub children: &'v TmClo<'v>,
}

/// Arena-backed payload for [`Val::Corec`].
pub struct CorecVal<'v> {
    pub sig: Rc<VMSig<'v>>,
    pub coalg: Rc<VCorec<'v>>,
    pub index: &'v TmClo<'v>,
    pub seed: &'v TmClo<'v>,
}

/// Lazy annotation carried on [`Val::Pair`]. Stored behind `Option<&'v PairAnn<'v>>`
/// so unannotated pairs (`pair@(a; b)`) pay zero extra allocation and `Val` stays 32 B.
#[derive(Clone)]
pub enum PairAnn<'v> {
    /// Explicit component spelling `pair(x:S.T; a; b)`.
    Components(SigAnn<'v>),
    /// Checked spelling `pair@(T; a; b)`: unreduced type closure.
    Checked(&'v TyClo<'v>),
    /// Synthesized by the machine (e.g. `BitRun::unfold`, `Nat` runs).
    Synthesized(SigAnn<'v>),
}

#[derive(Clone)]
pub struct SigAnn<'v> {
    pub fst_level: Level,
    pub snd_level: Level,
    pub fst_ty: &'v TyClo<'v>,
    pub snd_ty: &'v TyClo<'v>,
}

/// An `IWf` signature as a value carries it ([`VTy::IWf`], [`Val::Supi`],
/// [`Elim::ElimIWf`]): [`crate::term::IWfSig`]'s components as closures
/// sharing the environment of the one node they were built from. `arity` and `out` have
/// one pending binder (`x : S`), `child` two (`x : S, i : Fin n`), `idx` and
/// `shape` none. Behind one pointer in each variant, as the syntax's is:
/// inline, its two levels and five closures would grow every value, type
/// and elimination (`hot_value_handles_stay_four_words_or_smaller`).
#[derive(Clone)]
pub struct VIWfSig<'v> {
    pub level: Level,
    pub idx_level: Level,
    pub idx: &'v TyClo<'v>,
    pub shape: &'v TyClo<'v>,
    pub arity: &'v TmClo<'v>,
    pub out: &'v TmClo<'v>,
    pub child: &'v TmClo<'v>,
}

/// An `M` signature as a value carries it ([`VTy::M`], [`Val::Corec`],
/// [`Elim::Out`]): [`crate::term::MSig`]'s components as closures built in
/// one environment. `shape` has one pending binder (`i : I`), `pos` two
/// (`i, s`), `next` three (`i, s, p`), `idx` none. Behind one pointer, as
/// [`VIWfSig`] is.
#[derive(Clone)]
pub struct VMSig<'v> {
    pub level: Level,
    pub pos_level: Level,
    pub idx_level: Level,
    pub idx: &'v TyClo<'v>,
    pub shape: &'v TyClo<'v>,
    pub pos: &'v TyClo<'v>,
    pub next: &'v TmClo<'v>,
}

/// The `M` code as a value ([`Val::TmM`]): the pieces as closures in one
/// environment, `shape`/`pos`/`next` with one, two and three pending binders
/// as in [`VMSig`], `idx` and `index` with none.
pub struct VTmM<'v> {
    pub level: Level,
    pub pos_level: Level,
    pub idx_level: Level,
    pub idx: &'v TmClo<'v>,
    pub shape: &'v TmClo<'v>,
    pub pos: &'v TmClo<'v>,
    pub next: &'v TmClo<'v>,
    pub index: &'v TmClo<'v>,
}

/// The `IWf` code as a value ([`Val::TmIWf`]): the pieces as closures in
/// one environment, `arity`/`out` with one pending binder and `child` with
/// two, as in [`VIWfSig`]; `idx`, `shape` and `index` with none.
pub struct VTmIWf<'v> {
    pub level: Level,
    pub idx_level: Level,
    pub idx: &'v TmClo<'v>,
    pub shape: &'v TmClo<'v>,
    pub arity: &'v TmClo<'v>,
    pub out: &'v TmClo<'v>,
    pub child: &'v TmClo<'v>,
    pub index: &'v TmClo<'v>,
}

/// A `corec`'s coalgebra: the carrier (one pending binder, `i`), the step
/// (two, `i, x`), and the environment both were built in, which `out`'s β
/// extends by the index and the seed (`Eval::fire_out`).
#[derive(Clone)]
pub struct VCorec<'v> {
    pub carrier_level: Level,
    pub carrier: &'v TyClo<'v>,
    pub step: &'v TmClo<'v>,
    pub env: Env<'v>,
}

/// Lazy annotation carried on [`Val::Inl`]/[`Val::Inr`]; see [`PairAnn`].
#[derive(Clone, Copy)]
pub enum SumAnnRef<'v> {
    /// Unannotated `inl@(a)` / `inr@(b)`.
    None,
    /// Explicit component spelling `inl(L; R; a)` / `inr(L; R; b)`.
    Components(&'v SumAnn<'v>),
    /// Checked spelling `inl@(T; a)` / `inr@(T; b)`: unreduced type closure.
    Checked(&'v TyClo<'v>),
    /// Synthesized by the machine (e.g. bit injections in `eval/bits.rs`).
    Synthesized(&'v SumAnn<'v>),
}

#[derive(Clone)]
pub struct SumAnn<'v> {
    pub lhs_level: Level,
    pub rhs_level: Level,
    pub lhs: &'v TyClo<'v>,
    pub rhs: &'v TyClo<'v>,
}

/// A Π's annotation as an application elimination carries; see
/// [`SigAnn`]. `None` for a checked application `app@(f; a)`, which stores
/// none (`docs/elaborator/app-by-head-type-design.md` §5): nothing reads the closures
/// but the sites that copy an existing elimination, and conversion takes the
/// Π from the head it infers.
#[derive(Clone)]
pub struct PiAnn<'v> {
    pub dom_level: Level,
    pub cod_level: Level,
    pub dom: &'v TyClo<'v>,
    pub cod: &'v TyClo<'v>,
}

#[derive(Clone)]
pub struct ElimNatElim<'v> {
    pub level: Level,
    pub motive: &'v TyClo<'v>,
    pub base: &'v TmClo<'v>,
    pub step: &'v TmClo<'v>,
}

#[derive(Clone)]
pub struct ElimSquashElim<'v> {
    pub src_level: Level,
    pub dst_level: Level,
    pub src_ty: &'v TyClo<'v>,
    pub motive: &'v TyClo<'v>,
    pub case: &'v TmClo<'v>,
}

#[derive(Clone)]
pub struct CaseElim<'v> {
    pub lhs_level: Level,
    pub rhs_level: Level,
    pub motive_level: Level,
    pub lhs: &'v TyClo<'v>,
    pub rhs: &'v TyClo<'v>,
    pub motive: &'v TyClo<'v>,
    pub case_l: &'v TmClo<'v>,
    pub case_r: &'v TmClo<'v>,
}

#[derive(Clone)]
pub struct ElimWElim<'v> {
    pub shape_level: Level,
    pub pos_level: Level,
    pub motive_level: Level,
    pub shape: &'v TyClo<'v>,
    pub pos: &'v TyClo<'v>,
    pub motive: &'v TyClo<'v>,
    pub step: &'v TmClo<'v>,
    pub env: Env<'v>,
}

#[derive(Clone)]
pub struct ElimWfElim<'v> {
    pub level: Level,
    pub motive_level: Level,
    pub shape: &'v TyClo<'v>,
    pub arity: &'v TmClo<'v>,
    pub motive: &'v TyClo<'v>,
    pub step: &'v TmClo<'v>,
    pub env: Env<'v>,
}

#[derive(Clone)]
pub struct ElimIWfElim<'v> {
    pub sig: Rc<VIWfSig<'v>>,
    pub motive_level: Level,
    pub motive: &'v TyClo<'v>,
    pub step: &'v TmClo<'v>,
    pub index: &'v TmClo<'v>,
    pub env: Env<'v>,
}

#[derive(Clone)]
pub struct JElim<'v> {
    pub ty_level: Level,
    pub motive_level: Level,
    pub ty: &'v TyClo<'v>,
    pub lhs: &'v TmClo<'v>,
    pub motive: &'v TyClo<'v>,
    pub case: &'v TmClo<'v>,
    pub rhs: &'v TmClo<'v>,
}

#[derive(Clone)]
pub struct LetBoxTyElim<'v> {
    pub motive_level: Level,
    pub code_level: Level,
    pub ctx: LocalCtx,
    pub motive: &'v TyClo<'v>,
    pub body: &'v TmClo<'v>,
}

#[derive(Clone)]
pub struct LetBoxTmElim<'v> {
    pub motive_level: Level,
    pub code_level: Level,
    pub ctx: LocalCtx,
    pub ty: Rc<Type>,
    pub motive: &'v TyClo<'v>,
    pub body: &'v TmClo<'v>,
}

#[derive(Clone)]
pub struct ElimCodeTyElim<'v> {
    pub ty_motive_level: Level,
    pub tm_motive_level: Level,
    pub motives: Rc<Motives>,
    pub branches: Rc<Branches>,
    pub code_level: Level,
    pub ctx: LocalCtx,
    pub env: Env<'v>,
}

#[derive(Clone)]
pub struct ElimCodeTmElim<'v> {
    pub ty_motive_level: Level,
    pub tm_motive_level: Level,
    pub motives: Rc<Motives>,
    pub branches: Rc<Branches>,
    pub code_level: Level,
    pub ctx: LocalCtx,
    pub ty: Rc<Type>,
    pub env: Env<'v>,
}

/// One elimination of a neutral spine, with the eliminator's annotations
/// evaluated (or held as closures) exactly as the corresponding [`Term`]
/// carries them. Conversion compares them where required; for application it
/// instead uses the Pi inferred from the function spine, since well-typedness
/// already forces the stored annotations to agree.
///
/// The four forms whose β needs to rebuild *syntax* (`ElimW`, `ElimWf`, and
/// the two code recursors) carry the environment they were built in; the
/// others reach everything they need through their closures.
///
/// Kept at 24 bytes (so `ElimNode` is 32 B and `Eval`'s elimination stack
/// copies 24 B per frame instead of 72 B) by keeping large eliminators behind
/// arena pointers (`&'v ...`) or `Box` for meta-only forms.
#[derive(Clone)]
pub enum Elim<'v> {
    App {
        ann: Option<&'v PiAnn<'v>>,
        arg: &'v TmClo<'v>,
    },
    UApp { levels: Box<[Level]> },
    /// The argument is a local context, syntax by construction.
    CtxApp { ctx: LocalCtx },
    /// The argument is a type in the binding's Δ — a *different* local scope
    /// — so it stays syntax (design §3.4).
    TyApp { arg: Rc<Type> },
    /// `None` for a checked projection `fst@(p)`, which carries no
    /// annotation at all (design §2.1). The only reader is the neutral
    /// view's `levels`, which is `Option` because the syntax domain has
    /// nothing to put there either.
    Fst { ann: Option<&'v SigAnn<'v>> },
    Snd { ann: Option<&'v SigAnn<'v>> },
    ElimNat(&'v ElimNatElim<'v>),
    ElimEmpty {
        level: Level,
        scrut_level: Level,
        motive: &'v TyClo<'v>,
    },
    ElimSEmpty {
        level: Level,
        scrut_level: Level,
        motive: &'v TyClo<'v>,
    },
    ElimSquash(&'v ElimSquashElim<'v>),
    /// `unsquash_empty^l(·)` — no closure: the result type is `Empty^l`.
    UnsquashEmpty {
        level: Level,
    },
    Case(&'v CaseElim<'v>),
    ElimW(&'v ElimWElim<'v>),
    ElimWf(&'v ElimWfElim<'v>),
    /// The signature's closures as [`VTy::IWf`]'s; `motive` has two pending
    /// binders (`j, z`), `step` three. Its β rebuilds syntax
    /// (`term::iwf_ih`), so it carries its environment as `ElimWf` does.
    ElimIWf(&'v ElimIWfElim<'v>),
    /// `out` at index `index`: neutral on a neutral tree, β on a
    /// [`Val::Corec`].
    Out { sig: Rc<VMSig<'v>>, index: &'v TmClo<'v> },
    J(&'v JElim<'v>),
    LetBoxTy(Box<LetBoxTyElim<'v>>),
    LetBoxTm(Box<LetBoxTmElim<'v>>),
    ElimCodeTy(Box<ElimCodeTyElim<'v>>),
    /// `ty` is the recursor's type annotation, **already in WHNF** and
    /// scoped in Δ (ch. 06 fixes the type-then-term reduction order).
    ElimCodeTm(Box<ElimCodeTmElim<'v>>),
}

impl Elim<'_> {
    /// An application of any of the four kinds: the eliminations that extend
    /// a neutral's spine without ever being *stuck* on its head.
    pub fn is_application(&self) -> bool {
        matches!(self, Elim::App { .. } | Elim::UApp { .. } | Elim::CtxApp { .. } | Elim::TyApp { .. })
    }

    /// An elimination that unseals a sealed theorem it is stuck on
    /// (`issues/theorem-witness-unfolding.md`, option D): any that can
    /// compute with what a proof built. Applications only extend the spine;
    /// `elim_sEmpty` eliminates a strict proposition, whose proofs never
    /// compute (`reduce::step_scrut` makes the same choice).
    pub fn unseals(&self) -> bool {
        !self.is_application()
            && !matches!(
                self,
                Elim::ElimSEmpty { .. }
                    | Elim::LetBoxTy { .. }
                    | Elim::LetBoxTm { .. }
                    | Elim::ElimCodeTy { .. }
                    | Elim::ElimCodeTm { .. }
            )
    }

    /// A stable name for the elimination form — the head discriminant a
    /// shape comparison keys on.
    pub fn tag(&self) -> &'static str {
        match self {
            Elim::App { .. } => "app",
            Elim::UApp { .. } => "uapp",
            Elim::CtxApp { .. } => "ctxapp",
            Elim::TyApp { .. } => "tyapp",
            Elim::Fst { .. } => "fst",
            Elim::Snd { .. } => "snd",
            Elim::ElimNat { .. } => "elim_Nat",
            Elim::ElimEmpty { .. } => "elim_Empty",
            Elim::ElimSEmpty { .. } => "elim_sEmpty",
            Elim::ElimSquash { .. } => "elim_Squash",
            Elim::UnsquashEmpty { .. } => "unsquash_empty",
            Elim::Case { .. } => "case",
            Elim::ElimW { .. } => "elim_W",
            Elim::ElimWf { .. } => "elim_Wf",
            Elim::ElimIWf { .. } => "elim_IWf",
            Elim::Out { .. } => "out",
            Elim::J { .. } => "J",
            Elim::LetBoxTy { .. } => "letbox_Ty",
            Elim::LetBoxTm { .. } => "letbox_Tm",
            Elim::ElimCodeTy { .. } => "elim_CodeTy",
            Elim::ElimCodeTm { .. } => "elim_CodeTm",
        }
    }
}

// ---------------------------------------------------------------------------
// Budget-bounded Debug (CLAUDE.md: never derived, always `node()`-gated)
// ---------------------------------------------------------------------------

impl fmt::Debug for Env<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| write!(f, "ρ[{}]", self.len()))
    }
}

impl fmt::Debug for TmClo<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self.view() {
            TmCloView::Syn { env, body } => write!(f, "⟨{env:?}⊢{body:?}⟩"),
            TmCloView::Val(v) => write!(f, "{v:?}"),
            TmCloView::Elim { elim, .. } => write!(f, "⟨·{}⟩", elim.tag()),
        })
    }
}

impl fmt::Debug for TyClo<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self.view() {
            TyCloView::Syn { env, body } => write!(f, "⟨{env:?}⊢{body:?}⟩"),
            TyCloView::Val(v) => write!(f, "{v:?}"),
            TyCloView::Vec { elem, len, .. } => write!(f, "⟨Vec({elem:?}; {len:?})⟩"),
            TyCloView::El { level, tm } => write!(f, "⟨El[{level:?}]({tm:?})⟩"),
        })
    }
}

impl fmt::Debug for VSubst<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| {
            write!(f, "^{:?}[", self.tail())?;
            for (i, t) in self.terms().iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                write!(f, "{t:?}")?;
            }
            f.write_str("]")
        })
    }
}

impl fmt::Debug for Head<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self {
            Head::Var(l) => write!(f, "x@{}", l.0),
            Head::BaseVar(d) => write!(f, "g#{d}"),
            Head::Global { var, subst } => write!(f, "u{}{:?}", var, subst),
            Head::BoxedGlobalTy(t) => write!(f, "□{t:?}"),
            Head::BoxedGlobalTm(t) => write!(f, "□{t:?}"),
            Head::Stuck(v) => write!(f, "stuck({v:?})"),
        })
    }
}

impl fmt::Debug for VNeutral<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| {
            write!(f, "{:?}", self.head)?;
            let mut spine: Vec<_> = self.spine.iter_rev().collect();
            spine.reverse();
            for e in spine {
                write!(f, " ·{}", e.tag())?;
            }
            if self.unfold.is_some() {
                f.write_str(" ⟨δ⟩")?;
            }
            Ok(())
        })
    }
}

impl fmt::Debug for VNeTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self {
            VNeTy::Global { var, subst } => write!(f, "U{}{:?}", var, subst),
            VNeTy::El { level, tm } => write!(f, "El[{level:?}]({tm:?})"),
        })
    }
}

impl fmt::Debug for Elim<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self {
            Elim::App { arg, .. } => write!(f, "app({arg:?})"),
            Elim::UApp { levels } => write!(f, "$({} levels)", levels.len()),
            Elim::TyApp { arg } => write!(f, "@({arg:?})"),
            other => f.write_str(other.tag()),
        })
    }
}

impl fmt::Debug for VTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self {
            VTy::Nat => f.write_str("Nat"),
            VTy::Ty(l) => write!(f, "Ty {l:?}"),
            VTy::Unit { level } => write!(f, "Unit {level:?}"),
            VTy::Empty { level } => write!(f, "Empty {level:?}"),
            VTy::SEmpty { level } => write!(f, "sEmpty {level:?}"),
            VTy::Squash { ty, .. } => write!(f, "∥{ty:?}∥"),
            VTy::Pi { dom, cod, .. } => write!(f, "Π({dom:?}). {cod:?}"),
            VTy::Sigma { fst, snd, .. } => write!(f, "Σ({fst:?}). {snd:?}"),
            VTy::W { shape, pos, .. } => write!(f, "W({shape:?}). {pos:?}"),
            VTy::Wf { shape, arity, .. } => write!(f, "Wf({shape:?}). {arity:?}"),
            VTy::IWf { sig, index } => {
                let VIWfSig { idx, shape, arity, out, child, .. } = &**sig;
                write!(f, "IWf({idx:?}; {shape:?}. {arity:?}; {out:?}; {child:?})({index:?})")
            }
            VTy::M { sig, index } => {
                let VMSig { idx, shape, pos, next, .. } = &**sig;
                write!(f, "M({idx:?}; {shape:?}; {pos:?}; {next:?})({index:?})")
            }
            VTy::Sum { lhs, rhs, .. } => write!(f, "({lhs:?} + {rhs:?})"),
            VTy::Id { ty, lhs, rhs, .. } => write!(f, "Id({ty:?}; {lhs:?}; {rhs:?})"),
            VTy::SEq { ty, lhs, rhs, .. } => write!(f, "sEq({ty:?}; {lhs:?}; {rhs:?})"),
            VTy::Vec { elem, len, .. } => write!(f, "Vec({elem:?}; {len:?})"),
            VTy::Fin { len } => write!(f, "Fin({len:?})"),
            VTy::DVec { len, fam, .. } => write!(f, "DVec({len:?}; {fam:?})"),
            VTy::UPi { num_vars, body, .. } => write!(f, "ΠΠ[{num_vars}ℓ]. {body:?}"),
            VTy::CtxPi { body, .. } => write!(f, "(g:Ctx)⇒ {body:?}"),
            VTy::TyPi { body, .. } => write!(f, "(U:Typ)⇒ {body:?}"),
            VTy::CodeTy { level, .. } => write!(f, "□(⊢ Ty {level:?})"),
            VTy::CodeTm { ty, level, .. } => write!(f, "□(⊢ {ty:?} @ {level:?})"),
            VTy::Neutral(n) => write!(f, "{n:?}"),
        })
    }
}

impl fmt::Debug for Val<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        node(f, |f| match self {
            Val::TmNat => f.write_str("`Nat"),
            Val::TmTy(l) => write!(f, "`Ty {l:?}"),
            Val::TmUnit { .. } => f.write_str("`Unit"),
            Val::TmEmpty { .. } => f.write_str("`Empty"),
            Val::TmSEmpty { .. } => f.write_str("`sEmpty"),
            Val::TmSquash { ty, .. } => write!(f, "`Squash({ty:?})"),
            Val::TmPi { dom, cod, .. } => write!(f, "`Π({dom:?}). {cod:?}"),
            Val::TmSigma { fst, snd, .. } => write!(f, "`Σ({fst:?}). {snd:?}"),
            Val::TmW { shape, pos, .. } => write!(f, "`W({shape:?}). {pos:?}"),
            Val::TmWf { shape, arity, .. } => write!(f, "`Wf({shape:?}). {arity:?}"),
            Val::TmDVec { len, fam, .. } => write!(f, "`DVec({len:?}; {fam:?})"),
            Val::TmIWf(w) => {
                let VTmIWf { idx, shape, arity, out, child, index, .. } = &**w;
                write!(f, "`IWf({idx:?}; {shape:?}. {arity:?}; {out:?}; {child:?})({index:?})")
            }
            Val::TmM(m) => {
                let VTmM { idx, shape, pos, next, index, .. } = &**m;
                write!(f, "`M({idx:?}; {shape:?}; {pos:?}; {next:?})({index:?})")
            }
            Val::TmId { ty, lhs, rhs, .. } => write!(f, "`Id({ty:?}; {lhs:?}; {rhs:?})"),
            Val::TmSEq { ty, lhs, rhs, .. } => write!(f, "`sEq({ty:?}; {lhs:?}; {rhs:?})"),
            Val::TmSum { lhs, rhs, .. } => write!(f, "`({lhs:?} + {rhs:?})"),
            Val::TmVec { elem, len, .. } => write!(f, "`Vec({elem:?}; {len:?})"),
            Val::TmFin { len } => write!(f, "`Fin({len:?})"),
            Val::Zero => f.write_str("ze"),
            Val::Succ(t) => write!(f, "su {t:?}"),
            Val::NatRun { program, tail } => match &**program {
                ContextProgram::Run { count, .. } => write!(f, "su^{} {tail:?}", count),
                ContextProgram::Compose { .. } => write!(f, "su^<shared> {tail:?}"),
            },
            Val::BitRun(b) => {
                write!(f, "bits^{}[{:#x}] {:?}", b.width, b.bits, b.tail)
            }
            Val::NatSync { program, .. } => match &**program {
                ContextProgram::Run { count, .. } => write!(f, "sync^{}", count),
                ContextProgram::Compose { .. } => f.write_str("sync^<shared>"),
            },
            Val::BitFold(bf) => {
                write!(f, "bitfold[{}/{}]", bf.apps.len(), bf.class.modes.len())
            }
            Val::Refl { tm, .. } => write!(f, "refl({tm:?})"),
            Val::SRefl { tm, .. } => write!(f, "srefl({tm:?})"),
            Val::Squash { tm, .. } => write!(f, "squash({tm:?})"),
            Val::Pair { fst, snd, .. } => write!(f, "⟨{fst:?}, {snd:?}⟩"),
            Val::Triv { .. } => f.write_str("⟨⟩"),
            Val::Inl { val, .. } => write!(f, "inl({val:?})"),
            Val::Inr { val, .. } => write!(f, "inr({val:?})"),
            Val::Sup(s) => write!(f, "sup({:?}; {:?})", s.label, s.children),
            Val::Supf(s) => write!(f, "sup_f({:?}; {:?})", s.label, s.children),
            Val::Supi { label, children, .. } => write!(f, "sup_i({label:?}; {children:?})"),
            Val::Corec(c) => {
                write!(f, "corec({:?}; {:?}; {:?}; {:?})", c.coalg.carrier, c.coalg.step, c.index, c.seed)
            }
            Val::Lam { dom, body, .. } => write!(f, "λ({dom:?}). {body:?}"),
            Val::WfIh { children, .. } => write!(f, "ih_Wf({children:?})"),
            Val::WIh { children, .. } => write!(f, "ih_W({children:?})"),
            Val::IWfIh { children, .. } => write!(f, "ih_IWf({children:?})"),
            Val::ULam { num_vars, body, .. } => write!(f, "Λ[{num_vars}ℓ]. {body:?}"),
            Val::CtxLam { body, .. } => write!(f, "Λ(g). {body:?}"),
            Val::TyLam { body, .. } => write!(f, "Λ(U). {body:?}"),
            Val::BoxTy(t) => write!(f, "box {t:?}"),
            Val::BoxTm(t) => write!(f, "box {t:?}"),
            Val::Neutral(n) => write!(f, "{n:?}"),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Elim, ElimNode, ElimSpine, Env, EnvNode, Head, TmClo, TyClo, VNeTy, VNeutral, VSubst, VTy,
        Val, ValueArena, ValueMetrics,
    };
    use crate::rc::Rc;

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn hot_value_handles_stay_four_words_or_smaller() {
        assert_eq!(std::mem::size_of::<Env<'_>>(), 16);
        assert_eq!(std::mem::size_of::<EnvNode<'_>>(), 16);
        assert_eq!(std::mem::size_of::<VSubst<'_>>(), 8);
        assert_eq!(std::mem::size_of::<Head<'_>>(), 16);
        assert_eq!(std::mem::size_of::<VNeTy<'_>>(), 16);
        assert_eq!(std::mem::size_of::<VNeutral<'_>>(), 32);
        assert_eq!(std::mem::size_of::<TmClo<'_>>(), 32);
        assert_eq!(std::mem::size_of::<TyClo<'_>>(), 32);
        assert_eq!(std::mem::size_of::<Val<'_>>(), 32);
        assert_eq!(std::mem::size_of::<VTy<'_>>(), 32);
        assert_eq!(std::mem::size_of::<Elim<'_>>(), 24);
        assert_eq!(std::mem::size_of::<ElimNode<'_>>(), 32);
    }

    #[test]
    fn deep_arena_value_chain_drops_without_using_the_native_stack() {
        let arena = ValueArena::new();
        let mut clo = arena.tm(TmClo::val(arena.val(Val::Zero)));
        for _ in 0..100_000 {
            clo = arena.tm(TmClo::val(arena.val(Val::Succ(clo))));
        }
        assert!(arena.memo_tm(clo).is_some());
    }

    #[test]
    fn deep_elimination_spine_extends_and_unconses_without_copying() {
        let arena = ValueArena::new();
        let mut spine = ElimSpine::empty();
        for _ in 0..100_000 {
            spine = arena.elim(spine, Elim::UApp { levels: Box::new([]) });
        }
        assert_eq!(spine.iter_rev().count(), 100_000);
        for _ in 0..100_000 {
            assert!(matches!(spine.last(), Some(Elim::UApp { .. })));
            spine = spine.pop();
        }
        assert!(spine.is_empty());
    }

    #[test]
    fn environment_value_identity_ignores_nodes_but_not_captured_values() {
        let arena = ValueArena::new();
        let base = super::Env::empty();
        let shared = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let left = base.push(&arena, shared);
        let right = base.push(&arena, shared);
        assert!(!super::Env::ptr_eq(&left, &right));
        assert!(super::Env::values_ptr_eq(&left, &right));

        let separately_allocated = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let different = base.push(&arena, separately_allocated);
        assert!(!super::Env::values_ptr_eq(&left, &different));
    }

    #[test]
    fn environment_prefix_identity_ignores_unobserved_outer_values() {
        let arena = ValueArena::new();
        let base = super::Env::empty();
        let left_outer = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let right_outer = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let shared_inner = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let left = base.push(&arena, left_outer).push(&arena, shared_inner);
        let right = base.push(&arena, right_outer).push(&arena, shared_inner);

        assert!(!super::Env::values_ptr_eq(&left, &right));
        assert!(super::Env::values_ptr_eq_prefix(&left, &right, 0));
        assert!(super::Env::values_ptr_eq_prefix(&left, &right, 1));
        assert!(!super::Env::values_ptr_eq_prefix(&left, &right, 2));
    }

    #[test]
    fn environment_prefix_keeps_length_and_abstract_boundary_in_sync() {
        let arena = ValueArena::new();
        let base = super::Env::empty();
        let outer = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let inner = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let env = base.push(&arena, outer).push(&arena, inner);

        let prefix = env.prefix(1);
        assert_eq!(prefix.len(), 1);
        assert!(matches!(
            prefix.lookup(&arena, 0),
            super::Lookup::Bound(v) if std::ptr::eq(v, outer)
        ));
        assert!(matches!(prefix.lookup(&arena, 1), super::Lookup::Base(0)));
    }

    #[test]
    fn an_identity_environment_is_a_length_and_its_entries_are_the_arenas_variables() {
        let arena = ValueArena::new();
        let id = super::Env::identity(3);
        assert_eq!(id.len(), 3);
        assert_eq!(arena.envs.len(), 0, "an identity environment allocates no cell");
        // Entry `i` from the inside is the variable at level `len - 1 - i`,
        // and it is the arena's one closure of that variable.
        for i in 0..3u32 {
            let super::Lookup::Bound(c) = id.lookup(&arena, i) else { panic!("entry {i} is bound") };
            assert!(std::ptr::eq(c, arena.var(crate::term::LocalLevel(2 - i))));
            let super::TmCloView::Val(Val::Neutral(n)) = c.view() else { panic!("a variable is a neutral value") };
            assert!(matches!(n.head, super::Head::Var(l) if l == crate::term::LocalLevel(2 - i)) && n.spine.is_empty());
        }
        // Past the end is the abstract prefix, as for any environment.
        assert!(matches!(id.lookup(&arena, 3), super::Lookup::Base(0)));
        // Two of one length are one object, and a prefix of one is one.
        assert!(super::Env::ptr_eq(&id, &super::Env::identity(3)));
        assert!(!super::Env::ptr_eq(&id, &super::Env::identity(2)));
        assert!(super::Env::ptr_eq(&id.prefix(2), &super::Env::identity(2)));
        assert_eq!(id.held().0, 3);
    }

    #[test]
    fn pushing_its_own_next_variable_onto_an_identity_environment_is_the_next_one() {
        let arena = ValueArena::new();
        let id = super::Env::identity(2);
        let next = id.push(&arena, arena.var(crate::term::LocalLevel(2)));
        assert!(super::Env::ptr_eq(&next, &super::Env::identity(3)));
        assert_eq!(arena.envs.len(), 0);

        // Any other value is a cell over the identity prefix: another
        // variable, or the next variable under a cell.
        let other = id.push(&arena, arena.var(crate::term::LocalLevel(0)));
        assert!(!super::Env::ptr_eq(&other, &super::Env::identity(3)));
        assert_eq!(other.len(), 3);
        assert!(matches!(other.lookup(&arena, 0), super::Lookup::Bound(c) if std::ptr::eq(c, arena.var(crate::term::LocalLevel(0)))));
        assert!(matches!(other.lookup(&arena, 1), super::Lookup::Bound(c) if std::ptr::eq(c, arena.var(crate::term::LocalLevel(1)))));
        assert!(matches!(other.lookup(&arena, 2), super::Lookup::Bound(c) if std::ptr::eq(c, arena.var(crate::term::LocalLevel(0)))));
        let over = other.push(&arena, arena.var(crate::term::LocalLevel(3)));
        assert_eq!(over.held().1.len(), 2);
        assert_eq!(over.held().0, 2);
        // Cutting the cells off leaves the identity prefix, and cutting
        // into it leaves a shorter one.
        assert!(super::Env::ptr_eq(&over.prefix(2), &id));
        assert!(super::Env::ptr_eq(&over.prefix(1), &super::Env::identity(1)));
        // The global offset is the handle's, and survives the push.
        let at = id.with_gshift(4).push(&arena, arena.var(crate::term::LocalLevel(2)));
        assert_eq!((at.len(), at.gshift()), (3, 4));
        assert!(super::Env::ptr_eq(&at, &super::Env::identity(3).with_gshift(4)));
    }

    #[test]
    fn a_query_keeps_every_value_it_forced() {
        let metrics = ValueMetrics::default();
        let arena = ValueArena::profiled(&metrics);
        let env = super::Env::empty();
        // Past where a bounded cache would have evicted it, the first entry
        // is still there.
        let n = 64 * 1024 + 1;
        let mut closures = Vec::with_capacity(n);
        for _ in 0..n {
            let clo = arena.tm(TmClo::syn(env, Rc::new(crate::term::Term::Zero)));
            arena.cache_tm(clo, &arena.val(Val::Zero));
            closures.push(clo);
        }
        assert!(arena.memo_tm(closures[0]).is_some());
        assert!(arena.memo_tm(*closures.last().expect("one cached closure")).is_some());
        #[cfg(feature = "value-metrics")]
        {
            let stats = metrics.snapshot();
            assert_eq!(stats.arenas, 1);
            assert_eq!(stats.term_closures, n as u64);
            assert_eq!(stats.term_cache_inserts, n as u64);
            assert_eq!(stats.term_cache_peak, n as u64);
            assert_eq!(stats.term_cache_lookups, 2);
            assert_eq!(stats.term_cache_hits, 2);

            metrics.reset();
            assert_eq!(metrics.snapshot(), Default::default());
        }
    }

    #[test]
    fn structural_push_scope_id_shares_same_binder_type_and_separates_distinct_ones() {
        use crate::level::Level;
        use crate::term::Type;

        let arena = ValueArena::new();
        let z = Level::Zero;
        let one = Level::succ(z);
        let root = arena.next_scope_id();
        let other_root = arena.next_scope_id();

        let env0 = super::Env::identity(1);
        let env1 = super::Env::identity(2);

        // Atomic closed types canonicalize across Syn and Val under the same parent.
        let unit_syn = arena.ty(super::TyClo::new(env0, Rc::new(Type::Unit { level: z })));
        let unit_val = arena.ty(super::TyClo::val(arena.vty(super::VTy::Unit { level: z })));
        let nat_syn = arena.ty(super::TyClo::new(env0, Rc::new(Type::Nat)));
        let nat_val = arena.ty(super::TyClo::val(arena.vty(super::VTy::Nat)));
        let unit1_syn = arena.ty(super::TyClo::new(env0, Rc::new(Type::Unit { level: one })));

        let s_unit_syn = arena.push_scope_id(root, unit_syn, z);
        let s_unit_val = arena.push_scope_id(root, unit_val, z);
        assert_eq!(s_unit_syn, s_unit_val, "Unit Syn and Val share a scope id");

        let s_nat_syn = arena.push_scope_id(root, nat_syn, z);
        let s_nat_val = arena.push_scope_id(root, nat_val, z);
        assert_eq!(s_nat_syn, s_nat_val, "Nat Syn and Val share a scope id");

        // Distinct types, levels, or parents get distinct scope ids.
        assert_ne!(s_unit_syn, s_nat_syn);
        assert_ne!(s_unit_syn, arena.push_scope_id(root, unit1_syn, z));
        assert_ne!(s_unit_syn, arena.push_scope_id(root, unit_syn, one));
        assert_ne!(s_unit_syn, arena.push_scope_id(other_root, unit_syn, z));

        // Closed compound types ignore irrelevant local captures and OWNER tags;
        // open compound types separate distinct environments.
        let closed_pi = Rc::new(Type::Pi {
            dom_level: z,
            cod_level: z,
            dom: Rc::new(Type::Nat),
            cod: Rc::new(Type::Unit { level: z }),
        });
        let pi_a = arena.ty(super::TyClo::new(env0, Rc::clone(&closed_pi)));
        let pi_b = arena.ty(super::TyClo::new(env1, closed_pi));
        assert_eq!(arena.push_scope_id(root, pi_a, z), arena.push_scope_id(root, pi_b, z));

        let open_id = Rc::new(Type::Id {
            level: z,
            ty: Rc::new(Type::Nat),
            lhs: Rc::new(crate::term::Term::Var(crate::term::LocalVar(0))),
            rhs: Rc::new(crate::term::Term::Zero),
        });
        let id_a = arena.ty(super::TyClo::new(env0, Rc::clone(&open_id)));
        let id_b = arena.ty(super::TyClo::new(env0, Rc::clone(&open_id)));
        let id_other_env = arena.ty(super::TyClo::new(env1, open_id));
        assert_eq!(arena.push_scope_id(root, id_a, z), arena.push_scope_id(root, id_b, z));
        assert_ne!(arena.push_scope_id(root, id_a, z), arena.push_scope_id(root, id_other_env, z));

        // Monomorphic named types `El(Global(Const(p), []))` canonicalize across Rc allocations.
        let empty_subst = || crate::term::LocalSubst {
            tail: crate::term::SubstTail::Empty,
            terms: Vec::new(),
        };
        let el1 = arena.ty(super::TyClo::new(
            env0,
            Rc::new(Type::El {
                level: z,
                tm: Rc::new(crate::term::Term::GlobalTm {
                    var: crate::term::GlobalVar::constant(42),
                    subst: empty_subst(),
                }),
            }),
        ));
        let el2 = arena.ty(super::TyClo::new(
            env1,
            Rc::new(Type::El {
                level: z,
                tm: Rc::new(crate::term::Term::GlobalTm {
                    var: crate::term::GlobalVar::constant(42),
                    subst: empty_subst(),
                }),
            }),
        ));
        let el_other = arena.ty(super::TyClo::new(
            env0,
            Rc::new(Type::El {
                level: z,
                tm: Rc::new(crate::term::Term::GlobalTm {
                    var: crate::term::GlobalVar::constant(43),
                    subst: empty_subst(),
                }),
            }),
        ));
        assert_eq!(arena.push_scope_id(root, el1, z), arena.push_scope_id(root, el2, z));
        assert_ne!(arena.push_scope_id(root, el1, z), arena.push_scope_id(root, el_other, z));

        // Separately allocated `EnvNode` spines holding the same observable
        // `TmClo` entries (as `open_ty` / `extend_vars` produces on re-entry)
        // share one scope id, and an explicit push of `var(0)` matches
        // `Env::identity(1)`.
        let open_id2 = Rc::new(Type::Id {
            level: z,
            ty: Rc::new(Type::Nat),
            lhs: Rc::new(crate::term::Term::Var(crate::term::LocalVar(0))),
            rhs: Rc::new(crate::term::Term::Zero),
        });
        let v0 = arena.var(super::LocalLevel(0));
        let v1 = arena.var(super::LocalLevel(1));
        let ext_a = Env::empty().push(&arena, v1);
        let ext_b = Env::empty().push(&arena, v1);
        assert!(!Env::ptr_eq(&ext_a, &ext_b));
        let ext_id = Env::identity(1);
        let ext_diff = Env::empty().push(&arena, v0);
        // Unobserved older slot (index 1, while `open_id2` has `used.bound == 1`).
        let ext_unobs_a = Env::empty().push(&arena, v0).push(&arena, v1);
        let ext_unobs_b = Env::empty().push(&arena, v1).push(&arena, v1);
        let s_a = arena.push_scope_id(root, arena.ty(super::TyClo::new(ext_a, Rc::clone(&open_id2))), z);
        let s_b = arena.push_scope_id(root, arena.ty(super::TyClo::new(ext_b, Rc::clone(&open_id2))), z);
        let s_id = arena.push_scope_id(root, arena.ty(super::TyClo::new(ext_id, Rc::clone(&open_id2))), z);
        let s_diff = arena.push_scope_id(root, arena.ty(super::TyClo::new(ext_diff, Rc::clone(&open_id2))), z);
        let s_ua = arena.push_scope_id(root, arena.ty(super::TyClo::new(ext_unobs_a, Rc::clone(&open_id2))), z);
        let s_ub = arena.push_scope_id(root, arena.ty(super::TyClo::new(ext_unobs_b, open_id2)), z);
        assert_eq!(s_a, s_b);
        assert_eq!(s_id, s_diff);
        assert_eq!(s_a, s_ua);
        assert_eq!(s_ua, s_ub);
        assert_ne!(s_a, s_diff);
    }
}
