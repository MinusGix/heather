//! Algorithmic convertibility checking (docs/delam/06, §Convertibility
//! Checking): reduce both sides to WHNF with the untyped weak-head
//! reduction, then compare structurally, mutually across the nine
//! judgments of the chapter:
//!
//! | tex judgment                  | here            |
//! |-------------------------------|-----------------|
//! | `Γ ⊢ T ≈ T' : l`              | [`Conv::ty`]    |
//! | `Γ ⊢ W ≈ W' : l` (normal)     | [`Conv::ty_nf`] |
//! | `Γ ⊢ V ≈ V' : l` (neutral)    | [`Conv::ty_ne`] |
//! | `⊢ Γ ≈ Δ`                     | [`Conv::ctx`]   |
//! | `Γ ⊢ t ≈ t' : T @ l`          | [`Conv::tm`]    |
//! | `Γ ⊢ w ≈ w' : W @ l` (normal) | [`Conv::tm_nf`] |
//! | `Γ ⊢ ν ≈ ν' : T @ l` (neutral)| [`Conv::tm_ne`] |
//! | … with the type in WHNF       | [`Conv::tm_nee`]|
//! | `Γ ⊢ δ ≈ δ' : Δ`              | [`Conv::subst`] |
//!
//! Shape of the algorithm (on its well-typed inputs it **decides** ch. 06's
//! relation; the relation itself is transcribed rule for rule in `reduce.rs`,
//! per DESIGN.md):
//!
//! - **Neutral comparison is inference**: `tm_ne`/`ty_ne` return the type /
//!   universe level of the left input (left-biased — sound by ch. 08); the
//!   normal-form judgments are checking. Application and projection
//!   inference are **typed**: they compare the heads, read the Π / Σ the
//!   heads infer, and compare the argument at *its* domain — the stored
//!   `x:S.T` / Σ annotations are not related to each other, the mirror
//!   image of the ch. 06 note that ignores the *inferred* type instead
//!   (both are redundant on the well-typed inputs conversion presupposes;
//!   see the `App` arm of [`Conv::tm_ne`] for why the paper's choice was
//!   the expensive one). The judgment-level `l` inputs are threaded for rule
//!   fidelity but never branch the algorithm — every level the rules
//!   actually check is an *annotation*, compared via [`Level::equiv`].
//! - **η-directed** comparison at all four function types (`Π`, `ΠΠ`,
//!   `(g : Ctx) ⇒`, `(U : Typ) ⇒`): compare applications to a fresh
//!   variable in the suitably extended context.
//! - **Boxed types/terms compare syntactically** (`==`; α-equality is free
//!   under de Bruijn). Code is static data — β-convertible code is *not*
//!   convertible.
//! - Neutral recursors compare motives, all 65 branches (each at its
//!   instantiated motive type, the ch. 04 `G_A` telescopes), and indices —
//!   the ch. 06 `C_A` bundle ([`Conv::rec_ca`]).
//! - The layer index restricts *types*, not terms (ch. 06 intro): layer-m
//!   type formers mismatch outside layer m, but layer-m *term* forms are
//!   compared at any layer — their rules are stated at layer m, so those
//!   arms locally bump the layer to `m` (this is what lets conversion at
//!   layer p relate layer-m terms at MLTT types).
//! - **Fuel**: a single budget shared by all reduction steps and all
//!   comparison nodes, so the checker is total by construction even on
//!   ill-typed input; exhaustion is the distinguishable
//!   [`ConvError::OutOfFuel`]. On well-typed input conversion terminates
//!   (ch. 07/08), so exhaustion there means the budget was too small.
//!
//! Two apparent typos in the tex are deliberately not followed (both are
//! contradicted by the ch. 04 typing rules): the neutral `elim^Trm`
//! conclusion is at level `l₂` (the term-motive level), not `l₁`, and the
//! `t_app` branch type substitutes `u_s^id` (the argument) for the `Π`
//! codomain variable, not `u_t^id`.
//!
//! **What a weak head normal form *is* is abstract** ([`dom`]): the arms
//! reach their inputs through the [`dom::Dom`] accessor boundary. The public
//! entry points below instantiate it at [`dom::values::Values`], an
//! environment machine over the value domain of
//! `docs/kernel/nbe-conversion-design.md`; [`oracle`] instantiates the same arms at
//! [`dom::Syn`], the `reduce.rs` term rewriter, and exists only so the two
//! can be held against each other. Nothing above depends on the choice — the
//! rules, the fuel accounting, the left-biased inference and the layer
//! discipline are the same either way.
//!
//! The `tm_nf_*` / `tm_ne_*` / `ty_*` helpers named "[`Conv::tm_nf`] at
//! `X`" and the like are single arms moved out of line, so that only that
//! arm's locals stand under its recursion
//! (docs/kernel/native-depth-budget-design.md §8).

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::sync::{
    RwLock,
    atomic::{AtomicUsize, Ordering},
};
use crate::rc::Rc;

use crate::layer::Layer;
use crate::premises::{PremiseQueue, VerdictMemo};
use crate::level::Level;
use crate::rec::{self, gtm, gty, shift_univ_psi};
use crate::reduce::{Defs, GlobalCache, NATIVE_DEPTH_LIMIT};
use crate::term::{
    Branches, CtxEntries, CtxEntry, CtxShape, GlobalBinding, GlobalCtx, GlobalVar, LocalCtx, LocalVar,
    Motives, Term, Type,
};
use crate::typing::ity::ITy;
use crate::value::{self, shift::Outer, TyClo, ValueArena, VTy};
#[cfg(feature = "value-metrics")]
use crate::value::ValueMetrics;

mod dom;

use dom::{Dom, IWfSigC, Syn, TmView, TyView, Values};

/// Why a convertibility check did not succeed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConvError {
    /// The shared fuel budget ran out before the check finished. On
    /// well-typed input this means the budget was too small; on untyped
    /// input it may be divergence.
    OutOfFuel,
    /// No rule relates the two inputs: they are not convertible.
    NotConvertible,
}

type R<T = ()> = Result<T, ConvError>;

const NC: ConvError = ConvError::NotConvertible;

/// A completed comparison, or the residual Nat comparison after cancelling
/// an equal constructor prefix. Only the latter is a tail continuation: no
/// binder, context, or type changes, and no sibling comparison remains.
enum TmProgress<T> {
    Done,
    Nat(T, T),
}

/// How many single δ-steps [`Conv::meet_on_the_way`] looks ahead for a head
/// the other side was advanced past.
const MEET_STEPS: usize = 64;

/// How far down a pair's right-nested Σ [`Conv::eta_before_unfolding`]
/// looks for a component that projects the other side's spine.
const ETA_FIELD_DEPTH: usize = 4;

/// The fuel [`Conv::eta_before_unfolding`]'s attempt may spend, nested
/// attempts included. A wrapper's fields meet in under a thousand steps (the
/// word map's `insert_is` in the kernel gate, an attempt nested in one);
/// an attempt that would not meet is cut off here rather than charged its
/// whole failure, which inside a laid record's accessor checks
/// (`Sha256::close`, about a hundred attempts) added up past the
/// comparison's budget.
const ETA_FUEL: u64 = 4096;

/// The last few spines one side of a conversion was advanced past, each
/// at its head ([`Conv::tm_w`]): the other side, reducing, may arrive at one
/// of those heads, and meets the spine there. Each is tried once.
struct Passed<T> {
    spines: Vec<(GlobalVar, T)>,
}

impl<T> Default for Passed<T> {
    fn default() -> Self { Passed { spines: Vec::new() } }
}

impl<T: Clone> Passed<T> {
    const KEPT: usize = 8;

    fn push(&mut self, head: GlobalVar, spine: &T) {
        if self.spines.len() == Self::KEPT {
            self.spines.remove(0);
        }
        self.spines.push((head, spine.clone()));
    }

    fn is_empty(&self) -> bool { self.spines.is_empty() }

    fn take(&mut self, head: GlobalVar) -> Option<T> {
        let at = self.spines.iter().position(|(h, _)| *h == head)?;
        Some(self.spines.remove(at).1)
    }

}


/// A type as it is **spelled**: a type, or the decoding `El^l c` of a code.
/// [`Conv::lockstep`] reads both through [`Spelled::former`], so a type
/// written out and the code that decodes to it are one spelling to it.
#[derive(Clone, Copy)]
pub(crate) enum Spelled<'a> {
    Ty(&'a Rc<Type>),
    El(&'a Level, &'a Rc<Term>),
}

/// A node a [`ClosedPairs`] key names, owned so that the address stays its.
enum Kept {
    Ty(#[allow(dead_code)] Rc<Type>),
    Tm(#[allow(dead_code)] Rc<Term>),
}

/// Pairs of **closed** spellings found convertible, for one Ψ: kept in that
/// Ψ's [`GlobalCache`], so for one gate and every query of it.
///
/// A closed spelling reads no local variable, so under one Ψ (which fixes
/// the definitions, the global and the universe variables) it denotes one
/// type whatever Γ and whatever environment it is met in, and a verdict for
/// two of them is a fact about the two nodes. Only `convertible` is kept:
/// exhaustion is not a verdict, and a refusal is not worth a table. The key
/// ([`ClosedKey`]) is the two nodes' addresses with the level, the layer
/// and which judgment it was (two types, or two codes at a universe: `El`
/// is not injective, so the second implies the first and not the reverse).
/// Every keyed node is owned by its entry, so an address cannot come to
/// name another node, and one node is one syntax.
///
/// What it is for: an elaborated type is a dag, and a comparison of two
/// spellings of one large type meets the same pair of sub-dags from many
/// parents, in one query and again in the next (`issues/
/// conversion-closed-pair-memo.md`).
pub(crate) struct ClosedPairs {
    /// The interface boundary of the Ψ the table was made for. It is not
    /// part of a binding, so not of the identity a [`GlobalCache`] is held
    /// to ([`GlobalCtx::withheld`]), and a pair convertible by unfolding a
    /// definition is not one where that definition is withheld.
    withheld: Option<Rc<crate::term::Withheld>>,
    /// Whether any entry stored in this L1 table depended on an unsealed
    /// theorem proof (`crate::unseal`) or a withheld definition unfold
    /// (`crate::withheld`). Once set, later entries in the same gate may have
    /// leaned on an L1 hit and are kept in L1 only, never promoted to the
    /// cross-gate [`SharedClosedPairs`] table.
    has_recorded_side_effects: bool,
    pairs: crate::value::PtrMap<ClosedKey, (Kept, Kept)>,
}

/// What a [`ClosedPairs`] verdict is a verdict of: the two nodes
/// ([`Spelled::key`]), the judgment (two types, or two codes at a
/// universe), and its level and layer.
#[derive(PartialEq, Eq, Hash)]
struct ClosedKey {
    a: usize,
    b: usize,
    codes: bool,
    level: Level,
    layer: Layer,
}

impl ClosedKey {
    fn new<'v>(env: &Env<'v>, a: Spelled<'_>, b: Spelled<'_>, l: &Level, codes: bool) -> ClosedKey {
        ClosedKey { a: a.key(), b: b.key(), codes, level: l.clone(), layer: env.layer }
    }
}

/// Entries a [`ClosedPairs`] keeps. Past it nothing is added: a gate of
/// all-distinct pairs is bounded, nothing is evicted, and so a judgment
/// never costs more later in a gate than it did earlier.
const CLOSED_PAIRS_CAP: usize = 1 << 16;

/// Entries a cross-gate [`SharedClosedPairs`] keeps across a linear Ψ lineage.
const SHARED_CLOSED_PAIRS_CAP: usize = 1 << 16;

/// Maximum entries stored in a single 64-bit hash bucket of [`SharedClosedPairs`].
const SHARED_BUCKET_CAP: usize = 8;

/// Maximum syntax nodes visited when computing the structural hash for
/// [`SharedClosedPairs`]. Bounds hashing to O(1) even on deep or exponential DAGs.
const SHARED_HASH_BUDGET: u32 = 48;

/// The fuel a judgment has to have spent to be worth an entry: a pair of
/// leaves is judged again for less than the table charges to keep it.
const CLOSED_PAIR_WORTH: u64 = 8;

fn withheld_eq(a: &Option<Rc<crate::term::Withheld>>, b: &Option<Rc<crate::term::Withheld>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => Rc::ptr_eq(a, b) || a == b,
        _ => false,
    }
}

/// Does an entry learned under `entry` serve a query under `query`?
/// Withholding only removes δ-steps, so an entry proved under a restricted
/// boundary also holds under an unrestricted (`None`) world; an unrestricted
/// entry cannot serve a restricted world.
fn withheld_serves(
    entry: &Option<Rc<crate::term::Withheld>>,
    query: &Option<Rc<crate::term::Withheld>>,
) -> bool {
    match (entry, query) {
        (_, None) => true,
        (Some(a), Some(b)) => Rc::ptr_eq(a, b) || a == b,
        (None, Some(_)) => false,
    }
}

impl ClosedPairs {
    pub(crate) fn for_psi(psi: &GlobalCtx) -> ClosedPairs {
        ClosedPairs {
            withheld: psi.withheld.clone(),
            has_recorded_side_effects: false,
            pairs: HashMap::default(),
        }
    }

    /// Is `psi`'s interface boundary the one the table was made under?
    fn serves(&self, psi: &GlobalCtx) -> bool {
        withheld_eq(&self.withheld, &psi.withheld)
    }
}

/// Owned syntax kept by [`SharedClosedPairs`], retaining the `El` level for
/// exact structural comparison across gates.
enum SharedKept {
    Ty(Rc<Type>),
    El(Level, Rc<Term>),
}

impl SharedKept {
    fn from_spelled(s: Spelled<'_>) -> SharedKept {
        match s {
            Spelled::Ty(t) => SharedKept::Ty(Rc::clone(t)),
            Spelled::El(l, c) => SharedKept::El(*l, Rc::clone(c)),
        }
    }

    fn eq_spelled(&self, s: Spelled<'_>) -> bool {
        match (self, s) {
            (SharedKept::Ty(a), Spelled::Ty(b)) => Rc::ptr_eq(a, b) || a == b,
            (SharedKept::El(l1, a), Spelled::El(l2, b)) => l1 == l2 && (Rc::ptr_eq(a, b) || a == b),
            _ => false,
        }
    }
}

struct SharedClosedEntry {
    ha: u64,
    hb: u64,
    a: SharedKept,
    b: SharedKept,
    codes: bool,
    level: Level,
    layer: Layer,
    /// `psi.consts()` when this entry was proved. Any query in the same
    /// lineage with `psi.consts() >= judged_consts` has the exact same prefix
    /// `bindings[0..judged_consts]`.
    judged_consts: usize,
    withheld: Option<Rc<crate::term::Withheld>>,
}

impl SharedClosedEntry {
    fn matches(&self, a: Spelled<'_>, ha: u64, b: Spelled<'_>, hb: u64) -> bool {
        (self.ha == ha && self.hb == hb && self.a.eq_spelled(a) && self.b.eq_spelled(b))
            || (self.ha == hb && self.hb == ha && self.a.eq_spelled(b) && self.b.eq_spelled(a))
    }
}

struct SharedClosedInner {
    /// `consts` when this table was created. Every `GlobalCtx` sharing this
    /// table has identical `bindings[0..base_consts]`.
    base_consts: usize,
    /// Committed constants past `base_consts` along the single linear lineage
    /// that owns this table. Any `GlobalCtx::commit` at `at >= base_consts`
    /// either appends here or verifies equality with the binding already at
    /// `at - base_consts`; a divergent fork detaches to a fresh table.
    committed: Vec<GlobalBinding>,
    buckets: crate::value::PtrMap<u64, Vec<SharedClosedEntry>>,
    total: usize,
}

/// Cross-gate L2 table of **constant-only closed** spelling pairs found
/// convertible along one linear [`GlobalCtx`] commit lineage
/// (`issues/conversion-closed-pairs-across-gates.md`).
///
/// Entries are restricted to pairs that:
/// - are locally closed (`bound == 0 && !has_wk`),
/// - mention no global variables (`global_var_bound == 0`, only constants), and
/// - were proved without unsealing any sealed theorem or unfolding any
///   withheld definition (so reusing an entry never omits an observational
///   `crate::unseal` or `crate::withheld` note and never depends on
///   `GlobalCtx::sealed`).
///
/// Keyed by a bounded structural hash (`SHARED_HASH_BUDGET`) and verified by
/// authoritative `==`, so separately allocated equal `Rc` DAGs across gates
/// hit seamlessly. Hits are promoted into the per-gate L1 [`ClosedPairs`].
pub(crate) struct SharedClosedPairs {
    max_judged: AtomicUsize,
    len: AtomicUsize,
    inner: RwLock<SharedClosedInner>,
}

impl SharedClosedPairs {
    pub(crate) fn new(base_consts: usize) -> SharedClosedPairs {
        SharedClosedPairs {
            max_judged: AtomicUsize::new(0),
            len: AtomicUsize::new(0),
            inner: RwLock::new(SharedClosedInner {
                base_consts,
                committed: Vec::new(),
                buckets: HashMap::default(),
                total: 0,
            }),
        }
    }

    /// Record a commit of `binding` at position `at` (`== self.consts` before
    /// the commit). Returns `true` if `self` stays on this shared lineage (either
    /// extending it by one or matching an identical constant already committed
    /// at `at`, as happens when `lift_proved` commits lifted lemmas into a
    /// temporary `world` before committing the same bindings into `self.psi`).
    /// Returns `false` if another fork committed a different binding at `at`,
    /// telling the caller to detach to a fresh table.
    pub(crate) fn advance_lineage(&self, at: usize, binding: &GlobalBinding) -> bool {
        let mut inner = self.inner.write().unwrap_or_else(|e| e.into_inner());
        let Some(rel) = at.checked_sub(inner.base_consts) else {
            return false;
        };
        if rel == inner.committed.len() {
            inner.committed.push(binding.clone());
            true
        } else if rel < inner.committed.len() {
            &inner.committed[rel] == binding
        } else {
            false
        }
    }

    /// Whether any entry in this table was judged at a `consts` strictly past
    /// `at` (used by `GlobalCtx::seal_kept` for defensive detachment).
    pub(crate) fn has_entry_past(&self, at: usize) -> bool {
        self.max_judged.load(Ordering::Acquire) > at
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.len.load(Ordering::Acquire)
    }

    fn lookup(
        &self,
        psi: &GlobalCtx,
        layer: Layer,
        a: Spelled<'_>,
        b: Spelled<'_>,
        l: &Level,
        codes: bool,
    ) -> bool {
        if self.len.load(Ordering::Acquire) == 0 {
            return false;
        }
        if !a.const_only() || !b.const_only() {
            return false;
        }
        let (hash, ha, hb) = hash_closed_pair(a, b, l, codes, layer);
        let inner = self.inner.read().unwrap_or_else(|e| e.into_inner());
        let Some(bucket) = inner.buckets.get(&hash) else {
            return false;
        };
        let consts = psi.consts();
        bucket.iter().any(|e| {
            e.codes == codes
                && e.layer == layer
                && e.level == *l
                && e.judged_consts <= consts
                && withheld_serves(&e.withheld, &psi.withheld)
                && e.matches(a, ha, b, hb)
        })
    }

    fn insert(
        &self,
        psi: &GlobalCtx,
        layer: Layer,
        a: Spelled<'_>,
        b: Spelled<'_>,
        l: &Level,
        codes: bool,
    ) {
        if self.len.load(Ordering::Relaxed) >= SHARED_CLOSED_PAIRS_CAP {
            return;
        }
        let (hash, ha, hb) = hash_closed_pair(a, b, l, codes, layer);
        let consts = psi.consts();
        let mut inner = self.inner.write().unwrap_or_else(|e| e.into_inner());
        if inner.total >= SHARED_CLOSED_PAIRS_CAP {
            return;
        }
        let bucket = inner.buckets.entry(hash).or_default();
        for e in bucket.iter_mut() {
            if e.codes == codes && e.layer == layer && e.level == *l && e.matches(a, ha, b, hb) {
                if e.judged_consts <= consts && withheld_serves(&e.withheld, &psi.withheld) {
                    return;
                }
                if withheld_eq(&e.withheld, &psi.withheld) && e.judged_consts > consts {
                    e.judged_consts = consts;
                    return;
                }
            }
        }
        if bucket.len() >= SHARED_BUCKET_CAP {
            return;
        }
        bucket.push(SharedClosedEntry {
            ha,
            hb,
            a: SharedKept::from_spelled(a),
            b: SharedKept::from_spelled(b),
            codes,
            level: *l,
            layer,
            judged_consts: consts,
            withheld: psi.withheld.clone(),
        });
        inner.total += 1;
        self.len.store(inner.total, Ordering::Release);
        self.max_judged.fetch_max(consts, Ordering::Release);
    }
}

/// Unordered structural hash of a closed pair `(a, b)` with judgment metadata,
/// alongside the two individual side hashes `(ha, hb)`.
/// Guaranteed equal for any two `==` pairs (`a == a' && b == b'` or swapped).
fn hash_closed_pair(a: Spelled<'_>, b: Spelled<'_>, l: &Level, codes: bool, layer: Layer) -> (u64, u64, u64) {
    let ha = hash_spelled_bounded(a);
    let hb = hash_spelled_bounded(b);
    let mut h = crate::value::PtrHasher::default();
    h.write_u64(ha ^ hb);
    h.write_u64(ha.wrapping_add(hb));
    l.hash(&mut h);
    h.write_u8(u8::from(codes));
    h.write_u8(layer as u8);
    (h.finish(), ha, hb)
}

/// Split `budget` evenly between two children, rolling any unused budget from
/// the first child into the second so a deep left child cannot starve a
/// distinguishing right child.
#[inline]
fn hash_split2(
    h: &mut crate::value::PtrHasher,
    budget: &mut u32,
    f1: impl FnOnce(&mut crate::value::PtrHasher, &mut u32),
    f2: impl FnOnce(&mut crate::value::PtrHasher, &mut u32),
) {
    let b = *budget;
    if b == 0 {
        return;
    }
    let mut b1 = b.div_ceil(2);
    let reserve = b - b1;
    f1(h, &mut b1);
    let mut b2 = reserve + b1;
    f2(h, &mut b2);
    *budget = b2;
}

fn hash_spelled_bounded(s: Spelled<'_>) -> u64 {
    let mut h = crate::value::PtrHasher::default();
    let mut budget = SHARED_HASH_BUDGET;
    match s {
        Spelled::Ty(t) => {
            h.write_u8(0);
            hash_type_bounded(t, &mut h, &mut budget);
        }
        Spelled::El(l, c) => {
            h.write_u8(1);
            l.hash(&mut h);
            hash_term_bounded(c, &mut h, &mut budget);
        }
    }
    h.finish()
}

fn hash_subst_bounded(s: &crate::term::LocalSubst, h: &mut crate::value::PtrHasher, budget: &mut u32) {
    if *budget == 0 {
        return;
    }
    *budget -= 1;
    std::mem::discriminant(&s.tail).hash(h);
    if let crate::term::SubstTail::Wk { len, ctx_var } = s.tail {
        h.write_u32(len);
        h.write_u32(ctx_var.key());
    }
    h.write_usize(s.terms.len());
    for t in &s.terms {
        if *budget == 0 {
            break;
        }
        hash_term_bounded(t, h, budget);
    }
}

fn hash_ctx_bounded(c: &LocalCtx, h: &mut crate::value::PtrHasher, budget: &mut u32) {
    if *budget == 0 {
        return;
    }
    *budget -= 1;
    std::mem::discriminant(&c.base).hash(h);
    if let crate::term::CtxBase::Var(g) = c.base {
        h.write_u32(g.key());
    }
    h.write_usize(c.entries.len());
    for e in c.entries.iter() {
        if *budget == 0 {
            break;
        }
        e.level.hash(h);
        hash_type_bounded(&e.ty, h, budget);
    }
}

fn hash_type_bounded(t: &Type, h: &mut crate::value::PtrHasher, budget: &mut u32) {
    if *budget == 0 {
        return;
    }
    *budget -= 1;
    std::mem::discriminant(t).hash(h);
    match t {
        Type::Nat => {}
        Type::Ty(l) | Type::Unit { level: l } | Type::Empty { level: l } | Type::SEmpty { level: l } => {
            l.hash(h);
        }
        Type::El { level, tm } => {
            level.hash(h);
            hash_term_bounded(tm, h, budget);
        }
        Type::Squash { level, ty } => {
            level.hash(h);
            hash_type_bounded(ty, h, budget);
        }
        Type::Pi { dom_level, cod_level, dom, cod } => {
            dom_level.hash(h);
            cod_level.hash(h);
            hash_split2(h, budget, |h, b| hash_type_bounded(dom, h, b), |h, b| hash_type_bounded(cod, h, b));
        }
        Type::Sigma { fst_level, snd_level, fst, snd } => {
            fst_level.hash(h);
            snd_level.hash(h);
            hash_split2(h, budget, |h, b| hash_type_bounded(fst, h, b), |h, b| hash_type_bounded(snd, h, b));
        }
        Type::Sum { lhs_level, rhs_level, lhs, rhs } => {
            lhs_level.hash(h);
            rhs_level.hash(h);
            hash_split2(h, budget, |h, b| hash_type_bounded(lhs, h, b), |h, b| hash_type_bounded(rhs, h, b));
        }
        Type::W { shape_level, pos_level, shape, pos } => {
            shape_level.hash(h);
            pos_level.hash(h);
            hash_split2(h, budget, |h, b| hash_type_bounded(shape, h, b), |h, b| hash_type_bounded(pos, h, b));
        }
        Type::Id { level, ty, lhs, rhs } | Type::SEq { level, ty, lhs, rhs } => {
            level.hash(h);
            hash_split2(
                h,
                budget,
                |h, b| hash_type_bounded(ty, h, b),
                |h, b| hash_split2(h, b, |h, b1| hash_term_bounded(lhs, h, b1), |h, b2| hash_term_bounded(rhs, h, b2)),
            );
        }
        Type::Vec { level, elem, len } => {
            level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(len, h, b), |h, b| hash_type_bounded(elem, h, b));
        }
        Type::Fin { len } => {
            hash_term_bounded(len, h, budget);
        }
        Type::Wf { level, shape, arity } => {
            level.hash(h);
            hash_split2(h, budget, |h, b| hash_type_bounded(shape, h, b), |h, b| hash_term_bounded(arity, h, b));
        }
        Type::DVec { level, len, fam } => {
            level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(len, h, b), |h, b| hash_type_bounded(fam, h, b));
        }
        Type::IWf { sig, index } => {
            sig.level.hash(h);
            sig.idx_level.hash(h);
            hash_term_bounded(index, h, budget);
            hash_type_bounded(&sig.idx, h, budget);
            hash_type_bounded(&sig.shape, h, budget);
            hash_term_bounded(&sig.arity, h, budget);
            hash_term_bounded(&sig.out, h, budget);
            hash_term_bounded(&sig.child, h, budget);
        }
        Type::M { sig, index } => {
            sig.level.hash(h);
            sig.pos_level.hash(h);
            sig.idx_level.hash(h);
            hash_term_bounded(index, h, budget);
            hash_type_bounded(&sig.idx, h, budget);
            hash_type_bounded(&sig.shape, h, budget);
            hash_type_bounded(&sig.pos, h, budget);
            hash_term_bounded(&sig.next, h, budget);
        }
        Type::GlobalTy { var, subst } => {
            h.write_u32(var.key());
            hash_subst_bounded(subst, h, budget);
        }
        Type::UPi { num_vars, level, body } => {
            h.write_u32(*num_vars);
            level.hash(h);
            hash_type_bounded(body, h, budget);
        }
        Type::CtxPi { level, body } => {
            level.hash(h);
            hash_type_bounded(body, h, budget);
        }
        Type::TyPi { ctx, arg_level, body_level, body } => {
            arg_level.hash(h);
            body_level.hash(h);
            hash_ctx_bounded(ctx, h, budget);
            hash_type_bounded(body, h, budget);
        }
        Type::CodeTy { ctx, level } => {
            level.hash(h);
            hash_ctx_bounded(ctx, h, budget);
        }
        Type::CodeTm { ctx, ty, level } => {
            level.hash(h);
            hash_ctx_bounded(ctx, h, budget);
            hash_type_bounded(ty, h, budget);
        }
    }
}

fn hash_term_bounded(t: &Term, h: &mut crate::value::PtrHasher, budget: &mut u32) {
    if *budget == 0 {
        return;
    }
    *budget -= 1;
    std::mem::discriminant(t).hash(h);
    match t {
        Term::Var(v) => h.write_u32(v.0),
        Term::Zero | Term::TmNat => {}
        Term::NatLit(n) => n.hash(h),
        Term::Succ(inner) => hash_term_bounded(inner, h, budget),
        Term::GlobalTm { var, subst } => {
            h.write_u32(var.key());
            hash_subst_bounded(subst, h, budget);
        }
        Term::TmTy(l)
        | Term::TmUnit { level: l }
        | Term::TmEmpty { level: l }
        | Term::TmSEmpty { level: l }
        | Term::Triv { level: l } => l.hash(h),
        Term::TmSquash { level, ty } => {
            level.hash(h);
            hash_term_bounded(ty, h, budget);
        }
        Term::TmPi { dom_level, cod_level, dom, cod } => {
            dom_level.hash(h);
            cod_level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(dom, h, b), |h, b| hash_term_bounded(cod, h, b));
        }
        Term::TmSigma { fst_level, snd_level, fst, snd } => {
            fst_level.hash(h);
            snd_level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(fst, h, b), |h, b| hash_term_bounded(snd, h, b));
        }
        Term::TmSum { lhs_level, rhs_level, lhs, rhs } => {
            lhs_level.hash(h);
            rhs_level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(lhs, h, b), |h, b| hash_term_bounded(rhs, h, b));
        }
        Term::TmW { shape_level, pos_level, shape, pos } => {
            shape_level.hash(h);
            pos_level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(shape, h, b), |h, b| hash_term_bounded(pos, h, b));
        }
        Term::TmId { level, ty, lhs, rhs } | Term::TmSEq { level, ty, lhs, rhs } => {
            level.hash(h);
            hash_split2(
                h,
                budget,
                |h, b| hash_term_bounded(ty, h, b),
                |h, b| hash_split2(h, b, |h, b1| hash_term_bounded(lhs, h, b1), |h, b2| hash_term_bounded(rhs, h, b2)),
            );
        }
        Term::TmVec { level, elem, len } => {
            level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(len, h, b), |h, b| hash_term_bounded(elem, h, b));
        }
        Term::TmFin { len } => hash_term_bounded(len, h, budget),
        Term::TmWf { level, shape, arity } => {
            level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(shape, h, b), |h, b| hash_term_bounded(arity, h, b));
        }
        Term::TmDVec { level, len, fam } => {
            level.hash(h);
            hash_split2(h, budget, |h, b| hash_term_bounded(len, h, b), |h, b| hash_term_bounded(fam, h, b));
        }
        Term::TmIWf { level, idx_level, idx, shape, arity, out, child, index } => {
            level.hash(h);
            idx_level.hash(h);
            hash_term_bounded(index, h, budget);
            hash_term_bounded(idx, h, budget);
            hash_term_bounded(shape, h, budget);
            hash_term_bounded(arity, h, budget);
            hash_term_bounded(out, h, budget);
            hash_term_bounded(child, h, budget);
        }
        Term::TmM { level, pos_level, idx_level, idx, shape, pos, next, index } => {
            level.hash(h);
            pos_level.hash(h);
            idx_level.hash(h);
            hash_term_bounded(index, h, budget);
            hash_term_bounded(idx, h, budget);
            hash_term_bounded(shape, h, budget);
            hash_term_bounded(pos, h, budget);
            hash_term_bounded(next, h, budget);
        }
        Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => {
            hash_split2(h, budget, |h, b| hash_term_bounded(fun, h, b), |h, b| hash_term_bounded(arg, h, b));
        }
        Term::UApp { fun, levels } => {
            h.write_usize(levels.len());
            for l in levels {
                l.hash(h);
            }
            hash_term_bounded(fun, h, budget);
        }
        Term::Lam { dom_level, cod_level, dom, body } => {
            dom_level.hash(h);
            cod_level.hash(h);
            hash_split2(h, budget, |h, b| hash_type_bounded(dom, h, b), |h, b| hash_term_bounded(body, h, b));
        }
        Term::Pair { fst, snd, .. } | Term::PairAt { fst, snd, .. } => {
            hash_split2(h, budget, |h, b| hash_term_bounded(fst, h, b), |h, b| hash_term_bounded(snd, h, b));
        }
        Term::Fst { pair, .. }
        | Term::Snd { pair, .. }
        | Term::FstAt { pair }
        | Term::SndAt { pair } => hash_term_bounded(pair, h, budget),
        Term::Inl { val, .. }
        | Term::Inr { val, .. }
        | Term::InlAt { val, .. }
        | Term::InrAt { val, .. } => hash_term_bounded(val, h, budget),
        Term::VecLit { level, width, bits, elem, .. } => {
            level.hash(h);
            h.write_u32(*width);
            h.write_u64(*bits);
            hash_type_bounded(elem, h, budget);
        }
        Term::VecItems { level, items, from, elem } => {
            level.hash(h);
            let live = &items[*from as usize..];
            h.write_usize(live.len());
            hash_type_bounded(elem, h, budget);
            for item in live {
                if *budget == 0 {
                    break;
                }
                hash_term_bounded(item, h, budget);
            }
        }
        Term::Supf { level, label, children, .. } => {
            level.hash(h);
            hash_term_bounded(label, h, budget);
            hash_term_bounded(children, h, budget);
        }
        Term::Supi { label, children, .. } => {
            hash_term_bounded(label, h, budget);
            hash_term_bounded(children, h, budget);
        }
        Term::ElimNat { level, scrut, base, step, .. } => {
            level.hash(h);
            hash_term_bounded(scrut, h, budget);
            hash_term_bounded(base, h, budget);
            hash_term_bounded(step, h, budget);
        }
        Term::Case { scrut, case_l, case_r, .. } => {
            hash_term_bounded(scrut, h, budget);
            hash_term_bounded(case_l, h, budget);
            hash_term_bounded(case_r, h, budget);
        }
        Term::ElimWf { scrut, step, .. } | Term::ElimIWf { scrut, step, .. } => {
            hash_term_bounded(scrut, h, budget);
            hash_term_bounded(step, h, budget);
        }
        Term::Refl { level, ty, tm }
        | Term::SRefl { level, ty, tm }
        | Term::Squash { level, ty, tm } => {
            level.hash(h);
            hash_type_bounded(ty, h, budget);
            hash_term_bounded(tm, h, budget);
        }
        Term::J { proof, case, lhs, rhs, .. } => {
            hash_term_bounded(proof, h, budget);
            hash_term_bounded(case, h, budget);
            hash_term_bounded(lhs, h, budget);
            hash_term_bounded(rhs, h, budget);
        }
        Term::Out { index, scrut, .. } => {
            hash_term_bounded(index, h, budget);
            hash_term_bounded(scrut, h, budget);
        }
        Term::Corec { index, seed, .. } => {
            hash_term_bounded(index, h, budget);
            hash_term_bounded(seed, h, budget);
        }
        _ => {}
    }
}

/// Which binding former a [`Former::Binder`] is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Binder {
    Pi,
    Sigma,
    W,
}

/// The former a spelling shows **without reducing**, with its components
/// as spellings. Each is weak head normal as a type, and the `El` of the
/// code of each decodes in one step to the same former over the `El`s of
/// its components (`reduce.rs`, `step_type_frame`; `Eval::decode`), which
/// is what [`Former::of_code`] reads off.
pub(crate) enum Former<'a> {
    Nat,
    Univ(&'a Level),
    Unit(&'a Level),
    Empty(&'a Level),
    SEmpty(&'a Level),
    Squash(&'a Level, Spelled<'a>),
    /// The second component is under the first's binder.
    Binder(Binder, &'a Level, &'a Level, Spelled<'a>, Spelled<'a>),
    Sum(&'a Level, &'a Level, Spelled<'a>, Spelled<'a>),
    /// `Id` or, with `strict`, `sEq`: the type and the two endpoints.
    Eq { strict: bool, level: &'a Level, ty: Spelled<'a>, lhs: &'a Rc<Term>, rhs: &'a Rc<Term> },
}

impl<'a> Spelled<'a> {
    /// A type's spelling: an `El` is read as the code under it.
    pub(crate) fn of(t: &'a Rc<Type>) -> Spelled<'a> {
        match &**t {
            Type::El { level, tm } => Spelled::El(level, tm),
            _ => Spelled::Ty(t),
        }
    }

    pub(crate) fn former(self) -> Option<Former<'a>> {
        match self {
            Spelled::Ty(t) => Former::of_type(t),
            Spelled::El(_, c) => Former::of_code(c),
        }
    }

    /// The same syntax: one node, or equal ones.
    fn same(self, other: Spelled<'a>) -> bool {
        match (self, other) {
            (Spelled::Ty(a), Spelled::Ty(b)) => Rc::ptr_eq(a, b) || a == b,
            (Spelled::El(l1, a), Spelled::El(l2, b)) => l1 == l2 && (Rc::ptr_eq(a, b) || a == b),
            _ => false,
        }
    }

    fn to_type(self) -> Rc<Type> {
        match self {
            Spelled::Ty(t) => Rc::clone(t),
            Spelled::El(level, tm) => Rc::new(Type::El { level: level.clone(), tm: Rc::clone(tm) }),
        }
    }

    /// Does the spelling read no local variable, and no weakening of Γ's
    /// base? Then it means one thing under every Γ of its Ψ. A decoded
    /// code's `El` node is allocated afresh at every decode
    /// (`Eval::decode`), so the footprint is asked of the code under it,
    /// whose node has the answer.
    pub(crate) fn closed(self) -> bool {
        let u = match self {
            Spelled::Ty(t) => crate::bounds::type_local_use(t),
            Spelled::El(_, c) => crate::bounds::term_local_use(c),
        };
        u.bound == 0 && !u.has_wk
    }

    /// Does the spelling mention no global variable (only constants of Σ)?
    /// Together with [`Spelled::closed`], this means the spelling denotes the
    /// same type in every extension of Σ along the same commit lineage.
    fn const_only(self) -> bool {
        match self {
            Spelled::Ty(t) => crate::bounds::global_bound_type(t) == 0,
            Spelled::El(_, c) => crate::bounds::global_bound_term(c) == 0,
        }
    }

    /// The node the spelling is: the type's, or the code's under the `El`
    /// (never the `El`'s own, which is not kept).
    fn key(self) -> usize {
        match self {
            Spelled::Ty(t) => Rc::as_ptr(t) as usize,
            Spelled::El(_, c) => Rc::as_ptr(c) as usize | 1,
        }
    }

    fn kept(self) -> Kept {
        match self {
            Spelled::Ty(t) => Kept::Ty(Rc::clone(t)),
            Spelled::El(_, c) => Kept::Tm(Rc::clone(c)),
        }
    }
}

impl<'a> Former<'a> {
    pub(crate) fn of_type(t: &'a Type) -> Option<Former<'a>> {
        Some(match t {
            Type::Nat => Former::Nat,
            Type::Ty(l) => Former::Univ(l),
            Type::Unit { level } => Former::Unit(level),
            Type::Empty { level } => Former::Empty(level),
            Type::SEmpty { level } => Former::SEmpty(level),
            Type::Squash { level, ty } => Former::Squash(level, Spelled::of(ty)),
            Type::Pi { dom_level, cod_level, dom, cod } => {
                Former::Binder(Binder::Pi, dom_level, cod_level, Spelled::of(dom), Spelled::of(cod))
            }
            Type::Sigma { fst_level, snd_level, fst, snd } => {
                Former::Binder(Binder::Sigma, fst_level, snd_level, Spelled::of(fst), Spelled::of(snd))
            }
            Type::W { shape_level, pos_level, shape, pos } => {
                Former::Binder(Binder::W, shape_level, pos_level, Spelled::of(shape), Spelled::of(pos))
            }
            Type::Sum { lhs_level, rhs_level, lhs, rhs } => {
                Former::Sum(lhs_level, rhs_level, Spelled::of(lhs), Spelled::of(rhs))
            }
            Type::Id { level, ty, lhs, rhs } => {
                Former::Eq { strict: false, level, ty: Spelled::of(ty), lhs, rhs }
            }
            Type::SEq { level, ty, lhs, rhs } => {
                Former::Eq { strict: true, level, ty: Spelled::of(ty), lhs, rhs }
            }
            Type::El { tm, .. } => return Former::of_code(tm),
            _ => return None,
        })
    }

    /// The former `El c` decodes to, when `c` is the code of one of these.
    pub(crate) fn of_code(c: &'a Term) -> Option<Former<'a>> {
        Some(match c {
            Term::TmNat => Former::Nat,
            Term::TmTy(l) => Former::Univ(l),
            Term::TmUnit { level } => Former::Unit(level),
            Term::TmEmpty { level } => Former::Empty(level),
            Term::TmSEmpty { level } => Former::SEmpty(level),
            Term::TmSquash { level, ty } => Former::Squash(level, Spelled::El(level, ty)),
            Term::TmPi { dom_level, cod_level, dom, cod } => Former::Binder(
                Binder::Pi,
                dom_level,
                cod_level,
                Spelled::El(dom_level, dom),
                Spelled::El(cod_level, cod),
            ),
            Term::TmSigma { fst_level, snd_level, fst, snd } => Former::Binder(
                Binder::Sigma,
                fst_level,
                snd_level,
                Spelled::El(fst_level, fst),
                Spelled::El(snd_level, snd),
            ),
            Term::TmW { shape_level, pos_level, shape, pos } => Former::Binder(
                Binder::W,
                shape_level,
                pos_level,
                Spelled::El(shape_level, shape),
                Spelled::El(pos_level, pos),
            ),
            Term::TmSum { lhs_level, rhs_level, lhs, rhs } => {
                Former::Sum(lhs_level, rhs_level, Spelled::El(lhs_level, lhs), Spelled::El(rhs_level, rhs))
            }
            Term::TmId { level, ty, lhs, rhs } => {
                Former::Eq { strict: false, level, ty: Spelled::El(level, ty), lhs, rhs }
            }
            Term::TmSEq { level, ty, lhs, rhs } => {
                Former::Eq { strict: true, level, ty: Spelled::El(level, ty), lhs, rhs }
            }
            _ => return None,
        })
    }

    /// Whether two formers are the same one, whatever their components:
    /// the pairs [`Conv::lockstep`] compares.
    pub(crate) fn same_former(&self, other: &Former<'_>) -> bool {
        match (self, other) {
            (Former::Binder(k1, ..), Former::Binder(k2, ..)) => k1 == k2,
            (Former::Eq { strict: s1, .. }, Former::Eq { strict: s2, .. }) => s1 == s2,
            _ => std::mem::discriminant(self) == std::mem::discriminant(other),
        }
    }
}

/// The binders a lockstep walk ([`Conv::lockstep`]) is under, pushed onto
/// its scope only when a pair below them has to be judged by the domain:
/// two spellings that agree need no scope at all.
struct Under<'e, 'v> {
    base: &'e Env<'v>,
    /// Is what the walk started from closed ([`Spelled::closed`])? Then so
    /// is every pair it meets under no binder.
    closed: bool,
    /// The binders passed, outermost first.
    binders: Vec<(Rc<Type>, Level)>,
    /// `base` extended by a prefix of `binders`.
    scopes: Vec<Env<'v>>,
}

impl<'e, 'v> Under<'e, 'v> {
    fn new(base: &'e Env<'v>, closed: bool) -> Under<'e, 'v> {
        Under { base, closed, binders: Vec::new(), scopes: Vec::new() }
    }

    fn push(&mut self, ty: Rc<Type>, level: &Level) {
        self.binders.push((ty, level.clone()));
    }

    fn pop(&mut self) {
        self.binders.pop();
        self.scopes.truncate(self.binders.len());
    }

    /// `base` under every binder passed.
    fn env(&mut self) -> &Env<'v> {
        while self.scopes.len() < self.binders.len() {
            let (ty, level) = &self.binders[self.scopes.len()];
            let outer = self.scopes.last().unwrap_or(self.base);
            let inner = outer.push_entry_syn(Rc::clone(ty), level.clone());
            self.scopes.push(inner);
        }
        self.scopes.last().unwrap_or(self.base)
    }
}

/// Syntactic equality **modulo level equivalence** — the quotient DeLaM
/// ch. 05's Static Code lemma (`lem:dt:static`) takes over its equalities,
/// the paper's own example being that `Ty (ℓ ⊔ ℓ')` and `Ty (ℓ' ⊔ ℓ)` are
/// equal **as code**. Used only to compare boxed code, where layer `c` does
/// not compute and equivalence therefore *is* equality. Levels are
/// canonical by construction (`level.rs`), so the quotient is plain `==`;
/// see `LevelNf::canonical` for what would break that.
fn code_eq<T: PartialEq>(a: &T, b: &T) -> bool {
    a == b
}

/// `Ψ; Γ ⊢_i T ≈ T' : l` — convertibility of types.
pub fn conv_type(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    a: &Type,
    b: &Type,
    level: &Level,
    fuel: u64,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = ValueArena::new();
    Conv::<Values>::new(fuel, psi).ty_root(&Env::new(&arena, psi, gamma, layer), a, b, level)
}

/// `Ψ; Γ ⊢_i t ≈ t' : T @ l` — convertibility of terms at a type.
#[allow(clippy::too_many_arguments)]
pub fn conv_term(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    a: &Term,
    b: &Term,
    ty: &Type,
    level: &Level,
    fuel: u64,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = ValueArena::new();
    Conv::<Values>::new(fuel, psi).tm_root(&Env::new(&arena, psi, gamma, layer), a, b, ty, level)
}

/// [`conv_term`] with allocation/cache/application metrics collected in the
/// same caller-owned region as profiled kernel typing.
#[cfg(feature = "value-metrics")]
#[allow(clippy::too_many_arguments)]
pub fn conv_term_profiled(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    a: &Term,
    b: &Term,
    ty: &Type,
    level: &Level,
    fuel: u64,
    metrics: &ValueMetrics,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = ValueArena::profiled(metrics);
    Conv::<Values>::new(fuel, psi).tm_root(&Env::new(&arena, psi, gamma, layer), a, b, ty, level)
}

/// `Ψ ⊢_i Γ ≈ Δ` — convertibility of local contexts.
pub fn conv_local_ctx(
    psi: &GlobalCtx,
    layer: Layer,
    a: &LocalCtx,
    b: &LocalCtx,
    fuel: u64,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = ValueArena::new();
    let env = Env::new(&arena, psi, &LocalCtx::nil(), layer);
    Conv::<Values>::new(fuel, psi).ctx(&env, layer, a, b)
}

// -- entry points that borrow the caller's body cache ------------------------
//
// The four below are the entries `typing.rs` uses. They differ from the public
// ones above in one argument: a [`GlobalCache`] the *checker* owns, so the
// rescoped bodies a gate's definitions unfold to survive from one conversion
// query to the next instead of being rebuilt per query. The cache belongs to
// one Ψ (see [`GlobalCache`]), and the caller is the one that knows its Ψ is the
// same — `typing::Env` rebuilds it exactly where conversion's own `push_tele`
// does. `docs/kernel/conversion-query-arena-pooling-design.md` §3.

#[cfg(not(feature = "value-metrics"))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn conv_type_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    a: &Type,
    b: &Type,
    level: &Level,
    fuel: u64,
    cache: Rc<GlobalCache>,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    Conv::<Values>::new(fuel, psi).ty_root(&env, a, b, level)
}

#[cfg(feature = "value-metrics")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn conv_type_cached_with_metrics(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    a: &Type,
    b: &Type,
    level: &Level,
    fuel: u64,
    metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    Conv::<Values>::new(fuel, psi).ty_root(&env, a, b, level)
}

#[cfg(not(feature = "value-metrics"))]
pub(crate) fn conv_local_ctx_cached(
    psi: &GlobalCtx,
    layer: Layer,
    a: &LocalCtx,
    b: &LocalCtx,
    fuel: u64,
    cache: Rc<GlobalCache>,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, &LocalCtx::nil(), layer, cache);
    Conv::<Values>::new(fuel, psi).ctx(&env, layer, a, b)
}

#[cfg(feature = "value-metrics")]
pub(crate) fn conv_local_ctx_cached_with_metrics(
    psi: &GlobalCtx,
    layer: Layer,
    a: &LocalCtx,
    b: &LocalCtx,
    fuel: u64,
    metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    let env = Env::new_with(&arena, psi, &LocalCtx::nil(), layer, cache);
    Conv::<Values>::new(fuel, psi).ctx(&env, layer, a, b)
}

// -- entry points that take the checker's *descriptions* ---------------------
//
// `docs/elaborator/intro-by-type-design.md` §3.3: an [`ITy`] is consumed by exactly two
// operations, and both of them are a per-query arena's worth of value-domain
// work. The arena's lifetime is unchanged — it is built here and dropped
// when the query returns, exactly as `conv_type_cached`'s is — which is the
// whole point of the checker holding descriptions rather than values
// (§3.7: an arena kept past its query keeps everything it forced).
//
// Neither is reached on a declaration with no `@` form: every existing rule
// produces `ITy::Syn`, `Tc::conv_ty` routes a `Syn`-against-`Syn` query to
// `conv_type_cached` above, and `Tc::view` runs the rewriter unless it is
// looking at a selection or at an `@` annotation.

/// Reconstruct an ambient term at `depth` from a simple closure (closed term,
/// ambient identity, bound variable, or unannotated projection/application
/// spine over a local variable) without allocating in an arena.
fn tm_clo_to_ambient_term(c: &crate::value::TmClo<'_>, depth: u32, fuel: u8) -> Option<Rc<Term>> {
    if fuel == 0 {
        return None;
    }
    match c.view() {
        crate::value::TmCloView::Syn { env, body } => {
            if env.gshift() == 0 && crate::bounds::skip_term(body, 0) {
                return Some(Rc::clone(body));
            }
            if env.is_ambient_identity() && env.len() == depth {
                return Some(Rc::clone(body));
            }
            if let Term::Var(v) = &**body {
                return match env.lookup_bound(v.0)? {
                    Ok(inner) => tm_clo_to_ambient_term(inner, depth, fuel - 1),
                    Err(lvl) if lvl.0 < depth => {
                        Some(Rc::new(Term::Var(crate::term::LocalVar(depth - 1 - lvl.0))))
                    }
                    Err(_) => None,
                };
            }
            None
        }
        crate::value::TmCloView::Elim { head, elim } => {
            let base = tm_clo_to_ambient_term(head, depth, fuel - 1)?;
            match elim {
                crate::value::Elim::Fst { ann: None } => Some(Rc::new(Term::FstAt { pair: base })),
                crate::value::Elim::Snd { ann: None } => Some(Rc::new(Term::SndAt { pair: base })),
                crate::value::Elim::App { ann: None, arg } => {
                    let arg = tm_clo_to_ambient_term(arg, depth, fuel - 1)?;
                    Some(Rc::new(Term::AppAt { fun: base, arg }))
                }
                _ => None,
            }
        }
        crate::value::TmCloView::Val(v) => match v {
            crate::value::Val::Neutral(n) => neutral_to_ambient_term(n, depth, fuel - 1),
            _ => None,
        },
    }
}

fn neutral_to_ambient_term(n: &crate::value::VNeutral<'_>, depth: u32, fuel: u8) -> Option<Rc<Term>> {
    if fuel == 0 {
        return None;
    }
    let crate::value::Head::Var(lvl) = n.head else { return None };
    if lvl.0 >= depth {
        return None;
    }
    let mut cur = Rc::new(Term::Var(crate::term::LocalVar(depth - 1 - lvl.0)));
    let elims: Vec<_> = n.spine.iter_rev().collect();
    for elim in elims.into_iter().rev() {
        cur = match elim {
            crate::value::Elim::Fst { ann: None } => Rc::new(Term::FstAt { pair: cur }),
            crate::value::Elim::Snd { ann: None } => Rc::new(Term::SndAt { pair: cur }),
            crate::value::Elim::App { ann: None, arg } => {
                let arg = tm_clo_to_ambient_term(arg, depth, fuel - 1)?;
                Rc::new(Term::AppAt { fun: cur, arg })
            }
            _ => return None,
        };
    }
    Some(cur)
}

fn vty_to_ity(v: &VTy<'_>, depth: u32) -> Option<ITy> {
    match v {
        VTy::Nat => Some(ITy::Owned(Type::Nat)),
        VTy::Unit { level } => Some(ITy::Owned(Type::Unit { level: level.clone() })),
        VTy::Empty { level } => Some(ITy::Owned(Type::Empty { level: level.clone() })),
        VTy::SEmpty { level } => Some(ITy::Owned(Type::SEmpty { level: level.clone() })),
        VTy::Ty(l) => Some(ITy::Owned(Type::Ty(l.clone()))),
        VTy::Neutral(crate::value::VNeTy::El { level, tm }) => {
            let crate::value::Val::Neutral(n) = *tm else { return None };
            let tm = neutral_to_ambient_term(n, depth, 16)?;
            Some(ITy::Owned(Type::El { level: level.clone(), tm }))
        }
        _ => None,
    }
}

/// Extract an arena-free [`ITy`] directly from a 0-binder [`TyClo`] when its
/// closure environment carries no substitutions relative to the ambient scope
/// (either locally closed with `gshift == 0`, pure ambient `Env::identity`,
/// or `El(Var(i))` whose bound variable reconstructs to an ambient projection
/// spine). Zero substitution cost; keeps the decoded spelling verbatim.
fn ty_clo_to_ity(c: &crate::value::TyClo<'_>, depth: u32) -> Option<ITy> {
    match c.view() {
        crate::value::TyCloView::Syn { env, body } => {
            if env.gshift() == 0 && crate::bounds::skip_type(body, 0) {
                Some(ITy::Syn(Rc::clone(body)))
            } else if env.is_ambient_identity() {
                let d = env.len();
                if d == depth {
                    Some(ITy::Syn(Rc::clone(body)))
                } else if d < depth {
                    Some(ITy::At { ty: Rc::clone(body), depth: d })
                } else {
                    None
                }
            } else if env.gshift() == 0
                && let Type::El { level, tm } = &**body
                && let Term::Var(v) = &**tm
            {
                let ambient = match env.lookup_bound(v.0)? {
                    Ok(inner) => tm_clo_to_ambient_term(inner, depth, 16)?,
                    Err(lvl) if lvl.0 < depth => {
                        Rc::new(Term::Var(crate::term::LocalVar(depth - 1 - lvl.0)))
                    }
                    Err(_) => return None,
                };
                Some(ITy::Owned(Type::El { level: level.clone(), tm: ambient }))
            } else {
                None
            }
        }
        crate::value::TyCloView::Val(v) => vty_to_ity(v, depth),
        _ => None,
    }
}

/// Extract a direct [`ITy`] for a 1-binder codomain (`Π`) scoped at `depth + 1`.
fn ty_clo_to_ity_cod(c: &crate::value::TyClo<'_>, depth: u32) -> Option<ITy> {
    match c.view() {
        crate::value::TyCloView::Syn { env, body } => {
            if env.gshift() == 0 && crate::bounds::skip_type(body, 0) {
                Some(ITy::Syn(Rc::clone(body)))
            } else if env.is_ambient_identity() && env.len() == depth {
                Some(ITy::Syn(Rc::clone(body)))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Extract a locally-closed 1-binder `Σ` tail (`snd` does not mention the
/// bound variable or any outer local variable, so instantiation is an O(1)
/// no-op).
fn ty_clo_to_closed_snd(c: &crate::value::TyClo<'_>) -> Option<Rc<Type>> {
    match c.view() {
        crate::value::TyCloView::Syn { env, body }
            if env.gshift() == 0 && crate::bounds::skip_type(body, 0) =>
        {
            Some(Rc::clone(body))
        }
        _ => None,
    }
}

/// The head of a description's weak head normal form, **with the value
/// discarded**: the levels are syntax in both domains, and components whose
/// closures are already ambient syntax escape directly as arena-free [`ITy`]s
/// while bound-env components become new selections. Nothing the checker keeps
/// can outlive the arena.
pub(crate) enum ITyHead {
    Pi {
        dom_level: Level,
        cod_level: Level,
        dom: Option<ITy>,
        cod: Option<ITy>,
    },
    Sigma {
        fst_level: Level,
        snd_level: Level,
        fst: Option<ITy>,
        snd_closed: Option<Rc<Type>>,
    },
    Sum {
        lhs_level: Level,
        rhs_level: Level,
        lhs: Option<ITy>,
        rhs: Option<ITy>,
    },
    Other,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn conv_ity_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    a: &ITy,
    b: &ITy,
    level: &Level,
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    #[cfg(feature = "value-metrics")]
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    #[cfg(not(feature = "value-metrics"))]
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    Conv::<Values>::new(fuel, psi).ity_root(&env, a, b, level)
}

/// [`ITyHead`] of one description — `Tc::view`'s value-domain path.
#[allow(clippy::too_many_arguments)]
pub(crate) fn head_ity_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    t: &ITy,
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R<ITyHead> {
    debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
    #[cfg(feature = "value-metrics")]
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    #[cfg(not(feature = "value-metrics"))]
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    let mut cv = Conv::<Values>::new(fuel, psi);
    let d = gamma.entries.len() as u32;
    let w = dom::values::eval_ity(&mut cv, &env, t, d, true)?;
    Ok(match &*w {
        VTy::Pi { dom_level, cod_level, dom, cod } => ITyHead::Pi {
            dom_level: dom_level.clone(),
            cod_level: cod_level.clone(),
            dom: ty_clo_to_ity(dom, d),
            cod: ty_clo_to_ity_cod(cod, d),
        },
        VTy::Sigma { fst_level, snd_level, fst, snd } => ITyHead::Sigma {
            fst_level: fst_level.clone(),
            snd_level: snd_level.clone(),
            fst: ty_clo_to_ity(fst, d),
            snd_closed: ty_clo_to_closed_snd(snd),
        },
        VTy::Sum { lhs_level, rhs_level, lhs, rhs } => ITyHead::Sum {
            lhs_level: lhs_level.clone(),
            rhs_level: rhs_level.clone(),
            lhs: ty_clo_to_ity(lhs, d),
            rhs: ty_clo_to_ity(rhs, d),
        },
        _ => ITyHead::Other,
    })
}

/// View every receiver in a projection spine in one short-lived arena. The
/// type of the head has already been inferred; every selection is still
/// checked against a Sigma; `None` reports a receiver with a different head.
/// Also returns the final projected component as a direct arena-free [`ITy`]
/// when its closure is already ambient syntax. No value escapes this call.
#[allow(clippy::too_many_arguments)]
pub(crate) fn projection_heads_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    t: &ITy,
    selections: &[crate::typing::ity::Sel],
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R<Option<(Vec<(Level, Level)>, Option<ITy>)>> {
    projection_heads_cached_at(
        psi,
        gamma,
        gamma.entries.len() as u32,
        layer,
        t,
        selections,
        fuel,
        #[cfg(feature = "value-metrics")]
        metrics,
        cache,
    )
}

/// [`projection_heads_cached`] evaluated at an explicit ambient `depth`
/// (e.g. `lvl + 1` for a projection spine on a local variable bound at `lvl`),
/// producing levels and an optional resolved [`ITy`] scoped at `depth` that
/// remain valid at every extended `Γ` of length `>= depth`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn projection_heads_cached_at(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    depth: u32,
    layer: Layer,
    t: &ITy,
    selections: &[crate::typing::ity::Sel],
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R<Option<(Vec<(Level, Level)>, Option<ITy>)>> {
    debug_assert!(layer.computes());
    #[cfg(feature = "value-metrics")]
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    #[cfg(not(feature = "value-metrics"))]
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    let mut cv = Conv::<Values>::new(fuel, psi);
    dom::values::run_r(&mut cv, &env, |ev| {
        let mut w = dom::values::eval_ity_in(ev, &env, t, depth, true)?;
        let mut levels = Vec::with_capacity(selections.len());
        let mut resolved = None;
        for (i, sel) in selections.iter().enumerate() {
            let VTy::Sigma { fst_level, snd_level, fst, snd } = &*w else {
                return Ok(None);
            };
            levels.push((fst_level.clone(), snd_level.clone()));
            if i + 1 < selections.len() {
                // Typing grants fuel per view, rather than per whole spine.
                ev.set_fuel(fuel);
                crate::stats::sel_evals(1);
                w = dom::values::select_ity_in(ev, &env, w, sel, depth, true)?;
            } else {
                resolved = match sel {
                    crate::typing::ity::Sel::Fst => ty_clo_to_ity(fst, depth),
                    crate::typing::ity::Sel::Snd(_) => {
                        ty_clo_to_closed_snd(snd).map(ITy::Syn)
                    }
                    _ => None,
                };
            }
        }
        Ok(Some((levels, resolved)))
    })
}

/// View every layer of a contiguous chain of unannotated injections in one
/// short-lived arena: `t` is the type the outermost is checked against, and
/// `selections[i]` is [`Sel::Lhs`] or [`Sel::Rhs`], the summand layer `i`
/// descends into. Each layer's type must expose a sum; `None` reports one
/// that does not. The `+`'s two levels are returned per layer, together with
/// the final selected summand as a direct [`ITy`] when its closure is already
/// ambient syntax. No value escapes this call.
///
/// [`Sel::Lhs`]: crate::typing::ity::Sel::Lhs
/// [`Sel::Rhs`]: crate::typing::ity::Sel::Rhs
#[allow(clippy::too_many_arguments)]
pub(crate) fn injection_heads_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    t: &ITy,
    selections: &[crate::typing::ity::Sel],
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> R<Option<(Vec<(Level, Level)>, Option<ITy>)>> {
    debug_assert!(layer.computes());
    #[cfg(feature = "value-metrics")]
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    #[cfg(not(feature = "value-metrics"))]
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    let mut cv = Conv::<Values>::new(fuel, psi);
    let depth = gamma.entries.len() as u32;
    dom::values::run_r(&mut cv, &env, |ev| {
        let mut w = dom::values::eval_ity_in(ev, &env, t, depth, true)?;
        let mut levels = Vec::with_capacity(selections.len());
        let mut resolved = None;
        for (i, sel) in selections.iter().enumerate() {
            let VTy::Sum { lhs_level, rhs_level, lhs, rhs } = &*w else {
                return Ok(None);
            };
            levels.push((lhs_level.clone(), rhs_level.clone()));
            if i + 1 < selections.len() {
                // Fuel per view, as for a projection spine.
                ev.set_fuel(fuel);
                crate::stats::sel_evals(1);
                w = dom::values::select_ity_in(ev, &env, w, sel, depth, true)?;
            } else {
                let target = match sel {
                    crate::typing::ity::Sel::Lhs => lhs,
                    crate::typing::ity::Sel::Rhs => rhs,
                    _ => unreachable!("injection_heads_cached takes Lhs/Rhs"),
                };
                resolved = ty_clo_to_ity(target, depth);
            }
        }
        Ok(Some((levels, resolved)))
    })
}

/// Result of viewing a right-nested `pair@` chain in one arena: the prefix of
/// layers that exposed a `Σ` (each with its levels and optional pre-resolved
/// `fst` type), the final tail's optional pre-resolved type when all layers
/// succeeded, and any evaluation error that stopped the walk early (deferred
/// until earlier fields have been checked so error ordering stays exact).
pub(crate) struct PairHeads {
    pub(crate) layers: Vec<(Level, Level, Option<ITy>)>,
    pub(crate) tail: Option<ITy>,
    pub(crate) err: Option<ConvError>,
}

/// View every layer of a right-nested chain of unannotated `pair@` intros in
/// one short-lived arena — the product twin of [`injection_heads_cached`].
/// `fsts[i]` is the first component at layer `i` (used to advance `Σ`'s `snd`
/// to layer `i + 1`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn pair_heads_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    t: &ITy,
    fsts: &[&Rc<Term>],
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> PairHeads {
    debug_assert!(layer.computes());
    #[cfg(feature = "value-metrics")]
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    #[cfg(not(feature = "value-metrics"))]
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    let mut cv = Conv::<Values>::new(fuel, psi);
    let depth = gamma.entries.len() as u32;
    let mut layers = Vec::with_capacity(fsts.len());
    let mut tail = None;
    let res = dom::values::run_r(&mut cv, &env, |ev| {
        let mut w = dom::values::eval_ity_in(ev, &env, t, depth, true)?;
        for (i, fst_tm) in fsts.iter().enumerate() {
            let VTy::Sigma { fst_level, snd_level, fst, snd } = &*w else {
                return Ok(());
            };
            layers.push((fst_level.clone(), snd_level.clone(), ty_clo_to_ity(fst, depth)));
            if i + 1 < fsts.len() {
                ev.set_fuel(fuel);
                crate::stats::sel_evals(1);
                let sel = crate::typing::ity::Sel::Snd(Rc::clone(fst_tm));
                w = dom::values::select_ity_in(ev, &env, w, &sel, depth, true)?;
            } else {
                tail = ty_clo_to_closed_snd(snd).map(ITy::Syn);
            }
        }
        Ok(())
    });
    PairHeads { layers, tail, err: res.err() }
}

/// Result of viewing a chain of `app@` eliminations over a non-syntactic
/// [`ITy`] (typically a projection out of a dependent record) in one arena.
pub(crate) struct AppHeads {
    pub(crate) layers: Vec<(Level, Level, Option<ITy>)>,
    pub(crate) result: Option<ITy>,
    pub(crate) err: Option<ConvError>,
}

/// View every layer of an `app@` spine `f(a₀, …, aₖ₋₁)` in one short-lived
/// arena and one [`Eval`] run, avoiding quadratic `O(k² + k·d)` re-evaluation
/// of `ITy::Sel` towers over bundled record methods.
#[allow(clippy::too_many_arguments)]
pub(crate) fn app_heads_cached(
    psi: &GlobalCtx,
    gamma: &LocalCtx,
    layer: Layer,
    t: &ITy,
    args: &[&Rc<Term>],
    fuel: u64,
    #[cfg(feature = "value-metrics")] metrics: Option<&ValueMetrics>,
    cache: Rc<GlobalCache>,
) -> AppHeads {
    debug_assert!(layer.computes());
    #[cfg(feature = "value-metrics")]
    let arena = metrics.map_or_else(ValueArena::new, ValueArena::profiled);
    #[cfg(not(feature = "value-metrics"))]
    let arena = ValueArena::new();
    let env = Env::new_with(&arena, psi, gamma, layer, cache);
    let mut cv = Conv::<Values>::new(fuel, psi);
    let depth = gamma.entries.len() as u32;
    let mut layers = Vec::with_capacity(args.len());
    let mut result = None;
    let res = dom::values::run_r(&mut cv, &env, |ev| {
        let mut w = dom::values::eval_ity_in(ev, &env, t, depth, true)?;
        for (i, arg_tm) in args.iter().enumerate() {
            let VTy::Pi { dom_level, cod_level, dom, cod } = &*w else {
                return Ok(());
            };
            layers.push((dom_level.clone(), cod_level.clone(), ty_clo_to_ity(dom, depth)));
            if i + 1 < args.len() {
                ev.set_fuel(fuel);
                crate::stats::sel_evals(1);
                let sel = crate::typing::ity::Sel::App(Rc::clone(arg_tm));
                w = dom::values::select_ity_in(ev, &env, w, &sel, depth, true)?;
            } else {
                // Try direct ambient extraction of the final codomain without
                // forcing it further: first closed/ambient syntax, or El(Var)
                // resolved through the applied environment.
                result = if let Some((cenv, body)) = cod.as_syn() {
                    if cenv.gshift() == 0 && crate::bounds::skip_type(body, 0) {
                        Some(ITy::Syn(Rc::clone(body)))
                    } else if cenv.gshift() == 0
                        && let Type::El { level, tm } = &**body
                        && let Term::Var(v) = &**tm
                    {
                        if v.0 == 0 {
                            Some(ITy::Owned(Type::El {
                                level: level.clone(),
                                tm: Rc::clone(arg_tm),
                            }))
                        } else {
                            match cenv.lookup_bound(v.0 - 1) {
                                Some(Ok(inner)) => tm_clo_to_ambient_term(inner, depth, 16)
                                    .map(|tm| ITy::Owned(Type::El { level: level.clone(), tm })),
                                Some(Err(lvl)) if lvl.0 < depth => Some(ITy::Owned(Type::El {
                                    level: level.clone(),
                                    tm: Rc::new(Term::Var(crate::term::LocalVar(depth - 1 - lvl.0))),
                                })),
                                _ => None,
                            }
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
            }
        }
        Ok(())
    });
    AppHeads { layers, result, err: res.err() }
}


/// The **differential oracle**: conversion decided by the `reduce.rs` term
/// rewriter instead of by the value machine.
///
/// Not a checking API. Nothing in the kernel calls anything here, and
/// nothing outside a test should: the entry points above are conversion.
/// It exists because "ch. 06 verbatim" is the *specification*
/// (`reduce.rs`), not the algorithm (`docs/kernel/nbe-conversion-design.md`).
/// These functions are the same comparison arms instantiated at
/// [`dom::Syn`], so a test can run the two engines over one corpus and
/// require verdict-for-verdict agreement (`tests/conv_differential.rs`,
/// `tests/eval_differential.rs`). That standing evidence is one of the three
/// compensating controls the design doc §11.3 names; deleting it would
/// remove the only mechanical check that the machine still decides the
/// relation the paper states.
pub mod oracle {
    use super::*;

    /// [`super::conv_type`] decided by the rewriter.
    pub fn conv_type(
        psi: &GlobalCtx,
        gamma: &LocalCtx,
        layer: Layer,
        a: &Type,
        b: &Type,
        level: &Level,
        fuel: u64,
    ) -> R {
        debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
        let arena = ValueArena::new();
        Conv::<Syn>::new(fuel, psi).ty_root(&Env::new(&arena, psi, gamma, layer), a, b, level)
    }

    /// [`super::conv_term`] decided by the rewriter.
    #[allow(clippy::too_many_arguments)]
    pub fn conv_term(
        psi: &GlobalCtx,
        gamma: &LocalCtx,
        layer: Layer,
        a: &Term,
        b: &Term,
        ty: &Type,
        level: &Level,
        fuel: u64,
    ) -> R {
        debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
        let arena = ValueArena::new();
        Conv::<Syn>::new(fuel, psi).tm_root(&Env::new(&arena, psi, gamma, layer), a, b, ty, level)
    }

    /// [`super::conv_local_ctx`] decided by the rewriter.
    pub fn conv_local_ctx(
        psi: &GlobalCtx,
        layer: Layer,
        a: &LocalCtx,
        b: &LocalCtx,
        fuel: u64,
    ) -> R {
        debug_assert!(layer.computes(), "convertibility is only invoked at computing layers");
        let arena = ValueArena::new();
        let env = Env::new(&arena, psi, &LocalCtx::nil(), layer);
        Conv::<Syn>::new(fuel, psi).ctx(&env, layer, a, b)
    }
}

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

/// The ambient scope of a comparison: Ψ, Γ, and the layer index. The
/// universe context L participates only by shifting (its length is never
/// consulted), so it is not tracked. Extending a namespace clones this
/// handle; the parts that grow are shared, so a clone is cheap.
///
/// Γ is carried as its length, the syntax of a prefix of it, and the
/// domain objects of the rest. `gamma` holds an entry's syntax only when
/// the entry has some: every entry at the syntax domain, and at the value
/// domain only the Γ the conversion started in (and what [`Under`] pushes
/// before any value binder), since a binder conversion pushes there has a
/// value for its type and no syntax. The helpers that build identity
/// substitutions read Γ's [`CtxShape`] ([`Env::shape`]) and no entry. The
/// scope a *value* needs — the environment ρ of neutral variables, and each
/// entry's type as a domain object for [`Dom::var_type`] — is
/// [`Env<'v>::rho`] and [`Env<'v>::vtys`].
#[derive(Clone)]
struct Env<'v> {
    /// Query-local storage for value closures and persistent environments.
    /// Kept here rather than in every compact value-domain `Env` handle.
    arena: &'v ValueArena<'v>,
    /// Shared, not cloned: a binder push clones the whole scope, and Ψ's
    /// bindings each carry a local context of their own. Only `push_tele`
    /// changes Ψ, and it is a layer-m path.
    psi: Rc<GlobalCtx>,
    /// Rescoped definition bodies and binding signatures for **this** Ψ
    /// (`reduce::GlobalCache`). Shared with every scope that shares the Ψ and
    /// rebuilt by the one operation that does not — `push_tele`.
    cache: Rc<GlobalCache>,
    /// Shared, not copied: a binder push clones the whole scope, and
    /// [`crate::term::CtxEntries`] is a spine, so extending Γ costs one cell
    /// and cloning this field costs a refcount bump
    /// (issues/context-representation-clones.md). A prefix of Γ: the
    /// entries whose type is known as syntax ([`Env::syntax_entry`]).
    gamma: LocalCtx,
    /// `|Γ|`, counting the entries past `gamma`.
    len: u32,
    layer: Layer,
    /// The entry types of the binders **conversion itself pushed**, as domain
    /// objects, innermost first: those are the ones with no syntax in
    /// `gamma`. Everything older than `vbase` is still syntax there and is
    /// read back on demand, so entering a conversion costs no work per Γ
    /// entry (built eagerly, it would be O(|Γ|) allocations per query).
    vtys: TyEnv<'v>,
    /// The Γ-length at which `vtys` starts.
    vbase: u32,
    /// The telescope [`Dom::push_spec`] pushed to build this scope, as
    /// `(univs, globals, locals)`. Read by [`Dom::embed_ty_at`], which has to
    /// carry a recursor's stored environment across exactly that telescope.
    tele: (u32, u32, u32),
    /// Scope id at the base prefix `vbase` (before any `vtys` entry was
    /// pushed); `0` at the root query and fresh at each `in_ctx` / `push_tele`.
    base_scope_id: u64,
    /// Structural id for this `Γ`/`Ψ` branch (`ValueArena::push_scope_id`),
    /// bumped whenever `in_ctx`, `push_entry`, or `push_tele` changes the
    /// ambient binder types.
    scope_id: u64,
}

/// A persistent list of value-domain entry types: `Env<'v>` is cloned once per
/// binder push on conversion's hottest path, so this must not be a `Vec`.
#[derive(Clone)]
struct TyEnv<'v>(Option<Rc<TyEnvNode<'v>>>);

struct TyEnvNode<'v> {
    ty: &'v TyClo<'v>,
    level: Level,
    scope_id: u64,
    rest: TyEnv<'v>,
}

impl<'v> TyEnv<'v> {
    fn empty() -> TyEnv<'v> {
        TyEnv(None)
    }

    fn push(&self, ty: &'v TyClo<'v>, level: Level, scope_id: u64) -> TyEnv<'v> {
        TyEnv(Some(Rc::new(TyEnvNode { ty, level, scope_id, rest: self.clone() })))
    }

    /// The `scope_id` recorded `i` binders out from the innermost one.
    fn scope_nth(&self, i: u32) -> Option<u64> {
        let mut cur = self;
        let mut k = i;
        loop {
            let n = cur.0.as_ref()?;
            if k == 0 {
                return Some(n.scope_id);
            }
            k -= 1;
            cur = &n.rest;
        }
    }

    /// The entry `i` binders out from the innermost one.
    fn nth(&self, i: u32) -> Option<(&'v TyClo<'v>, &Level)> {
        let mut cur = self;
        let mut k = i;
        loop {
            let n = cur.0.as_ref()?;
            if k == 0 {
                return Some((n.ty, &n.level));
            }
            k -= 1;
            cur = &n.rest;
        }
    }

    /// Outermost first.
    fn to_vec(&self) -> Vec<(&'v TyClo<'v>, Level)> {
        let mut out = Vec::new();
        let mut cur = self;
        while let Some(n) = cur.0.as_ref() {
            out.push((n.ty, n.level.clone()));
            cur = &n.rest;
        }
        out.reverse();
        out
    }
}

impl<'v> Env<'v> {
    fn new(
        arena: &'v ValueArena<'v>,
        psi: &GlobalCtx,
        gamma: &LocalCtx,
        layer: Layer,
    ) -> Env<'v> {
        Env::new_with(arena, psi, gamma, layer, Rc::new(GlobalCache::for_psi(psi)))
    }

    /// As [`Env::new`], but over a [`GlobalCache`] the caller keeps: the checker
    /// owns one per gate, so the rescoping survives the query that paid for it.
    fn new_with(
        arena: &'v ValueArena<'v>,
        psi: &GlobalCtx,
        gamma: &LocalCtx,
        layer: Layer,
        cache: Rc<GlobalCache>,
    ) -> Env<'v> {
        Env {
            arena,
            psi: Rc::new(psi.clone()),
            cache,
            gamma: gamma.clone(),
            len: gamma.entries.len() as u32,
            layer,
            vtys: TyEnv::empty(),
            vbase: gamma.entries.len() as u32,
            tele: (0, 0, 0),
            base_scope_id: 0,
            scope_id: 0,
        }
    }

    /// Scope id for the `Γ`-prefix of length `depth`. Two closures whose
    /// `sat` bounds are both `<= depth` cannot reference any binder at level
    /// `>= depth`, so their verdict depends only on `Γ[0..depth]`.
    #[inline]
    fn scope_at(&self, depth: u32) -> u64 {
        if depth >= self.len {
            self.scope_id
        } else if depth <= self.vbase {
            self.base_scope_id
        } else {
            self.vtys.scope_nth(self.len - depth).unwrap_or(self.base_scope_id)
        }
    }

    /// Structural scope id covering only the pending binder window
    /// `Γ[from..to]`, rooted at `self.base_scope_id`. Used by
    /// `Values::tm_memo_key` when `sat > home`: any capture already inside a
    /// shared `TmClo` predates any sibling branch that diverged before `from`
    /// (`ValueArena::tm_syn` keys shared syntax on the full `env.scope_id`),
    /// so only the pending binders `from..to` that `open_tm` supplies from
    /// `env` can differ between two calls on the same closure pair.
    fn pending_scope_id(&self, from: u32, to: u32) -> u64 {
        let to = to.min(self.len);
        let from = from.max(self.vbase).min(to);
        if from >= to {
            return self.base_scope_id;
        }
        let skip = self.len - to;
        let count = (to - from) as usize;
        let mut cur = &self.vtys;
        for _ in 0..skip {
            let Some(n) = cur.0.as_ref() else { return self.base_scope_id };
            cur = &n.rest;
        }
        if count <= 4 {
            let mut slice: [Option<(&'v TyClo<'v>, Level)>; 4] = [None; 4];
            for slot in slice[..count].iter_mut().rev() {
                let Some(n) = cur.0.as_ref() else { break };
                *slot = Some((n.ty, n.level));
                cur = &n.rest;
            }
            let mut sid = self.base_scope_id;
            for (ty, level) in slice[..count].iter().flatten() {
                sid = self.arena.push_scope_id(sid, ty, *level);
            }
            sid
        } else {
            let mut entries = Vec::with_capacity(count);
            for _ in 0..count {
                let Some(n) = cur.0.as_ref() else { break };
                entries.push((n.ty, n.level));
                cur = &n.rest;
            }
            let mut sid = self.base_scope_id;
            for (ty, level) in entries.into_iter().rev() {
                sid = self.arena.push_scope_id(sid, ty, level);
            }
            sid
        }
    }

    /// The local environment of the value domain: the identity environment
    /// of Γ, entry `j` from the outer end the neutral variable at level `j`.
    /// It is a length ([`value::Env::identity`]), so the scope does not
    /// carry it: pushing a binder is pushing Γ, and no outer shift moves a
    /// variable.
    fn rho(&self) -> value::Env<'v> {
        value::Env::identity(self.len)
    }

    /// Γ's [`CtxShape`]: all the identity substitutions of the shared
    /// helpers read of it.
    fn shape(&self) -> CtxShape {
        CtxShape { base: self.gamma.base, len: self.len }
    }

    /// The syntax of the entry `x` names, when Γ holds it as syntax: always
    /// at the syntax domain, and at the value domain for the Γ a conversion
    /// started in.
    fn syntax_entry(&self, x: LocalVar) -> Option<&CtxEntry> {
        let i = self.len.checked_sub(1 + x.0)?;
        let have = self.gamma.entries.len() as u32;
        self.gamma.entries.nth_inner(have.checked_sub(1 + i)?)
    }

    fn with_layer(&self, layer: Layer) -> Env<'v> {
        Env { layer, ..self.clone() }
    }

    /// Replace Γ (and the layer) — used where a rule compares inside a
    /// *different* local context, e.g. `Ψ; Δ ⊢_p T ≈ T'`. The value domain's
    /// scope is rebuilt from scratch: a different Γ is a different set of
    /// variables, at levels of its own.
    fn in_ctx(&self, gamma: LocalCtx, layer: Layer) -> Env<'v> {
        let vbase = gamma.entries.len() as u32;
        let sid = self.arena.next_scope_id();
        Env {
            gamma,
            len: vbase,
            layer,
            vtys: TyEnv::empty(),
            vbase,
            tele: (0, 0, 0),
            base_scope_id: sid,
            scope_id: sid,
            ..self.clone()
        }
    }

    /// `Γ, x : T @ l`. Reached through [`Dom::push_entry`], never directly:
    /// at the value domain pushing a binder also extends ρ with the binder's
    /// fresh neutral, and records the entry's type as a domain object.
    ///
    /// An entry with syntax extends `gamma` while `gamma` is the whole of Γ;
    /// past a binder with no syntax it is a domain object only.
    fn push_entry_syn(&self, ty: Rc<Type>, level: Level) -> Env<'v> {
        let vty = self.arena.ty(TyClo::new(self.rho(), Rc::clone(&ty)));
        self.push_entry(Some(ty), vty, level)
    }

    fn push_entry(&self, ty: Option<Rc<Type>>, vty: &'v TyClo<'v>, level: Level) -> Env<'v> {
        let mut e = self.clone();
        let sid = self.arena.push_scope_id(self.scope_id, vty, level);
        e.vtys = e.vtys.push(vty, level, sid);
        if let Some(ty) = ty
            && e.gamma.entries.len() as u32 == e.len
        {
            e.gamma.entries.push(CtxEntry { ty, level });
        }
        e.len += 1;
        e.scope_id = sid;
        e
    }

    /// Push a telescope: `tu` universe binders then the given global
    /// bindings (each already scoped over `L, ℓ⃗` and its Ψ-prefix). The
    /// ambient Ψ and Γ are weakened accordingly — and so, at the value
    /// domain, is every value the scope carries (`value::shift`).
    fn push_tele(&self, tu: u32, globals: Vec<GlobalBinding>) -> Env<'v> {
        let tg = globals.len() as u32;
        let mut psi = shift_univ_psi(&self.psi, tu);
        psi.extend(globals);
        let cache = Rc::new(GlobalCache::for_psi(&psi));
        let psi = Rc::new(psi);
        let o = Outer { arena: self.arena, univs: tu, globals: tg };
        let base_sid = self.arena.next_scope_id();
        let mut sid = base_sid;
        let mut vtys = TyEnv::empty();
        for (t, l) in self.vtys.to_vec() {
            let shifted = value::shift::ty_clo(&t, o);
            sid = self.arena.push_scope_id(sid, shifted, l);
            vtys = vtys.push(shifted, l, sid);
        }
        Env {
            arena: self.arena,
            psi,
            cache,
            gamma: self.gamma.shift_univ(tu).shift_global(tg),
            len: self.len,
            layer: self.layer,
            vtys,
            vbase: self.vbase,
            tele: (tu, tg, 0),
            base_scope_id: base_sid,
            scope_id: sid,
        }
    }

    fn push_univs(&self, n: u32) -> Env<'v> {
        self.push_tele(n, vec![])
    }

    fn push_global(&self, b: GlobalBinding) -> Env<'v> {
        self.push_tele(0, vec![b])
    }
}

/// Ψ-lookup: `bindings[len - 1 - v]` (0 is innermost). The result is scoped
/// over its *prefix* of Ψ — callers shift by `v + 1`.
fn lookup(psi: &GlobalCtx, v: GlobalVar) -> Option<&GlobalBinding> {
    psi.lookup(v).map(|(_, binding)| binding)
}

/// The **definition** at the head of a δ-stuck spine, if any: the one
/// global whose unfolding would let this term reduce further. Exactly the
/// scrutinee/head positions [`crate::reduce::is_neutral_term`] recurses
/// through.
fn delta_head(t: &Term, defs: Defs<'_>) -> Option<GlobalVar> {
    delta_head_in(t, defs, false)
}

/// [`delta_head`], knowing whether an elimination that unseals is waiting on
/// `t`: under one, a sealed theorem's application is δ-stuck too, since
/// stepping the elimination unseals it (`reduce::step_scrut`).
fn delta_head_in(t: &Term, defs: Defs<'_>, eliminated: bool) -> Option<GlobalVar> {
    match t {
        Term::GlobalTm { var, .. } => {
            (defs.is_defined(*var) || (eliminated && defs.is_sealed(*var))).then_some(*var)
        }
        Term::ElimNat { scrut, .. }
        | Term::ElimEmpty { scrut, .. }
        | Term::UnsquashEmpty { scrut, .. }
        | Term::Case { scrut, .. }
        | Term::ElimW { scrut, .. }
        | Term::ElimWf { scrut, .. }
        | Term::ElimIWf { scrut, .. }
        | Term::Out { scrut, .. } => delta_head_in(scrut, defs, true),
        Term::ElimSEmpty { scrut, .. }
        | Term::LetBoxTy { scrut, .. }
        | Term::LetBoxTm { scrut, .. }
        | Term::ElimCodeTy { scrut, .. }
        | Term::ElimCodeTm { scrut, .. } => delta_head_in(scrut, defs, false),
        Term::J { proof, .. } => delta_head_in(proof, defs, true),
        Term::Fst { pair, .. }
        | Term::Snd { pair, .. }
        | Term::FstAt { pair }
        | Term::SndAt { pair } => delta_head_in(pair, defs, true),
        // A saturated closed call of a withheld definition is δ-stuck on it
        // (`reduce::withheld_call`); any other call of one is a neutral.
        Term::App { fun, .. } | Term::AppAt { fun, .. } => {
            crate::reduce::withheld_call(t, defs).or_else(|| delta_head_in(fun, defs, eliminated))
        }
        Term::UApp { fun, .. }
        | Term::CtxApp { fun, .. }
        | Term::TyApp { fun, .. } => delta_head_in(fun, defs, eliminated),
        _ => None,
    }
}

/// [`delta_head`] for types: a type is δ-stuck only under `El` (type-level
/// globals `U^δ` carry no body).
fn delta_head_ty(t: &Type, defs: Defs<'_>) -> Option<GlobalVar> {
    match t {
        Type::El { tm, .. } => delta_head(tm, defs),
        Type::Vec { len, .. } | Type::Fin { len } | Type::DVec { len, .. } => {
            delta_head(len, defs)
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// The checker
// ---------------------------------------------------------------------------

/// Left side / right side of a recursor comparison (`C_A` inputs).
///
/// `motives` and `branches` are the only Γ-scoped **raw syntax** an
/// elimination carries, so they come with the scope they are read in
/// ([`Dom::RecCtx`]) rather than alone: at the value domain they agree with
/// the rewriter's rewritten copies only through the elimination's stored
/// environment.
struct RecSide<'a, 'v, D: Dom<'v>> {
    l1: &'a Level,
    l2: &'a Level,
    motives: Rc<Motives>,
    branches: Rc<Branches>,
    rec: D::RecCtx,
}

struct Conv<'v, D: Dom<'v>> {
    fuel: u64,
    /// Verdicts of [`Conv::tm`] already reached in this run, keyed by the
    /// two closures' identities and the scope they are read in
    /// ([`Dom::tm_memo_key`]). A closure read in one scope denotes one
    /// term, and a well-typed term has one type up to conversion, so the
    /// verdict for a pair in a scope is a fact about it: convertible, or
    /// definitely not. The scope is part of the fact: a binder body is one
    /// closure under every type its binder is read at. Exhaustion is not a verdict and is
    /// never stored. It carries the repeated sub-comparisons a δ-lazy
    /// comparison makes of the same closures; it cannot carry a lockstep
    /// unfolding, whose closures are fresh on every step — see the same-head arm of
    /// [`Conv::tm_w`] for that case.
    memo: VerdictMemo<D::MemoKey>,
    /// Query-scoped structural-equality memo shared across syntactic closure
    /// comparisons in `D::ty_eq_fast` / `D::tm_identity_fast`
    /// (`issues/conversion-neutral-dag-syntax-memo.md`). Every `Rc` node
    /// compared through it lives in `ValueArena<'v>`, which outlives `Conv<'v, D>`,
    /// so recorded pointer pairs cannot suffer ABA reuse.
    syntax_memo: crate::syntax_eq::PairMemo,
    /// Does Ψ contain any definition at all? Decided once, because when it
    /// does not — every fixture that only declares — the δ-lazy stage below
    /// has nothing to find, and paying for it is a visible constant. Telescope
    /// pushes never introduce definitions, so the answer cannot change while
    /// a comparison runs.
    has_defs: bool,
    /// Live native frames of [`Conv::tm`]/[`Conv::ty`], bounded by
    /// [`NATIVE_DEPTH_LIMIT`] and handed on to every evaluator run from
    /// inside them, so that one budget bounds the whole stack
    /// (docs/kernel/native-depth-budget-design.md).
    depth: u32,
    /// Comparisons met [`crate::term::SPINE_ITERATE_AT`] frames deep,
    /// queued instead of descended into ([`crate::premises`]): a rule's
    /// premises are a conjunction, so a long vector or list compared
    /// component by component is a loop, not a frame per element. The queue
    /// is drained by the comparison that returns to depth zero
    /// ([`Conv::settle_at_top`]), and within a speculative attempt by the
    /// attempt itself ([`Conv::delta_lazy`]), so no verdict — and no
    /// attempt's — leaves with a queued premise unjudged. A memo `true` made
    /// while premises are queued is provisional ([`VerdictMemo`]).
    deferred: PremiseQueue<(Env<'v>, D::TmC, D::TmC, D::TyC, Level)>,
    /// A debug build's second judgment of a [`ClosedPairs`] hit: it neither
    /// reads nor writes the table it is checking.
    rejudging: bool,
    /// Thread-local unseal / withheld-unfold counts when this `Conv` began.
    /// Used by [`Conv::closed_learn`] to ensure cross-gate shared pairs never
    /// depend on an unrecorded sealed proof or withheld definition unfold.
    unseals_at_start: u64,
    withheld_at_start: u64,
    _dom: PhantomData<(&'v (), D)>,
}

impl<'v, D: Dom<'v>> Conv<'v, D> {
    fn new(fuel: u64, psi: &GlobalCtx) -> Conv<'v, D> {
        // A sealed proof unfolds where an elimination is stuck on it, through
        // the same δ stage (`reduce::Defs::sealed_body`).
        let has_defs = !psi.sealed.is_empty()
            || psi.bindings.iter().any(|b| matches!(b, GlobalBinding::Tm { body: Some(_), .. }));
        Conv {
            fuel,
            has_defs,
            memo: VerdictMemo::new(),
            syntax_memo: crate::syntax_eq::PairMemo::default(),
            depth: 0,
            deferred: PremiseQueue::new(),
            rejudging: false,
            unseals_at_start: crate::unseal::count(),
            withheld_at_start: crate::withheld::count(),
            _dom: PhantomData,
        }
    }

    fn spend(&mut self) -> R {
        if self.fuel == 0 {
            return Err(ConvError::OutOfFuel);
        }
        self.fuel -= 1;
        Ok(())
    }

    /// Take one native frame of the depth budget; the caller gives it back
    /// with `self.depth -= 1` once its recursive call has returned. Paired by
    /// hand rather than by a guard type because a guard would borrow `self`
    /// across the comparison nodes and Nat tail loop.
    fn descend(&mut self) -> R {
        if self.depth >= NATIVE_DEPTH_LIMIT {
            return Err(ConvError::OutOfFuel);
        }
        self.depth += 1;
        Ok(())
    }

    /// The δ-environment of a comparison: definitions unfold exactly at the
    /// computing layers (see [`Defs`]). Conversion is only ever invoked at
    /// p/m, so this is transparent in practice — the gate is here so that
    /// the one invariant that must never bend is stated where it is used,
    /// not assumed from the call sites.
    fn defs<'a>(&self, env: &'a Env<'v>) -> Defs<'a> {
        if self.has_defs && env.layer.computes() {
            Defs::transparent_cached(&env.psi, &env.cache)
        } else {
            Defs::opaque()
        }
    }

    /// The δ-lazy attempt: with both sides stuck at the *same* defined
    /// global head, try neutral-spine comparison first — `f a⃗ ≈ f a⃗`
    /// settles on the spine, and neither `f`'s body nor a type-directed η
    /// expansion is materialized. Failure means "unfold and retry", not
    /// "not convertible".
    ///
    /// Guard semantics: catch `NotConvertible`, propagate `OutOfFuel` (the
    /// shared budget is spent and the verdict must not depend on *where* it
    /// died), and no fuel refund — monotone-decreasing fuel is the totality
    /// argument.
    fn delta_lazy<T>(&mut self, attempt: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        // An attempt is a verdict of its own: the comparisons it queued are
        // judged before it counts as a success, and dropped with it when it
        // fails ([`Conv::deferred`]).
        let queued = self.deferred.open_attempt();
        let memo = self.memo.open_attempt();
        let mark = queued.mark();
        let tried = attempt(self).and_then(|v| self.drain_deferred(mark).map(|()| v));
        self.memo.close_attempt(memo, tried.is_ok());
        self.deferred.close_attempt(queued, tried.is_ok());
        match tried {
            Ok(v) => Ok(Some(v)),
            Err(ConvError::NotConvertible) => Ok(None),
            Err(e) => Err(e),
        }
    }

    /// Memoize a success; provisionally when its subtree queued premises
    /// (`epoch` is the queue's [`PremiseQueue::epoch`] when it started), or
    /// when any are queued at all — it may stand on a provisional entry's
    /// memo hit, whose premises are still waiting.
    fn memo_true(&mut self, key: D::MemoKey, epoch: u64) {
        let provisional = self.deferred.queued_since(epoch) || !self.deferred.is_empty();
        self.memo.succeeded(key, provisional);
    }

    /// Judge the comparisons queued past `mark`, at the current depth (each
    /// may queue more, which this loop also takes).
    #[cold]
    #[inline(never)]
    fn drain_deferred(&mut self, mark: usize) -> R {
        let drain = self.deferred.begin_drain(mark, self.depth);
        let mut verdict = Ok(());
        while let Some(((env, a, b, ty, l), start)) = self.deferred.pop(&drain) {
            if let Err(e) = self.tm(&env, &a, &b, &ty, &l) {
                verdict = Err(e);
                break;
            }
            self.deferred.judged(start);
        }
        self.deferred.end_drain(drain, verdict.is_ok());
        verdict
    }

    /// Queue a comparison met too deep to descend into.
    #[cold]
    #[inline(never)]
    fn defer_tm(&mut self, env: &Env<'v>, a: &D::TmC, b: &D::TmC, ty: &D::TyC, l: &Level) -> R {
        self.deferred.defer((env.clone(), a.clone(), b.clone(), ty.clone(), l.clone()));
        Ok(())
    }

    /// A comparison back at depth zero settles the queue: drained after a
    /// success, dropped after a failure.
    fn settle_at_top(&mut self, result: R) -> R {
        // A drain at depth zero is already taking the queue: a comparison
        // it popped returning there leaves the rest to that loop.
        if self.depth != 0
            || self.deferred.draining_at_top()
            || (self.deferred.is_empty() && !self.memo.has_provisional())
        {
            return result;
        }
        let result = result.and_then(|()| self.drain_deferred(0));
        if result.is_err() {
            self.deferred.drop_past(0);
        }
        self.memo.settle_at_top(result.is_ok());
        result
    }

    /// `L ⊢ l ≈ l' : Level` as a premise.
    fn lev_eq(&self, a: &Level, b: &Level) -> R {
        if a.equiv(b) { Ok(()) } else { Err(NC) }
    }

    // -- types --------------------------------------------------------------

    /// `Γ ⊢ T ≈ T' : l`: reduce both sides to WHNF, compare as normal.
    ///
    /// Reduction runs in two stages (extension,
    /// issues/simulate-conversion-cost.md): first without δ, and only if
    /// that leaves the two sides at different heads — or at the same
    /// defined head whose spines do not agree — with δ. A type reaches a
    /// definition only through `El ν`, so the head test is one hop deeper
    /// here than in [`Conv::tm`].
    fn ty(&mut self, env: &Env<'v>, a: &D::TyC, b: &D::TyC, l: &Level) -> R {
        self.spend()?;
        if D::ty_eq_fast(a, b, &mut self.syntax_memo) {
            return Ok(());
        }
        self.descend()?;
        let out = (|| {
            let Some((x, y)) = D::closed_spellings(a, b) else {
                return self.ty_reduced(env, a, b, l);
            };
            let (x, y) = (Spelled::of(&x), Spelled::of(&y));
            if self.closed_known(env, x, y, l, false) {
                return Ok(());
            }
            let had = self.fuel;
            let walked = match (x.former(), y.former()) {
                (Some(fa), Some(fb)) => self.lockstep(&mut Under::new(env, true), fa, fb, false)?,
                _ => false,
            };
            if !walked {
                self.ty_reduced(env, a, b, l)?;
            }
            self.closed_learn(env, x, y, l, false, had);
            Ok(())
        })();
        self.depth -= 1;
        self.settle_at_top(out)
    }

    /// [`Conv::ty`] past its shortcuts: reduce both sides and compare.
    fn ty_reduced(&mut self, env: &Env<'v>, a: &D::TyC, b: &D::TyC, l: &Level) -> R {
        if let (Some((l1, e1, k1)), Some((l2, e2, k2))) =
            (D::vec_former(self, env, a), D::vec_former(self, env, b))
        {
            return self.vec_ty(env, &l1, &e1, &k1, &l2, &e2, &k2);
        }
        let mut wa = D::whnf_ty_opaque(self, env, a)?;
        let mut wb = D::whnf_ty_opaque(self, env, b)?;
        self.ty_w(env, &mut wa, &mut wb, l)
    }

    /// Two spellings under **one former**, compared on the syntax:
    /// `Ok(true)` when `a` and `b` are the same former ([`Former`]) and
    /// their components are convertible, `Ok(false)` when they are not the
    /// same former, in which case nothing was compared.
    ///
    /// The verdict is the one reducing both sides reaches. Each of these
    /// formers is weak head normal, a code's `El` decodes to it in one step
    /// with the `El`s of the code's components as its own, and
    /// [`Conv::ty_nf`] compares exactly those components, in the scopes
    /// used here; a refused component refuses the pair, as it does there.
    /// What is skipped is the domain's copy of each node. Two large
    /// spellings of one type that differ in a few places (a definition
    /// named on one side and written out on the other) cost a walk of the
    /// syntax and the domain's work at those places, not an evaluation,
    /// allocation and view of every node of both.
    fn lockstep(&mut self, under: &mut Under<'_, 'v>, a: Former<'_>, b: Former<'_>, codes: bool) -> R<bool> {
        match (a, b) {
            (Former::Nat, Former::Nat) => {}
            (Former::Univ(x), Former::Univ(y))
            | (Former::Unit(x), Former::Unit(y))
            | (Former::Empty(x), Former::Empty(y))
            | (Former::SEmpty(x), Former::SEmpty(y)) => self.lev_eq(x, y)?,
            (Former::Squash(l1, t1), Former::Squash(l2, t2)) => {
                self.lev_eq(l1, l2)?;
                self.ty_spelled(under, t1, t2, l1, codes)?;
            }
            (Former::Binder(k1, dl1, cl1, s1, t1), Former::Binder(k2, dl2, cl2, s2, t2)) if k1 == k2 => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.ty_spelled(under, s1, s2, dl1, codes)?;
                under.push(s1.to_type(), dl1);
                let below = self.ty_spelled(under, t1, t2, cl1, codes);
                under.pop();
                below?;
            }
            (Former::Sum(dl1, cl1, s1, t1), Former::Sum(dl2, cl2, s2, t2)) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.ty_spelled(under, s1, s2, dl1, codes)?;
                self.ty_spelled(under, t1, t2, cl1, codes)?;
            }
            (
                Former::Eq { strict: k1, level: l1, ty: s1, lhs: t1, rhs: u1 },
                Former::Eq { strict: k2, level: l2, ty: s2, lhs: t2, rhs: u2 },
            ) if k1 == k2 => {
                self.lev_eq(l1, l2)?;
                self.ty_spelled(under, s1, s2, l1, codes)?;
                self.tm_spelled(under, t1, t2, s1, l1)?;
                self.tm_spelled(under, u1, u2, s1, l1)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// [`Conv::ty`] for a component [`Conv::lockstep`] reached, or with
    /// `codes` [`Conv::tm_at_univ`] for the two codes under the `El`s: the
    /// same fuel and depth, the same reflexivity test, and the domain only
    /// for a pair that is not one former.
    fn ty_spelled(
        &mut self,
        under: &mut Under<'_, 'v>,
        a: Spelled<'_>,
        b: Spelled<'_>,
        l: &Level,
        codes: bool,
    ) -> R {
        self.spend()?;
        if a.same(b) {
            return Ok(());
        }
        // A code is a term, and a term met too deep is queued, not
        // descended into ([`Conv::deferred`]): `Conv::tm` does that.
        if codes && self.deferred.should_defer(self.depth) {
            return self.codes_reduced(under, a, b, l);
        }
        self.descend()?;
        let out = (|| {
            if let (Some(fa), Some(fb)) = (a.former(), b.former())
                && self.lockstep(under, fa, fb, codes)?
            {
                return Ok(());
            }
            // The walk hands this pair to the domain. Under no binder it
            // is closed if what the walk started from was.
            let closed = (under.closed && under.binders.is_empty()) || (a.closed() && b.closed());
            if closed && self.closed_known(under.base, a, b, l, codes) {
                return Ok(());
            }
            let had = self.fuel;
            if codes {
                self.codes_reduced(under, a, b, l)?;
            } else {
                let env = under.env();
                let (x, y) = (D::embed_ty(env, a.to_type()), D::embed_ty(env, b.to_type()));
                self.ty_reduced(env, &x, &y, l)?;
            }
            if closed {
                self.closed_learn(under.base, a, b, l, codes, had);
            }
            Ok(())
        })();
        self.depth -= 1;
        self.settle_at_top(out)
    }

    /// The two codes under a pair of `El` spellings, compared by the domain
    /// at their universe. (`El` is not injective: a vector's code at a
    /// canonical length and the code of its `Σ` chain decode to one type.
    /// So two codes are never compared through their decodings.)
    fn codes_reduced(&mut self, under: &mut Under<'_, 'v>, a: Spelled<'_>, b: Spelled<'_>, l: &Level) -> R {
        let (Spelled::El(_, x), Spelled::El(_, y)) = (a, b) else {
            // A code's components are codes ([`Former::of_code`]).
            return Err(NC);
        };
        let env = under.env();
        let univ = D::univ(env, l);
        self.tm(env, &D::embed_tm(env, Rc::clone(x)), &D::embed_tm(env, Rc::clone(y)), &univ, &Level::succ(l.clone()))
    }

    /// [`Conv::tm`] for the endpoints of an equality [`Conv::lockstep`]
    /// reached: equal syntax is one term, and anything else is the domain's.
    fn tm_spelled(
        &mut self,
        under: &mut Under<'_, 'v>,
        a: &Rc<Term>,
        b: &Rc<Term>,
        ty: Spelled<'_>,
        l: &Level,
    ) -> R {
        if Rc::ptr_eq(a, b) || a == b {
            return self.spend();
        }
        let env = under.env();
        let ty = D::embed_ty(env, ty.to_type());
        self.tm(env, &D::embed_tm(env, Rc::clone(a)), &D::embed_tm(env, Rc::clone(b)), &ty, l)
    }

    /// `Γ ⊢ Vec^l(T; k) ≈ Vec^l'(T'; k')` decided on the spelling, before
    /// either side reduces (extension; docs/kernel/wf-former-design.md §5).
    ///
    /// The verdict is the one the reductions give, reached without them.
    /// A vector at a canonical length *is* its right-nested `Σ` encoding,
    /// `Unit` at zero; so two vectors are convertible exactly when their
    /// lengths are and — unless that length is zero, where both are `Unit`
    /// whatever the element — their element types are. A canonical length
    /// against a neutral one never converts, and the encodings would not
    /// have either (`Σ` against a stuck `Vec`); two neutral lengths reach
    /// the same structural rule `ty_nf` applies to the neutral views. So no
    /// case falls through: the rule is total on two vector spellings, and
    /// nothing is retried on failure.
    ///
    /// What it saves is the shape: through the encodings the element type
    /// is compared once per `Σ` level, so a nested-pair literal of `n`
    /// elements — every level of which is annotated `Vec(T; k)` against the
    /// expected `Vec(T; k)` — costs `n²/2` element comparisons
    /// (`issues/elf-mutation-test-shape.md`); here it costs `n`.
    fn vec_ty(
        &mut self,
        env: &Env<'v>,
        l1: &Level,
        e1: &D::TyC,
        k1: &D::TmC,
        l2: &Level,
        e2: &D::TyC,
        k2: &D::TmC,
    ) -> R {
        self.lev_eq(l1, l2)?;
        self.tm_at_nat(env, k1, k2)?;
        let w = D::whnf_tm(self, env, k1)?;
        if matches!(D::view_tm(self, env, &w), TmView::Zero) {
            return Ok(());
        }
        self.ty(env, e1, e2, l1)
    }

    /// Advance a copy of `w` one defined head at a time, at most
    /// [`MEET_STEPS`], until its head is one the other side was advanced
    /// past (`passed`), and meet the two spines there. `w_is_b` says which
    /// side of the comparison `w` is. On no meet the caller unfolds `w`
    /// itself, in one transparent run: the copy's single steps
    /// are a look-ahead, never the result.
    fn meet_on_the_way(&mut self, env: &Env<'v>, w: &D::Tm, passed: &mut Passed<D::Tm>, w_is_b: bool) -> R<bool> {
        let mut w = w.clone();
        for _ in 0..MEET_STEPS {
            if passed.is_empty() {
                return Ok(false);
            }
            let Some(h) = D::delta_head(self, env, &w) else { return Ok(false) };
            if let Some(spine) = passed.take(h) {
                let met = if w_is_b {
                    self.delta_lazy(|c| c.tm_nee(env, &spine, &w).map(drop))?
                } else {
                    self.delta_lazy(|c| c.tm_nee(env, &w, &spine).map(drop))?
                };
                if met.is_some() {
                    return Ok(true);
                }
            }
            w = D::delta_tm_ahead(self, env, &w)?;
        }
        Ok(false)
    }

    /// Unfold a term's defined heads until none remains
    /// ([`Dom::delta_whnf_tm`]).
    fn delta_to_head_tm(&mut self, env: &Env<'v>, w: D::Tm) -> R<D::Tm> {
        if D::delta_head(self, env, &w).is_none() {
            return Ok(w);
        }
        D::delta_whnf_tm(self, env, w)
    }

    /// Unfold a δ-stuck **neutral** type until its head is a former or a
    /// spine no definition can advance — the type a comparison is *directed
    /// by* (the η arms, the neutral-application rule's Π) must expose its
    /// former, and one unfolding is not always enough: an alias of an alias,
    /// or an `El` of a code that a definition computes, stays neutral after
    /// one `delta_ty`. A former view (`Vec`, `Fin`, …) is left alone even
    /// when a *component* is δ-stuck: the view is already decisive there and
    /// forcing a length nobody reads would only spend fuel.
    fn delta_to_head_ty(&mut self, env: &Env<'v>, mut w: D::Ty) -> R<D::Ty> {
        if self.has_defs {
            while D::view_ty(self, env, &w).is_neutral()
                && D::delta_head_ty(self, env, &w).is_some()
            {
                w = D::delta_ty(self, env, &w)?;
            }
        }
        Ok(w)
    }

    /// [`Conv::ty`] at the **root** of a conversion, where the two sides are
    /// raw syntax the caller lends us rather than sub-structures of a form
    /// already in the domain (see [`Dom::whnf_ty_root`]).
    ///
    /// Equal roots settle by **syntactic reflexivity**, not only object
    /// identity: α-equality is `==` under de Bruijn, `==`-equal level
    /// annotations are trivially `equiv`, and the typing seam's
    /// expected-vs-inferred query overwhelmingly hands this function two
    /// separately built copies of one type — on large canonical values the
    /// structural walk costs orders of magnitude more than `==`
    /// (issues/conversion-cost-at-large-values.md). A failed `==` stops at
    /// the first difference, so its cost is bounded by a prefix of the walk
    /// the comparison performs anyway. Same fuel policy as every
    /// reflexivity shortcut: the hit spends this node's one unit.
    fn ty_root(&mut self, env: &Env<'v>, a: &Type, b: &Type, l: &Level) -> R {
        self.spend()?;
        if std::ptr::eq(a, b) || a == b {
            return Ok(());
        }
        if D::SPELLED
            && let (Some(fa), Some(fb)) = (Former::of_type(a), Former::of_type(b))
            && self.lockstep(&mut Under::new(env, false), fa, fb, false)?
        {
            return Ok(());
        }
        let mut wa = D::whnf_ty_root(self, env, a)?;
        let mut wb = D::whnf_ty_root(self, env, b)?;
        self.ty_w(env, &mut wa, &mut wb, l)
    }

    /// The δ stage and the comparison, shared by the two entries above. The
    /// weak head forms are threaded by `&mut` and never by value: a `D::Ty`
    /// is a large enum at the syntax domain, and moving the two of them once
    /// more per node is a visible constant.
    #[inline]
    fn ty_w(&mut self, env: &Env<'v>, wa: &mut D::Ty, wb: &mut D::Ty, l: &Level) -> R {
        if self.has_defs {
            loop {
                let heads =
                    (D::delta_head_ty(self, env, wa), D::delta_head_ty(self, env, wb));
                if let (Some(u1), Some(u2)) = heads
                    && u1 == u2
                    && self.delta_lazy(|c| c.ty_nf(env, wa, wb, l))?.is_some()
                {
                    return Ok(());
                }
                match heads {
                    (None, None) => break,
                    // The other side has no defined head, so there is no
                    // head to meet at and this side unfolds until it has
                    // none either: the single steps the loop would take,
                    // as one transparent run (`Dom::delta_whnf_ty`), the
                    // way the term side's one-sided arms do. A closed
                    // verdict's type against its former (`b.IsTrue()`
                    // against `Unit`) is this arm; a step at a time would
                    // replay the pending spine of `b` at every unfolding
                    // (`issues/type-conversion-one-sided-delta-steps.md`).
                    (Some(_), None) => *wa = D::delta_whnf_ty(self, env, wa)?,
                    (None, Some(_)) => *wb = D::delta_whnf_ty(self, env, wb)?,
                    (Some(u1), Some(u2)) if u1.newer_than(u2) => {
                        *wa = D::delta_ty(self, env, wa)?;
                    }
                    (Some(_), Some(_)) => {
                        *wb = D::delta_ty(self, env, wb)?;
                    }
                }
            }
        }
        self.ty_nf(env, wa, wb, l)
    }

    /// `Γ ⊢ W ≈ W' : l` for weak head normal types.
    fn ty_nf(&mut self, env: &Env<'v>, a: &D::Ty, b: &D::Ty, _l: &Level) -> R {
        let va = D::view_ty(self, env, a);
        let vb = D::view_ty(self, env, b);
        match (&va, &vb) {
            (TyView::Nat, TyView::Nat) => Ok(()),
            (TyView::Ty(x), TyView::Ty(y)) => self.lev_eq(x, y),
            (
                TyView::Pi { dom_level: dl1, cod_level: cl1, dom: s1, cod: t1 },
                TyView::Pi { dom_level: dl2, cod_level: cl2, dom: s2, cod: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.ty(env, s1, s2, dl1)?;
                let e = D::push_entry(env, s1, dl1);
                self.ty(&e, t1, t2, cl1)
            }
            // Id congruence (extension beyond ch. 04; kernel-v1-extensions).
            (
                TyView::Id { level: l1, ty: s1, lhs: t1, rhs: u1 },
                TyView::Id { level: l2, ty: s2, lhs: t2, rhs: u2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.ty(env, s1, s2, l1)?;
                self.tm(env, t1, t2, s1, l1)?;
                self.tm(env, u1, u2, s1, l1)
            }
            // sEq congruence (extension; docs/kernel/sprop-design.md §2.1) — Id's
            // arm verbatim. The *endpoints* are compared as ordinary terms;
            // only proofs (terms *at* sEq type) are irrelevant.
            (
                TyView::SEq { level: l1, ty: s1, lhs: t1, rhs: u1 },
                TyView::SEq { level: l2, ty: s2, lhs: t2, rhs: u2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.ty(env, s1, s2, l1)?;
                self.tm(env, t1, t2, s1, l1)?;
                self.tm(env, u1, u2, s1, l1)
            }
            (
                TyView::Squash { level: l1, ty: t1 },
                TyView::Squash { level: l2, ty: t2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.ty(env, t1, t2, l1)
            }
            // Σ congruence (extension; mirrors Π).
            (
                TyView::Sigma { fst_level: dl1, snd_level: cl1, fst: s1, snd: t1 },
                TyView::Sigma { fst_level: dl2, snd_level: cl2, fst: s2, snd: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.ty(env, s1, s2, dl1)?;
                let e = D::push_entry(env, s1, dl1);
                self.ty(&e, t1, t2, cl1)
            }
            // Unit^l / Empty^l / sEmpty^l congruence (extension): the formers
            // are level-indexed, so the levels must agree — up to `≈`, not
            // `==`.
            (TyView::Unit { level: l1 }, TyView::Unit { level: l2 })
            | (TyView::Empty { level: l1 }, TyView::Empty { level: l2 })
            | (TyView::SEmpty { level: l1 }, TyView::SEmpty { level: l2 }) => {
                self.lev_eq(l1, l2)
            }
            // Sum congruence (extension; non-dependent, so no binder push).
            (
                TyView::Sum { lhs_level: dl1, rhs_level: cl1, lhs: s1, rhs: t1 },
                TyView::Sum { lhs_level: dl2, rhs_level: cl2, lhs: s2, rhs: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.ty(env, s1, s2, dl1)?;
                self.ty(env, t1, t2, cl1)
            }
            // Vec/Fin congruence (extension): reached only at a *neutral*
            // length — a canonical one reduces away before `ty_nf` — so this
            // is the neutral-type comparison, structural in element and
            // length (docs/kernel/wf-former-design.md §5). Two sides both *spelled*
            // `Vec` are decided before reduction by [`Conv::vec_ty`]; this
            // arm is what remains when one side reached `Vec` by unfolding.
            (
                TyView::Vec { level: l1, elem: e1, len: k1 },
                TyView::Vec { level: l2, elem: e2, len: k2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.ty(env, e1, e2, l1)?;
                self.tm_at_nat(env, k1, k2)
            }
            (TyView::Fin { len: k1 }, TyView::Fin { len: k2 }) => {
                self.tm_at_nat(env, k1, k2)
            }
            // DVec congruence (extension; docs/kernel/iwf-former-design.md §5): as
            // `Vec`'s, reached only at a neutral length, with the family
            // compared under one binder, `i : Fin k` at the left length.
            (
                TyView::DVec { level: l1, len: k1, fam: f1 },
                TyView::DVec { level: l2, len: k2, fam: f2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_nat(env, k1, k2)?;
                let fin = D::fin(self, env, k1)?;
                let e_i = D::push_entry(env, &fin, &Level::Zero);
                self.ty(&e_i, f1, f2, l1)
            }
            // Wf congruence (extension): the arity is a Nat term under the
            // shape binder, so it is compared as a term in (Γ, x : S).
            (
                TyView::Wf { level: l1, shape: s1, arity: n1 },
                TyView::Wf { level: l2, shape: s2, arity: n2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.ty(env, s1, s2, l1)?;
                let e_x = D::push_entry(env, s1, l1);
                self.tm_at_nat(&e_x, n1, n2)
            }
            // IWf congruence (extension; docs/kernel/iwf-former-design.md §5):
            // structural, every component, index included, with levels equal.
            // The components under the shape's binder are compared in
            // (Γ, x : S), the child index in (Γ, x : S, i : Fin n).
            (
                TyView::IWf {
                    level: l1,
                    idx_level: li1,
                    idx: x1,
                    shape: s1,
                    arity: n1,
                    out: o1,
                    child: c1,
                    index: m1,
                },
                TyView::IWf {
                    level: l2,
                    idx_level: li2,
                    idx: x2,
                    shape: s2,
                    arity: n2,
                    out: o2,
                    child: c2,
                    index: m2,
                },
            ) => {
                self.lev_eq(l1, l2)?;
                self.lev_eq(li1, li2)?;
                self.ty(env, x1, x2, li1)?;
                self.ty(env, s1, s2, l1)?;
                let e_x = D::push_entry(env, s1, l1);
                self.tm_at_nat(&e_x, n1, n2)?;
                self.tm(&e_x, o1, o2, &D::weaken_ty(env, x1, 1), li1)?;
                let fin = D::fin(self, &e_x, n1)?;
                let e_xi = D::push_entry(&e_x, &fin, &Level::Zero);
                self.tm(&e_xi, c1, c2, &D::weaken_ty(env, x1, 2), li1)?;
                self.tm(env, m1, m2, x1, li1)
            }
            // M congruence (extension; docs/kernel/kernel-coinduction-design.md
            // §2.1): structural, as IWf's, every component and the index,
            // with levels equal. Shapes in (Γ, i : I), positions in
            // (Γ, i, s : S), the child index in (Γ, i, s, p : P) at `I`.
            (TyView::M { sig: g1, index: m1 }, TyView::M { sig: g2, index: m2 }) => {
                self.lev_eq(g1.level, g2.level)?;
                self.lev_eq(g1.pos_level, g2.pos_level)?;
                self.lev_eq(g1.idx_level, g2.idx_level)?;
                self.ty(env, &g1.idx, &g2.idx, g1.idx_level)?;
                let e_i = D::push_entry(env, &g1.idx, g1.idx_level);
                self.ty(&e_i, &g1.shape, &g2.shape, g1.level)?;
                let e_is = D::push_entry(&e_i, &g1.shape, g1.level);
                self.ty(&e_is, &g1.pos, &g2.pos, g1.pos_level)?;
                let e_isp = D::push_entry(&e_is, &g1.pos, g1.pos_level);
                self.tm(&e_isp, &g1.next, &g2.next, &D::weaken_ty(env, &g1.idx, 3), g1.idx_level)?;
                self.tm(env, m1, m2, &g1.idx, g1.idx_level)
            }
            // W congruence (extension; mirrors Π/Σ).
            (
                TyView::W { shape_level: dl1, pos_level: cl1, shape: s1, pos: t1 },
                TyView::W { shape_level: dl2, pos_level: cl2, shape: s2, pos: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.ty(env, s1, s2, dl1)?;
                let e = D::push_entry(env, s1, dl1);
                self.ty(&e, t1, t2, cl1)
            }
            // -- layer-m type formers: mismatch outside layer m -------------
            (
                TyView::UPi { num_vars: n1, level: v1, body: b1 },
                TyView::UPi { num_vars: n2, level: v2, body: b2 },
            ) => {
                if env.layer != Layer::Meta || n1 != n2 {
                    return Err(NC);
                }
                self.lev_eq(v1, v2)?;
                let e = env.push_univs(*n1);
                // The bodies are *under* the pushed ℓ⃗; at the value domain
                // their captured environments are not, and have to be
                // weakened to match (design §3.1).
                let x = D::under_tele_ty(self, &e, b1, *n1, 0)?;
                let y = D::under_tele_ty(self, &e, b2, *n1, 0)?;
                self.ty(&e, &x, &y, v1)
            }
            (
                TyView::CtxPi { level: v1, body: b1 },
                TyView::CtxPi { level: v2, body: b2 },
            ) => {
                if env.layer != Layer::Meta {
                    return Err(NC);
                }
                self.lev_eq(v1, v2)?;
                let e = env.push_global(GlobalBinding::Ctx);
                let x = D::under_tele_ty(self, &e, b1, 0, 1)?;
                let y = D::under_tele_ty(self, &e, b2, 0, 1)?;
                self.ty(&e, &x, &y, v1)
            }
            (
                TyView::TyPi { ctx: c1, arg_level: a1, body_level: bl1, body: b1 },
                TyView::TyPi { ctx: c2, arg_level: a2, body_level: bl2, body: b2 },
            ) => {
                if env.layer != Layer::Meta {
                    return Err(NC);
                }
                self.lev_eq(a1, a2)?;
                self.lev_eq(bl1, bl2)?;
                self.ctx(env, Layer::Prog, c1, c2)?;
                let e = env.push_global(GlobalBinding::Ty {
                    ctx: (*c1).clone(),
                    layer: Layer::Prog,
                    level: (*a1).clone(),
                });
                let x = D::under_tele_ty(self, &e, b1, 0, 1)?;
                let y = D::under_tele_ty(self, &e, b2, 0, 1)?;
                self.ty(&e, &x, &y, bl1)
            }
            (
                TyView::CodeTy { ctx: c1, level: v1 },
                TyView::CodeTy { ctx: c2, level: v2 },
            ) => {
                if env.layer != Layer::Meta {
                    return Err(NC);
                }
                self.lev_eq(v1, v2)?;
                self.ctx(env, Layer::Prog, c1, c2)
            }
            (
                TyView::CodeTm { ctx: c1, ty: t1, level: v1 },
                TyView::CodeTm { ctx: c2, ty: t2, level: v2 },
            ) => {
                if env.layer != Layer::Meta {
                    return Err(NC);
                }
                self.lev_eq(v1, v2)?;
                self.ctx(env, Layer::Prog, c1, c2)?;
                let e = env.in_ctx((*c1).clone(), Layer::Prog);
                let (x, y) =
                    (D::embed_ty(&e, Rc::clone(t1)), D::embed_ty(&e, Rc::clone(t2)));
                self.ty(&e, &x, &y, v1)
            }
            // -- neutrals ---------------------------------------------------
            (x, y) if x.is_neutral() && y.is_neutral() => self.ty_ne(env, a, b).map(drop),
            _ => Err(NC),
        }
    }

    /// `Γ ⊢ V ≈ V' : l` for neutral types; the level is *inferred*
    /// (left-biased) and returned.
    fn ty_ne(&mut self, env: &Env<'v>, a: &D::Ty, b: &D::Ty) -> R<Level> {
        self.spend()?;
        let va = D::view_ty(self, env, a);
        let vb = D::view_ty(self, env, b);
        match (&va, &vb) {
            (
                TyView::GlobalTy { var: u1, subst: d1 },
                TyView::GlobalTy { var: u2, subst: d2 },
            ) => {
                if u1 != u2 {
                    return Err(NC);
                }
                let Some(GlobalBinding::Ty { ctx, layer, level }) = lookup(&env.psi, *u1)
                else {
                    return Err(NC);
                };
                // i' ∈ {c, p} is forced by the binding form; i' ≤ i:
                if *layer > env.layer {
                    return Err(NC);
                }
                let level = level.clone();
                crate::stats::global_ref_rescopes(1);
                let sig = env.cache.sig(*u1, ctx, None);
                self.subst(env, d1, d2, &sig.ctx)?;
                Ok(level)
            }
            (
                TyView::El { level: l1, tm: n1 },
                TyView::El { level: l2, tm: n2 },
            ) => {
                self.lev_eq(l1, l2)?;
                // inferred `Ty l`: redundant, ignored
                self.tm_nee_c(env, n1, n2)?;
                Ok((*l1).clone())
            }
            _ => Err(NC),
        }
    }

    // -- contexts and local substitutions -----------------------------------

    /// `⊢_i Γ ≈ Δ`, pairwise on entries (left-biased prefixes). `layer` is
    /// explicit because several rules compare index contexts at layer p.
    fn ctx(&mut self, env: &Env<'v>, layer: Layer, a: &LocalCtx, b: &LocalCtx) -> R {
        self.spend()?;
        if a == b {
            return Ok(());
        }
        if a.base != b.base || a.entries.len() != b.entries.len() {
            return Err(NC);
        }
        // The left prefix, grown as we go — see `Tc::ctx_wf` on why this is
        // not `a.prefix(k)` per entry.
        let mut prefix = LocalCtx { base: a.base, entries: CtxEntries::empty() };
        for (ea, eb) in a.entries.iter().zip(&b.entries) {
            let e = env.in_ctx(prefix.clone(), layer);
            let (x, y) = (
                D::embed_ty(&e, Rc::clone(&ea.ty)),
                D::embed_ty(&e, Rc::clone(&eb.ty)),
            );
            self.ty(&e, &x, &y, &ea.level)?;
            self.lev_eq(&ea.level, &eb.level)?;
            prefix = prefix.extended(Rc::clone(&ea.ty), ea.level.clone());
        }
        Ok(())
    }

    /// `Γ ⊢ δ ≈ δ' : Δ`, pairwise on the step terms over identical tails.
    fn subst(&mut self, env: &Env<'v>, d1: &D::Subst, d2: &D::Subst, target: &LocalCtx) -> R {
        self.spend()?;
        if !D::subst_tails_agree(d1, d2)
            || D::subst_len(d1) != target.entries.len()
            || D::subst_len(d2) != target.entries.len()
        {
            return Err(NC);
        }
        for (k, e) in target.entries.iter().enumerate() {
            let ty = D::apply_subst_ty(self, env, d1, k, &e.ty)?;
            let (x, y) = (D::subst_term(env, d1, k), D::subst_term(env, d2, k));
            self.tm(env, &x, &y, &ty, &e.level)?;
        }
        Ok(())
    }

    // -- terms --------------------------------------------------------------

    /// `Γ ⊢ t ≈ t' : T @ l`: reduce the type and both terms to WHNF, then
    /// compare type-directed.
    fn tm(&mut self, env: &Env<'v>, a: &D::TmC, b: &D::TmC, ty: &D::TyC, l: &Level) -> R {
        self.spend()?;
        if D::tm_identity_fast(env, a, b, &mut self.syntax_memo) {
            return Ok(());
        }
        let key = D::tm_memo_key(env, a, b);
        if let Some(key) = &key {
            if let Some(verdict) = self.memo.get(key) {
                return if verdict { Ok(()) } else { Err(ConvError::NotConvertible) };
            }
        }
        if self.deferred.should_defer(self.depth) {
            return self.defer_tm(env, a, b, ty, l);
        }
        let pushed = self.deferred.epoch();
        self.descend()?;
        let result = (|| {
            let w = D::whnf_ty(self, env, ty)?;
            let wa = D::whnf_tm_opaque(self, env, a)?;
            let wb = D::whnf_tm_opaque(self, env, b)?;
            match self.tm_w(env, wa, wb, &w, l)? {
                TmProgress::Done => Ok(()),
                TmProgress::Nat(x, y) => self.tm_nat_tail(env, x, y),
            }
        })();
        self.depth -= 1;
        if let Some(key) = key {
            match &result {
                Ok(()) => self.memo_true(key, pushed),
                Err(ConvError::NotConvertible) => self.memo.refused(key),
                Err(ConvError::OutOfFuel) => {}
            }
        }
        self.settle_at_top(result)
    }

    /// [`Conv::tm`] at the **root**; see [`Conv::ty_root`].
    fn tm_root(&mut self, env: &Env<'v>, a: &Term, b: &Term, ty: &Type, l: &Level) -> R {
        self.spend()?;
        let w = D::whnf_ty_root(self, env, ty)?;
        let wa = D::whnf_tm_root(self, env, a)?;
        let wb = D::whnf_tm_root(self, env, b)?;
        match self.tm_w(env, wa, wb, &w, l)? {
            TmProgress::Done => Ok(()),
            TmProgress::Nat(x, y) => self.tm_nat_tail(env, x, y),
        }
    }

    /// The δ stage and the comparison, shared by the two entries above.
    #[inline]
    fn tm_w(&mut self, env: &Env<'v>, mut wa: D::Tm, mut wb: D::Tm, w: &D::Ty, l: &Level) -> R<TmProgress<D::TmC>> {
        // δ-lazy stage (extension; see [`Conv::ty`]): stop at a definition's
        // spine, and when both sides stop at the *same* one, try the spine
        // comparison before unfolding anything.
        if self.has_defs {
            // The spines each side stood at when the loop advanced it past
            // a newer head the other side did not have: where the other
            // side may still arrive (`Passed`). A body mentions only older
            // globals, but an argument may carry a newer one —
            // `meaning(rt, world)(x⃗)` against `f(x⃗)`, where `world` holds
            // `f`'s callee — and past that head a recursion at a closed
            // count unrolls on both sides into trees no meet below
            // shortcuts (`issues/conversion-meet-past-newer-head.md`).
            let mut passed_a = Passed::default();
            let mut passed_b = Passed::default();
            loop {
                let heads = (D::delta_head(self, env, &wa), D::delta_head(self, env, &wb));
                if let Some(u) = heads.0
                    && let Some(spine) = passed_b.take(u)
                    && self.delta_lazy(|c| c.tm_nee(env, &wa, &spine).map(drop))?.is_some()
                {
                    return Ok(TmProgress::Done);
                }
                if let Some(u) = heads.1
                    && let Some(spine) = passed_a.take(u)
                    && self.delta_lazy(|c| c.tm_nee(env, &spine, &wb).map(drop))?.is_some()
                {
                    return Ok(TmProgress::Done);
                }
                if let (Some(u1), Some(u2)) = heads
                    && u1 == u2
                    // A defined head is neutral even when its declared result
                    // is a positive type. Compare that neutral spine directly:
                    // routing through `tm_nf` would invoke type-directed η
                    // first (for example, projecting every field of a
                    // `BitVec`) and needlessly force the definition body.
                    && self.delta_lazy(|c| c.tm_nee(env, &wa, &wb).map(drop))?.is_some()
                {
                    return Ok(TmProgress::Done);
                }
                match heads {
                    (None, None) => break,
                    // The other side has no defined head, so no rendezvous
                    // at one is possible and this side unfolds until it
                    // has none either — the sequence of single steps the
                    // loop would otherwise take, done as one transparent
                    // reduction (`Dom::delta_whnf_tm`) so that a spine
                    // stuck on a glued scrutinee is not replayed per step.
                    //
                    // Unless the other side was advanced past heads this side
                    // may still arrive at (`Passed`): then this side first
                    // looks for one, a head at a time
                    // (`Conv::meet_on_the_way`).
                    //
                    // And unless the other side is a pair at a Σ (a record's
                    // constructor) whose first field is a projection of this
                    // very spine: then η compares its fields with this
                    // side's projections first, and they meet without
                    // unfolding it (`Conv::eta_before_unfolding`).
                    (Some(_), None) => {
                        if self.meet_on_the_way(env, &wa, &mut passed_b, false)? {
                            return Ok(TmProgress::Done);
                        }
                        if D::is_pair(&wb) && self.eta_before_unfolding(env, &wa, &wb, w, true)? {
                            return Ok(TmProgress::Done);
                        }
                        wa = self.delta_to_head_tm(env, wa)?;
                    }
                    (None, Some(_)) => {
                        if self.meet_on_the_way(env, &wb, &mut passed_a, true)? {
                            return Ok(TmProgress::Done);
                        }
                        if D::is_pair(&wa) && self.eta_before_unfolding(env, &wa, &wb, w, false)? {
                            return Ok(TmProgress::Done);
                        }
                        wb = self.delta_to_head_tm(env, wb)?;
                    }
                    // A body can mention only older globals
                    // (`GlobalVar::newer_than`). Advance only the newer side: if it
                    // is a transparent wrapper around the other head, the
                    // next loop iteration meets there instead of unfolding
                    // the other side past the rendezvous in lockstep.
                    (Some(u1), Some(u2)) if u1.newer_than(u2) => {
                        passed_a.push(u1, &wa);
                        wa = D::delta_tm(self, env, &wa)?;
                    }
                    // The same head on both sides, and the meet there just
                    // failed. Two reactions, keyed on what the head *is* to
                    // each side.
                    //
                    // Bare applications `f a⃗` and `f b⃗`: the failure says
                    // `a⃗ ≉ b⃗`, so this head is spent. Advancing one side a
                    // single step and re-comparing would re-evaluate the
                    // body it exposes on every round — with every closure
                    // beneath it fresh each time, so nothing below is ever
                    // shared or memoized, so two `ofNat(8, k)` at
                    // different `k` would exhaust the fuel. Nothing
                    // is lost by unfolding both sides to their δ-heads
                    // instead: a meet at a sub-term is still found by the
                    // ordinary lazy comparison of the canonical forms'
                    // components.
                    //
                    // Eliminations stuck on glued scrutinees, `E₁[f a⃗]` and
                    // `E₂[f b⃗]`: the shared head is only what the two
                    // scrutinees happen to compute with, and the failure
                    // may be `E₁`'s against `E₂`'s — `match class_of(x)`
                    // against `match cont_of(y)` share `bit7` — which says
                    // nothing about where the *terms* would meet. Normalizing
                    // both here throws that meet away and unrolls whatever
                    // the bodies hide: `utf8::decode` at a three-byte
                    // sequence against its own `decode_seq` went through
                    // `nat::Nat::leb(0x800, code)` at a stuck `code`, a 2048-deep
                    // closure chain on each side that no comparison can
                    // descend (`issues/utf8-decode-conversion-blowup.md`).
                    // So each side takes one δ-step and the loop looks for
                    // the next meet — the same lockstep the different-head
                    // arms take, with both sides moving because neither is
                    // the newer.
                    (Some(u1), Some(u2)) if u1 == u2 => {
                        if D::is_application_spine(&wa) && D::is_application_spine(&wb) {
                            wa = self.delta_to_head_tm(env, wa)?;
                            wb = self.delta_to_head_tm(env, wb)?;
                        } else {
                            wa = D::delta_tm(self, env, &wa)?;
                            wb = D::delta_tm(self, env, &wb)?;
                        }
                    }
                    (Some(_), Some(u2)) => {
                        passed_b.push(u2, &wb);
                        wb = D::delta_tm(self, env, &wb)?;
                    }
                }
            }
        }
        // A δ-stuck **type** unfolds before the comparison is directed by it
        // — the mirror of [`Conv::ty_w`]'s δ stage. Without it, `tm` whnfs
        // its type opaquely, so two canonical
        // values at `El (u^δ)` for a *defined* `u` would fall into the
        // neutral-type arm and compare as neutrals — `NotConvertible` for
        // any literal, even two identical ones. `El (D#tycode^δ)` in an
        // `Id`'s type component (family-code design §10, the component
        // respell) is checked by exactly this comparison. The same-head
        // fast path above is unaffected: it compares spines at the stuck
        // type, where both sides are neutral and `tm_nee` is the right
        // judge.
        if self.has_defs && D::delta_head_ty(self, env, w).is_some() {
            let w = D::delta_ty(self, env, w)?;
            let w = self.delta_to_head_ty(env, w)?;
            return self.tm_nf(env, &wa, &wb, &w, l);
        }
        self.tm_nf(env, &wa, &wb, w, l)
    }

    /// Σ-η between a pair and a δ-stuck term, tried before the stuck side
    /// is unfolded ([`Conv::tm_w`]'s headless-other-side arms). A wrapper
    /// `f(x) = let r = g(x, 4); Mutated(r.after, r.value)` against `g(x, 4)`
    /// meets field by field at `g(x, 4)`'s own spine, where unfolding `g`
    /// first ran a measured recursion at its literal out of fuel
    /// (issues/arithmetic-definition-opaque-at-open-arguments.md, item 3).
    ///
    /// Tried only where it is known to meet: the type's view is a Σ (a
    /// vector, a `Vec` view, keeps its own arm, so a machine word is never
    /// compared a component at a time here), and the pair's first field is
    /// stuck at the other side's defined head, directly or past newer heads
    /// (a record's projection function) — a projection of the very spine,
    /// as a wrapper's is. Field-by-field η against a stuck side
    /// in general can exhaust the budget where one unfolding would not (a
    /// laid record's stores against its accessor's function,
    /// `runtime_held_array_tests`), and exhaustion is not a verdict to fall
    /// back from. A strategy change with no semantic content: η is the rule
    /// the Σ arm applies anyway once the stuck side is unfolded, and a
    /// failed attempt falls through to that unfolding with
    /// [`Conv::delta_lazy`]'s guard semantics (fuel spent, not refunded),
    /// and so does one that exhausts its small allowance of the fuel
    /// ([`ETA_FUEL`]).
    fn eta_before_unfolding(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, w: &D::Ty, stuck_is_a: bool) -> R<bool> {
        let (stuck, pair) = if stuck_is_a { (a, b) } else { (b, a) };
        let Some(target) = D::delta_head(self, env, stuck) else { return Ok(false) };
        let unfolded;
        let w = if D::delta_head_ty(self, env, w).is_some() {
            let w = D::delta_ty(self, env, w)?;
            unfolded = self.delta_to_head_ty(env, w)?;
            &unfolded
        } else {
            w
        };
        if !self.projects_spine(env, pair, w, target, ETA_FIELD_DEPTH)? {
            return Ok(false);
        }
        // The attempt runs on a small allowance of the fuel, and running
        // out of it is no verdict: the allowance is charged and the stuck
        // side unfolds as it would have. Every rule stays total and
        // every verdict is η's or the unfolding's; what the slice bounds
        // is the cost of a guess that the fields meet (a laid record's
        // stores can share a spine with the accessor they are compared
        // with and still meet only after unfolding, `Sha256::close`).
        let vw = D::view_ty(self, env, w);
        let total = self.fuel;
        let slice = ETA_FUEL.min(total);
        self.fuel = slice;
        let tried = self.delta_lazy(|c| c.tm_nf_sigma(env, a, b, &vw).map(drop));
        self.fuel = total - (slice - self.fuel);
        match tried {
            Ok(met) => Ok(met.is_some()),
            Err(ConvError::OutOfFuel) if self.fuel > 0 => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// Whether a component of the pair `p : w`, down its right-nested Σ to
    /// `depth` levels (a record's encoding may lead with a proof-irrelevant
    /// component), is stuck at `target`, directly or past newer heads.
    fn projects_spine(&mut self, env: &Env<'v>, p: &D::Tm, w: &D::Ty, target: GlobalVar, depth: usize) -> R<bool> {
        let vw = D::view_ty(self, env, w);
        let TyView::Sigma { fst_level, snd_level, fst, snd } = &vw else {
            return Ok(false);
        };
        let (f, _) = D::eta_proj(self, env, true, p, p, fst_level, snd_level, fst, snd)?;
        if self.reaches_head(env, &f, target)? {
            return Ok(true);
        }
        let (s, _) = D::eta_proj(self, env, false, p, p, fst_level, snd_level, fst, snd)?;
        if depth == 0 {
            return Ok(false);
        }
        let ws = D::whnf_tm_opaque(self, env, &s)?;
        if !D::is_pair(&ws) {
            return self.reaches_head(env, &s, target);
        }
        let snd_ty = D::inst_ty(self, env, env, snd, &[f])?;
        let wty = D::whnf_ty(self, env, &snd_ty)?;
        self.projects_spine(env, &ws, &wty, target, depth - 1)
    }

    /// Whether `t` is stuck at `target`, or reaches it by single δ-steps
    /// through newer heads (a body mentions only older globals, so only a
    /// newer head can still arrive there), within [`MEET_STEPS`].
    fn reaches_head(&mut self, env: &Env<'v>, t: &D::TmC, target: GlobalVar) -> R<bool> {
        let mut t = D::whnf_tm_opaque(self, env, t)?;
        for _ in 0..MEET_STEPS {
            match D::delta_head(self, env, &t) {
                Some(h) if h == target => return Ok(true),
                Some(h) if h.newer_than(target) => t = D::delta_tm(self, env, &t)?,
                _ => return Ok(false),
            }
        }
        Ok(false)
    }

    /// `Γ ⊢ k ≈ k' : Nat @ 0` — the length/arity comparison the `Vec`, `Fin`
    /// and `Wf` families all make.
    fn tm_at_nat(&mut self, env: &Env<'v>, a: &D::TmC, b: &D::TmC) -> R {
        self.tm(env, a, b, &D::nat(env), &Level::Zero)
    }

    /// `Γ ⊢ s ≈ s' : Ty l @ l+1` — two type *encodings*.
    fn tm_at_univ(&mut self, env: &Env<'v>, a: &D::TmC, b: &D::TmC, l: &Level) -> R {
        if !self.deferred.should_defer(self.depth)
            && let Some((x, y)) = D::closed_codes(a, b)
        {
            let (x, y) = (Spelled::El(l, &x), Spelled::El(l, &y));
            if self.closed_known(env, x, y, l, true) {
                return Ok(());
            }
            let had = self.fuel;
            match (x.former(), y.former()) {
                (Some(fa), Some(fb)) if fa.same_former(&fb) => {
                    self.ty_spelled(&mut Under::new(env, true), x, y, l, true)?
                }
                _ => {
                    let univ = D::univ(env, l);
                    self.tm(env, a, b, &univ, &Level::succ(l.clone()))?
                }
            }
            self.closed_learn(env, x, y, l, true, had);
            return Ok(());
        }
        let univ = D::univ(env, l);
        self.tm(env, a, b, &univ, &Level::succ(l.clone()))
    }

    /// Is this pair of closed spellings already known convertible in
    /// `env`'s Ψ ([`ClosedPairs`] L1, or cross-gate [`SharedClosedPairs`] L2)?
    fn closed_known(&self, env: &Env<'v>, a: Spelled<'_>, b: Spelled<'_>, l: &Level, codes: bool) -> bool {
        if self.rejudging || !env.cache.belongs_to(&env.psi) {
            return false;
        }
        let key = ClosedKey::new(env, a, b, l, codes);
        let known = {
            let closed = env.cache.closed.borrow();
            closed.serves(&env.psi) && closed.pairs.contains_key(&key)
        };
        let known = if known {
            true
        } else if env.psi.shared_closed.lookup(&env.psi, env.layer, a, b, l, codes) {
            let mut closed = env.cache.closed.borrow_mut();
            if closed.serves(&env.psi) && closed.pairs.len() < CLOSED_PAIRS_CAP {
                closed.pairs.insert(key, (a.kept(), b.kept()));
            }
            true
        } else {
            false
        };
        #[cfg(debug_assertions)]
        if known && crate::checks::verify_this_skip() {
            // Judge the pair again without the table. Exhaustion is not a
            // verdict: the first judgment had the table's help below it.
            let again = crate::checks::rederive(crate::checks::Claim::Kept, || {
                let mut cv = Conv::<D>::new(crate::typing::DEFAULT_FUEL, &env.psi);
                cv.rejudging = true;
                cv.depth = self.depth;
                cv.closed_again(env, a, b, l, codes)
            });
            assert!(
                !matches!(again, Err(ConvError::NotConvertible)),
                "the closed-pair table kept a pair that converting again rejects \
                 (term output suppressed: see CLAUDE.md)"
            );
        }
        known
    }

    /// The judgment a [`ClosedPairs`] entry records, made by the domain.
    #[cfg(debug_assertions)]
    fn closed_again(&mut self, env: &Env<'v>, a: Spelled<'_>, b: Spelled<'_>, l: &Level, codes: bool) -> R {
        match (a, b, codes) {
            (Spelled::El(_, x), Spelled::El(_, y), true) => {
                let (x, y) = (D::embed_tm(env, Rc::clone(x)), D::embed_tm(env, Rc::clone(y)));
                let univ = D::univ(env, l);
                self.tm(env, &x, &y, &univ, &Level::succ(l.clone()))
            }
            (_, _, true) => Err(NC),
            (_, _, false) => {
                let (x, y) = (D::embed_ty(env, a.to_type()), D::embed_ty(env, b.to_type()));
                self.ty_reduced(env, &x, &y, l)
            }
        }
    }

    /// Keep a pair of closed spellings just found convertible, when judging
    /// it took the budget from `had` down by enough to be worth keeping
    /// ([`CLOSED_PAIR_WORTH`]), and unless the verdict still waits on a
    /// queued premise ([`Conv::deferred`]) or may stand on a provisional
    /// one ([`VerdictMemo`]).
    fn closed_learn(&mut self, env: &Env<'v>, a: Spelled<'_>, b: Spelled<'_>, l: &Level, codes: bool, had: u64) {
        if had - self.fuel < CLOSED_PAIR_WORTH {
            return;
        }
        if self.rejudging
            || !self.deferred.is_empty()
            || self.memo.has_provisional()
            || !env.cache.belongs_to(&env.psi)
        {
            return;
        }
        let had_side_effects = crate::unseal::count() != self.unseals_at_start
            || crate::withheld::count() != self.withheld_at_start;
        let can_share = {
            let mut closed = env.cache.closed.borrow_mut();
            if !closed.serves(&env.psi) {
                return;
            }
            if had_side_effects {
                closed.has_recorded_side_effects = true;
            }
            if closed.pairs.len() < CLOSED_PAIRS_CAP {
                closed.pairs.insert(ClosedKey::new(env, a, b, l, codes), (a.kept(), b.kept()));
            }
            !closed.has_recorded_side_effects
        };
        if can_share && a.const_only() && b.const_only() {
            env.psi.shared_closed.insert(&env.psi, env.layer, a, b, l, codes);
        }
    }

    /// `Γ, x : El^l s` — the binder every dependent encoding pushes.
    fn push_el(&mut self, env: &Env<'v>, l: &Level, s: &D::TmC) -> R<Env<'v>> {
        let el = D::el(self, env, l, s)?;
        Ok(D::push_entry(env, &el, l))
    }

    /// Consume Nat-prefix continuations without one native frame per
    /// predecessor. Each iteration is the ordinary `tm` entry (fuel,
    /// identity, memo, WHNF), followed by the ordinary δ-lazy/type-directed
    /// comparison. The loop holds one depth slot, including when
    /// entered from `tm_root`, which holds none of its own.
    ///
    /// Every cancelled prefix has exactly its residual comparison's verdict.
    /// Keep its memo key until that verdict exists; exhaustion is never a
    /// verdict and must not poison any of the pending keys.
    fn tm_nat_tail(&mut self, env: &Env<'v>, mut a: D::TmC, mut b: D::TmC) -> R {
        let mut entered = false;
        let mut pending = Vec::new();
        let pushed = self.deferred.epoch();
        let result = (|| {
            loop {
                self.spend()?;
                if D::tm_identity_fast(env, &a, &b, &mut self.syntax_memo) {
                    return Ok(());
                }
                let key = D::tm_memo_key(env, &a, &b);
                if let Some(key) = &key {
                    if let Some(verdict) = self.memo.get(key) {
                        return if verdict { Ok(()) } else { Err(NC) };
                    }
                }
                // Something earlier in this context was queued: the
                // residual comparison waits its turn behind it.
                if self.deferred.past_floor() {
                    let ty = D::nat(env);
                    return self.defer_tm(env, &a, &b, &ty, &Level::Zero);
                }
                if !entered {
                    self.descend()?;
                    entered = true;
                }
                if let Some(key) = key {
                    pending.push(key);
                }
                let ty = D::nat(env);
                let w = D::whnf_ty(self, env, &ty)?;
                let wa = D::whnf_tm_opaque(self, env, &a)?;
                let wb = D::whnf_tm_opaque(self, env, &b)?;
                match self.tm_w(env, wa, wb, &w, &Level::Zero)? {
                    TmProgress::Done => return Ok(()),
                    TmProgress::Nat(x, y) => {
                        a = x;
                        b = y;
                    }
                }
            }
        })();
        if entered {
            self.depth -= 1;
        }
        let verdict = match &result {
            // Not yet a verdict while premises it queued are unjudged
            // ([`Conv::deferred`]).
            Ok(()) => Some(true),
            Err(ConvError::NotConvertible) => Some(false),
            Err(ConvError::OutOfFuel) => None,
        };
        if let Some(verdict) = verdict {
            for key in pending {
                if verdict {
                    self.memo_true(key, pushed);
                } else {
                    self.memo.refused(key);
                }
            }
        }
        self.settle_at_top(result)
    }

    /// `Γ ⊢ w ≈ w' : W @ l` for weak head normal terms at a WHNF type,
    /// directed by the type. Nat congruence returns a tail continuation;
    /// all other rules complete their own recursive comparisons here.
    fn tm_nf(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, w: &D::Ty, _l: &Level) -> R<TmProgress<D::TmC>> {
        let vw = D::view_ty(self, env, w);
        let result = match &vw {
            // η: Γ, x : S ⊢ app(w↑; l,l'; x:S↑.T↑; x) ≈ app(w'↑; …; x) : T
            TyView::Pi { .. } => self.tm_nf_pi(env, a, b, &vw),
            // η: L, ℓ⃗ ⊢ w↑ $ ℓ⃗ ≈ w'↑ $ ℓ⃗ : T
            TyView::UPi { .. } => self.tm_nf_u_pi(env, a, b, &vw),
            // η: Ψ, g : Ctx ⊢ w↑ @ g ≈ w'↑ @ g : T
            TyView::CtxPi { .. } => self.tm_nf_ctx_pi(env, a, b, &vw),
            // η: Ψ, U : Typ_p(Δ, l) ⊢ w↑ @ U^{id_Δ} ≈ w'↑ @ U^{id_Δ} : T
            TyView::TyPi { .. } => self.tm_nf_ty_pi(env, a, b, &vw),
            // Code compares syntactically, modulo level equivalence
            // ([`code_eq`]). Neutrals still compare structurally.
            TyView::CodeTy { .. } => self.tm_nf_code_ty(env, a, b, &vw),
            TyView::CodeTm { .. } => self.tm_nf_code_tm(env, a, b, &vw),
            TyView::Nat => return self.tm_nf_nat(env, a, b, &vw),
            TyView::Ty(..) => self.tm_nf_ty(env, a, b, &vw),
            // Id (extension): refl congruence on the point; else neutral.
            // The refl annotations are forced by well-typedness at this Id
            // type, so only the point is compared.
            TyView::Id { .. } => self.tm_nf_id(env, a, b, &vw),
            // Σ η (extension): surjective pairing — type-directed like the Π
            // η arm, so it fires on literal pairs, neutrals, or mixtures.
            // Compare `fst a ≈ fst b : S` and `snd a ≈ snd b : T[fst a/x]`.
            TyView::Sigma { .. } => return self.tm_nf_sigma(env, a, b, &vw),
            // Unit η (extension): proof irrelevance — every term of Unit type
            // is convertible to ⟨⟩, hence to each other. Type-directed like Σ
            // η, so it fires on ⟨⟩, neutrals, or mixtures without inspecting
            // either side.
            TyView::Unit { .. } => Ok(()),
            // sEq irrelevance (extension; docs/kernel/sprop-design.md §5.2): the
            // Unit pattern generalized — any two proofs of a strict equality
            // are definitionally equal, which makes UIP at sEq definitional
            // (`p ≡ srefl`) rather than a theorem.
            // Both of Unit's ch. 07 §4 consequences apply verbatim:
            // presupposition holds by assumption on the caller, and the arm
            // must sit here in `tm_nf`, ahead of any structural fallback.
            TyView::SEq { .. } => Ok(()),
            // sEmpty irrelevance (extension; docs/kernel/sprop-design.md §2.2):
            // any two absurdity proofs are convertible — vacuously sound,
            // the type is uninhabited in consistent contexts.
            TyView::SEmpty { .. } => Ok(()),
            // Propositional truncation is definitionally proof-irrelevant,
            // while evaluation above still forces both sides to WHNF.
            TyView::Squash { .. } => Ok(()),
            // Empty η (extension; docs/kernel/metatheory-ch07-extensions.md §28):
            // proof irrelevance, as at sEmpty — any two terms of an Empty type
            // are convertible. Only neutrals can appear (no canonical
            // inhabitants), and they exist only under a false hypothesis.
            // Dispatched on the type's whnf, so `Fin(0)` and `El «Empty»`
            // reach it too. Not the initial-object η (`t ≡ elim_Empty(x)`
            // under `x : Empty`), which would make conversion decide
            // whether the context is inconsistent.
            TyView::Empty { .. } => Ok(()),
            // Sum (extension): a positive type — the two constructors match
            // like `Zero`/`Succ` at `Nat`. The annotations on inl/inr are
            // forced by well-typedness at this sum type, so only the injected
            // value is compared; a tag mismatch is `NotConvertible`; neutrals
            // (a stuck `case`, a variable) fall through to structural
            // comparison.
            TyView::Sum { .. } => self.tm_nf_sum(env, a, b, &vw),
            // W (extension): a positive type — `sup` matches like the sum
            // constructors. The annotations on sup are forced by
            // well-typedness at this W type, so only the label and the
            // subtree function are compared (the latter at the left label's
            // instantiated Π type, left-biased); neutrals (a stuck elim_W, a
            // variable) fall through to structural comparison.
            TyView::W { .. } => self.tm_nf_w(env, a, b, w, &vw),
            // Wf (extension): positive, like W — but the children compare at
            // a `Vec`, so the comparison descends through `Σ`-η and bottoms
            // out in `Unit`'s proof irrelevance. That is the whole reason
            // this former exists (docs/kernel/wf-former-design.md §5): no funext is
            // reachable from here, because there is no function to compare.
            TyView::Wf { .. } => self.tm_nf_wf(env, a, b, w, &vw),
            // IWf (extension; docs/kernel/iwf-former-design.md §5): positive, like
            // Wf, and `sup_i` stores nothing but its shape and its children —
            // the constructor is at its output index — so two of them are
            // equal exactly when their visible data is: the shapes, then the
            // children at the left shape's `DVec`, which reduces to Σ/Unit and
            // takes their η. No irrelevance arm is involved. The annotations
            // are forced by the type, as `sup_f`'s (heather-coq `actmnf_supi`).
            TyView::IWf { .. } => self.tm_nf_i_wf(env, a, b, w, &vw),
            // M (extension; docs/kernel/kernel-coinduction-design.md §2.1): no η.
            // Two `corec`s compare by their coalgebras: the carrier's level,
            // the carrier in (Γ, i : I), the step in (Γ, i, x : X) at the
            // left one's step type, and the seed at `X[j]` — in that order,
            // since the step's type depends on the carrier. The signature
            // and the index are forced by the type (heather-coq
            // `ELIM_CONGRUENCE.md`), so the type's own are used and the
            // corecs' are not compared. A
            // `corec` against anything else is not convertible, as `sup`
            // against a neutral is at W: no rule unfolds a `corec` outside
            // an `out`, so two descriptions of one tree stay distinct.
            TyView::M { .. } => self.tm_nf_m(env, a, b, &vw),
            // Neutral type: only neutral terms inhabit it. `Vec`/`Fin` reach
            // here only at a neutral length (a canonical one reduces to
            // Σ/Unit resp. Sum/Empty first, and those arms then supply the
            // η) — so they behave exactly like the other neutral types.
            TyView::El { .. }
            | TyView::GlobalTy { .. }
            | TyView::Vec { .. }
            | TyView::Fin { .. }
            | TyView::DVec { .. } => self.tm_nee(env, a, b).map(drop),
        };
        result.map(|()| TmProgress::Done)
    }

    /// [`Conv::tm_nf`] at `Pi`.
    #[inline(never)]
    fn tm_nf_pi(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::Pi { dom_level, cod_level, dom, cod } = vw else {
            unreachable!("tm_nf_pi is given its own arm")
        };
        let e = D::push_entry(env, dom, dom_level);
        let (x, y) =
            D::eta_app(self, env, &e, a, b, dom_level, cod_level, dom, cod)?;
        self.tm(&e, &x, &y, cod, cod_level)
    }

    /// [`Conv::tm_nf`] at `UPi`.
    #[inline(never)]
    fn tm_nf_u_pi(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::UPi { num_vars, level, body } = vw else {
            unreachable!("tm_nf_u_pi is given its own arm")
        };
        if env.layer != Layer::Meta {
            return Err(NC);
        }
        let e = env.push_univs(*num_vars);
        let (x, y) = D::eta_uapp(self, env, &e, a, b, *num_vars)?;
        let t = D::under_tele_ty(self, &e, body, *num_vars, 0)?;
        self.tm(&e, &x, &y, &t, level)
    }

    /// [`Conv::tm_nf`] at `CtxPi`.
    #[inline(never)]
    fn tm_nf_ctx_pi(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::CtxPi { level, body } = vw else {
            unreachable!("tm_nf_ctx_pi is given its own arm")
        };
        if env.layer != Layer::Meta {
            return Err(NC);
        }
        let e = env.push_global(GlobalBinding::Ctx);
        let (x, y) = D::eta_ctxapp(self, env, &e, a, b)?;
        let t = D::under_tele_ty(self, &e, body, 0, 1)?;
        self.tm(&e, &x, &y, &t, level)
    }

    /// [`Conv::tm_nf`] at `TyPi`.
    #[inline(never)]
    fn tm_nf_ty_pi(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::TyPi { ctx, arg_level, body_level, body } = vw else {
            unreachable!("tm_nf_ty_pi is given its own arm")
        };
        if env.layer != Layer::Meta {
            return Err(NC);
        }
        let e = env.push_global(GlobalBinding::Ty {
            ctx: (*ctx).clone(),
            layer: Layer::Prog,
            level: (*arg_level).clone(),
        });
        let (x, y) = D::eta_tyapp(self, env, &e, a, b, ctx)?;
        let t = D::under_tele_ty(self, &e, body, 0, 1)?;
        self.tm(&e, &x, &y, &t, body_level)
    }

    /// [`Conv::tm_nf`] at `CodeTy`.
    #[inline(never)]
    fn tm_nf_code_ty(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::CodeTy { .. } = vw else {
            unreachable!("tm_nf_code_ty is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (TmView::BoxTy(t1), TmView::BoxTy(t2)) => {
                if code_eq(&***t1, &***t2) { Ok(()) } else { Err(NC) }
            }
            (TmView::BoxTy(_), _) | (_, TmView::BoxTy(_)) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `CodeTm`.
    #[inline(never)]
    fn tm_nf_code_tm(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::CodeTm { .. } = vw else {
            unreachable!("tm_nf_code_tm is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (TmView::BoxTm(t1), TmView::BoxTm(t2)) => {
                if code_eq(&***t1, &***t2) { Ok(()) } else { Err(NC) }
            }
            (TmView::BoxTm(_), _) | (_, TmView::BoxTm(_)) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `Nat`.
    #[inline(never)]
    fn tm_nf_nat(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R<TmProgress<D::TmC>> {
        let TyView::Nat = vw else {
            unreachable!("tm_nf_nat is given its own arm")
        };
        let result: R = {
            if let Some((x, y)) = D::cancel_nat_prefix(self, env, a, b)? {
                return Ok(TmProgress::Nat(x, y));
            }
            match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
                (TmView::Zero, TmView::Zero) => Ok(()),
                (TmView::Succ(x), TmView::Succ(y)) => {
                    return Ok(TmProgress::Nat(x.clone(), y.clone()));
                }
                (x, y) if x.is_nat_data() || y.is_nat_data() => Err(NC),
                _ => self.tm_nee(env, a, b).map(drop),
            }
        };
        result.map(|()| TmProgress::Done)
    }

    /// [`Conv::tm_nf`] at `Ty`.
    #[inline(never)]
    fn tm_nf_ty(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::Ty(_) = vw else {
            unreachable!("tm_nf_ty is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (TmView::TmNat, TmView::TmNat) => Ok(()),
            (TmView::TmTy(x), TmView::TmTy(y)) => self.lev_eq(x, y),
            (
                TmView::TmPi { dom_level: dl1, cod_level: cl1, dom: s1, cod: t1 },
                TmView::TmPi { dom_level: dl2, cod_level: cl2, dom: s2, cod: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.tm_at_univ(env, s1, s2, dl1)?;
                let e = self.push_el(env, dl1, s1)?;
                self.tm_at_univ(&e, t1, t2, cl1)
            }
            // TmId congruence (extension).
            (
                TmView::TmId { level: l1, ty: s1, lhs: t1, rhs: u1 },
                TmView::TmId { level: l2, ty: s2, lhs: t2, rhs: u2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_univ(env, s1, s2, l1)?;
                let el = D::el(self, env, l1, s1)?;
                self.tm(env, t1, t2, &el, l1)?;
                self.tm(env, u1, u2, &el, l1)
            }
            // TmSEq congruence (extension; mirrors TmId — the
            // *encoding* compares structurally like any code; only
            // terms AT sEq type are irrelevant).
            (
                TmView::TmSEq { level: l1, ty: s1, lhs: t1, rhs: u1 },
                TmView::TmSEq { level: l2, ty: s2, lhs: t2, rhs: u2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_univ(env, s1, s2, l1)?;
                let el = D::el(self, env, l1, s1)?;
                self.tm(env, t1, t2, &el, l1)?;
                self.tm(env, u1, u2, &el, l1)
            }
            (
                TmView::TmSquash { level: l1, ty: t1 },
                TmView::TmSquash { level: l2, ty: t2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_univ(env, t1, t2, l1)
            }
            // TmSigma congruence (extension; mirrors TmPi).
            (
                TmView::TmSigma { fst_level: dl1, snd_level: cl1, fst: s1, snd: t1 },
                TmView::TmSigma { fst_level: dl2, snd_level: cl2, fst: s2, snd: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.tm_at_univ(env, s1, s2, dl1)?;
                let e = self.push_el(env, dl1, s1)?;
                self.tm_at_univ(&e, t1, t2, cl1)
            }
            // TmUnit/TmEmpty/TmsEmpty congruence (extension; nullary
            // encodings).
            (TmView::TmUnit { level: l1 }, TmView::TmUnit { level: l2 })
            | (TmView::TmEmpty { level: l1 }, TmView::TmEmpty { level: l2 })
            | (TmView::TmSEmpty { level: l1 }, TmView::TmSEmpty { level: l2 }) => {
                self.lev_eq(l1, l2)
            }
            // TmSum congruence (extension; non-dependent, mirrors TmSigma).
            (
                TmView::TmSum { lhs_level: dl1, rhs_level: cl1, lhs: s1, rhs: t1 },
                TmView::TmSum { lhs_level: dl2, rhs_level: cl2, lhs: s2, rhs: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.tm_at_univ(env, s1, s2, dl1)?;
                self.tm_at_univ(env, t1, t2, cl1)
            }
            // TmW congruence (extension; mirrors TmPi/TmSigma).
            (
                TmView::TmW { shape_level: dl1, pos_level: cl1, shape: s1, pos: t1 },
                TmView::TmW { shape_level: dl2, pos_level: cl2, shape: s2, pos: t2 },
            ) => {
                self.lev_eq(dl1, dl2)?;
                self.lev_eq(cl1, cl2)?;
                self.tm_at_univ(env, s1, s2, dl1)?;
                let e = self.push_el(env, dl1, s1)?;
                self.tm_at_univ(&e, t1, t2, cl1)
            }
            // TmVec/TmFin congruence (extension): the length is compared
            // at Nat in the ambient scope — no binder, unlike TmWf.
            (
                TmView::TmVec { level: l1, elem: s1, len: k1 },
                TmView::TmVec { level: l2, elem: s2, len: k2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_univ(env, s1, s2, l1)?;
                self.tm_at_nat(env, k1, k2)
            }
            (TmView::TmFin { len: k1 }, TmView::TmFin { len: k2 }) => {
                self.tm_at_nat(env, k1, k2)
            }
            // TmWf congruence (extension): the arity is compared at Nat
            // under the shape binder, mirroring TmW's positions.
            (
                TmView::TmWf { level: l1, shape: s1, arity: n1 },
                TmView::TmWf { level: l2, shape: s2, arity: n2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_univ(env, s1, s2, l1)?;
                let e = self.push_el(env, l1, s1)?;
                self.tm_at_nat(&e, n1, n2)
            }
            // TmM congruence (docs/kernel/kernel-m-codes-design.md §1): the
            // type former's comparison read through `El` — the shape
            // under the index, the positions under both, the child index
            // under all three at the index type, and the index there.
            (
                TmView::TmM { level: l1, pos_level: p1, idx_level: i1, idx: x1, shape: s1, pos: q1, next: o1, index: j1 },
                TmView::TmM { level: l2, pos_level: p2, idx_level: i2, idx: x2, shape: s2, pos: q2, next: o2, index: j2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.lev_eq(p1, p2)?;
                self.lev_eq(i1, i2)?;
                self.tm_at_univ(env, x1, x2, i1)?;
                let el_i = D::el(self, env, i1, x1)?;
                let e_i = D::push_entry(env, &el_i, i1);
                self.tm_at_univ(&e_i, s1, s2, l1)?;
                let e_is = self.push_el(&e_i, l1, s1)?;
                self.tm_at_univ(&e_is, q1, q2, p1)?;
                let e_isp = self.push_el(&e_is, p1, q1)?;
                self.tm(&e_isp, o1, o2, &D::weaken_ty(env, &el_i, 3), i1)?;
                self.tm(env, j1, j2, &el_i, i1)
            }
            // TmDVec congruence (docs/kernel/iwf-former-design.md §6): the type
            // former's comparison read through `El`, the family under
            // `i : Fin k` at the left length.
            (
                TmView::TmDVec { level: l1, len: k1, fam: f1 },
                TmView::TmDVec { level: l2, len: k2, fam: f2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.tm_at_nat(env, k1, k2)?;
                let fin = D::fin(self, env, k1)?;
                let e_i = D::push_entry(env, &fin, &Level::Zero);
                self.tm_at_univ(&e_i, f1, f2, l1)
            }
            // TmIWf congruence (design §6): `IWf`'s structural
            // comparison read through `El` — the index type and shapes as
            // encodings, the arity and output index under `x : El shape`,
            // the child index under `x, i : Fin n`, the index at `El idx`.
            (
                TmView::TmIWf { level: l1, idx_level: i1, idx: x1, shape: s1, arity: n1, out: o1, child: c1, index: m1 },
                TmView::TmIWf { level: l2, idx_level: i2, idx: x2, shape: s2, arity: n2, out: o2, child: c2, index: m2 },
            ) => {
                self.lev_eq(l1, l2)?;
                self.lev_eq(i1, i2)?;
                self.tm_at_univ(env, x1, x2, i1)?;
                self.tm_at_univ(env, s1, s2, l1)?;
                let el_i = D::el(self, env, i1, x1)?;
                let e_x = self.push_el(env, l1, s1)?;
                self.tm_at_nat(&e_x, n1, n2)?;
                self.tm(&e_x, o1, o2, &D::weaken_ty(env, &el_i, 1), i1)?;
                let fin = D::fin(self, &e_x, n1)?;
                let e_xi = D::push_entry(&e_x, &fin, &Level::Zero);
                self.tm(&e_xi, c1, c2, &D::weaken_ty(env, &el_i, 2), i1)?;
                self.tm(env, m1, m2, &el_i, i1)
            }
            (x, y) if x.is_encoding() || y.is_encoding() => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `Id`.
    #[inline(never)]
    fn tm_nf_id(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::Id { level, ty, .. } = vw else {
            unreachable!("tm_nf_id is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b))
        {
            (TmView::Refl { tm: x }, TmView::Refl { tm: y }) => {
                self.tm(env, x, y, ty, level)
            }
            (TmView::Refl { .. }, _) | (_, TmView::Refl { .. }) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `Sigma`.
    #[inline(never)]
    fn tm_nf_sigma(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R<TmProgress<D::TmC>> {
        let TyView::Sigma { fst_level, snd_level, fst, snd } = vw else {
            unreachable!("tm_nf_sigma is given its own arm")
        };
        let result: R = {
            // Native bitvector words (extension;
            // `docs/kernel/native-bitvector-values-design.md` §7), ahead of the
            // guard below and for the same observation carried one step
            // further: a `Vec` is a right-nested Σ, and when its element
            // type has exactly two canonical inhabitants the whole chain
            // is a machine word. Comparing two *canonical* 64-bit
            // vectors component by component costs a run of evaluator
            // steps per bit before any operation has been performed at all
            // (the design's §2 A3 floor); packing performs the same
            // projections η would have performed and then compares in
            // one instruction. Anything that does not pack falls through
            // to η unchanged.
            if D::bit_vec_eq(self, env, a, b, fst, snd, snd_level)?.is_some() {
                return Ok(TmProgress::Done);
            }
            // Neutral-first (extension): two stuck terms whose spines
            // agree are convertible by congruence, and deciding that on
            // the spines costs the spines. Projecting first instead
            // costs the *type*: a `Vec` is a right-nested Σ, so η on two
            // neutral 64-bit vectors compares 64 components, each a
            // `fst (snd^k …)` whose own neutral comparison walks its k
            // projections — quadratic in the length, and a machine word
            // is the common case. A failed attempt falls through to η,
            // which is what decides the η-equal-but-not-spine-equal
            // pairs; the guard semantics are [`Conv::delta_lazy`]'s.
            if D::view_tm(self, env, a).is_neutral()
                && D::view_tm(self, env, b).is_neutral()
                && self.delta_lazy(|c| c.tm_nee(env, a, b).map(drop))?.is_some()
            {
                return Ok(TmProgress::Done);
            }
            let (fa, fb) =
                D::eta_proj(self, env, true, a, b, fst_level, snd_level, fst, snd)?;
            self.tm(env, &fa, &fb, fst, fst_level)?;
            let snd_ty = D::inst_ty(self, env, env, snd, &[fa])?;
            let (sa, sb) =
                D::eta_proj(self, env, false, a, b, fst_level, snd_level, fst, snd)?;
            self.tm(env, &sa, &sb, &snd_ty, snd_level)
        };
        result.map(|()| TmProgress::Done)
    }

    /// [`Conv::tm_nf`] at `Sum`.
    #[inline(never)]
    fn tm_nf_sum(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::Sum { lhs_level, rhs_level, lhs, rhs } = vw else {
            unreachable!("tm_nf_sum is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (TmView::Inl { val: x }, TmView::Inl { val: y }) => {
                self.tm(env, x, y, lhs, lhs_level)
            }
            (TmView::Inr { val: x }, TmView::Inr { val: y }) => {
                self.tm(env, x, y, rhs, rhs_level)
            }
            (TmView::Inl { .. } | TmView::Inr { .. }, _)
            | (_, TmView::Inl { .. } | TmView::Inr { .. }) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `W`.
    #[inline(never)]
    fn tm_nf_w(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, w: &D::Ty, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::W { shape_level, pos_level, shape, pos } = vw else {
            unreachable!("tm_nf_w is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (
                TmView::Sup { label: a1, children: f1 },
                TmView::Sup { label: a2, children: f2 },
            ) => {
                self.tm(env, a1, a2, shape, shape_level)?;
                let lmax = Level::max((*shape_level).clone(), (*pos_level).clone());
                let pos_at = D::inst_ty(self, env, env, pos, std::slice::from_ref(a1))?;
                let w_c = D::as_child_ty(self, env, w)?;
                let cod = D::weaken_ty(env, &w_c, 1);
                let f_ty = D::pi(self, env, pos_level, &lmax, &pos_at, &cod)?;
                let f_l = Level::max((*pos_level).clone(), lmax);
                self.tm(env, f1, f2, &f_ty, &f_l)
            }
            (TmView::Sup { .. }, _) | (_, TmView::Sup { .. }) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `Wf`.
    #[inline(never)]
    fn tm_nf_wf(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, w: &D::Ty, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::Wf { level, shape, arity } = vw else {
            unreachable!("tm_nf_wf is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (
                TmView::Supf { label: a1, children: c1 },
                TmView::Supf { label: a2, children: c2 },
            ) => {
                self.tm(env, a1, a2, shape, level)?;
                // Children at Vec(Wf; n[a₁/x]), left-biased like W's.
                let arity_at = D::inst_tm(self, env, env, arity, std::slice::from_ref(a1))?;
                let w_c = D::as_child_ty(self, env, w)?;
                let cs_ty = D::vec(self, env, level, &w_c, &arity_at)?;
                self.tm(env, c1, c2, &cs_ty, level)
            }
            (TmView::Supf { .. }, _) | (_, TmView::Supf { .. }) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `IWf`.
    #[inline(never)]
    fn tm_nf_i_wf(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, w: &D::Ty, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::IWf { level, idx_level, shape, .. } = vw else {
            unreachable!("tm_nf_i_wf is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (
                TmView::Supi { label: a1, children: c1 },
                TmView::Supi { label: a2, children: c2 },
            ) => {
                self.tm(env, a1, a2, shape, level)?;
                let cs_ty = D::iwf_children(self, env, w, a1)?;
                let fl = Level::max((*level).clone(), (*idx_level).clone());
                self.tm(env, c1, c2, &cs_ty, &fl)
            }
            (TmView::Supi { .. }, _) | (_, TmView::Supi { .. }) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// [`Conv::tm_nf`] at `M`.
    #[inline(never)]
    fn tm_nf_m(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm, vw: &TyView<'_, 'v, D>) -> R {
        let TyView::M { sig, index } = vw else {
            unreachable!("tm_nf_m is given its own arm")
        };
        match (&D::view_tm(self, env, a), &D::view_tm(self, env, b)) {
            (
                TmView::Corec { sig: g1, carrier_level: k1, carrier: c1, step: t1, seed: x1 },
                TmView::Corec { carrier_level: k2, carrier: c2, step: t2, seed: x2, .. },
            ) => {
                self.lev_eq(k1, k2)?;
                let e_i = D::push_entry(env, &sig.idx, sig.idx_level);
                self.ty(&e_i, c1, c2, k1)?;
                let step_ty = D::m_step_ty(self, env, g1, k1, c1)?;
                let step_level = Level::max(
                    (*g1.level).clone(),
                    Level::max((*k1).clone(), g1.family_level()),
                );
                let e_ix = D::push_entry(&e_i, c1, k1);
                self.tm(&e_ix, t1, t2, &step_ty, &step_level)?;
                let seed_ty = D::inst_ty(self, env, env, c1, std::slice::from_ref(index))?;
                self.tm(env, x1, x2, &seed_ty, k1)
            }
            (TmView::Corec { .. }, _) | (_, TmView::Corec { .. }) => Err(NC),
            _ => self.tm_nee(env, a, b).map(drop),
        }
    }

    /// Neutral comparison with the inferred type reduced to WHNF.
    fn tm_nee(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm) -> R<(D::Ty, Level)> {
        let (t, l) = self.tm_ne(env, a, b)?;
        let w = D::whnf_ty(self, env, &t)?;
        Ok((w, l))
    }

    /// [`Conv::tm_nee`] on two *sub-structures* — an eliminator's scrutinee,
    /// an application's function. They are already in weak head normal form
    /// (the form carrying them is), so reaching their heads is a no-op at the
    /// syntax domain and a `force` at the value domain.
    fn tm_nee_c(&mut self, env: &Env<'v>, a: &D::TmC, b: &D::TmC) -> R<(D::Ty, Level)> {
        let x = D::head_tm(self, env, a)?;
        let y = D::head_tm(self, env, b)?;
        self.tm_nee(env, &x, &y)
    }

    /// `Γ ⊢ ν ≈ ν' : T @ l` for neutral terms; the type and level are
    /// *inferred* (left-biased) and returned. Layer-m elimination forms
    /// bump the ambient layer to m — their rules are stated there, and the
    /// layer index restricts only types.
    fn tm_ne(&mut self, env: &Env<'v>, a: &D::Tm, b: &D::Tm) -> R<(D::TyC, Level)> {
        self.spend()?;
        let va = D::view_tm(self, env, a);
        let vb = D::view_tm(self, env, b);
        match (&va, &vb) {
            (TmView::Var(x), TmView::Var(y)) => {
                if x != y {
                    return Err(NC);
                }
                D::var_type(self, env, *x)
            }
            (TmView::GlobalTm { .. }, TmView::GlobalTm { .. },) => self.tm_ne_global_tm(env, &va, &vb),
            (TmView::ElimNat { .. }, TmView::ElimNat { .. },) => self.tm_ne_elim_nat(env, &va, &vb),
            // elim_Empty neutral congruence (extension) — the scrutinees are
            // *skipped*, as elim_sEmpty's below: they sit at Empty, whose
            // irrelevance arm accepts any two terms, so congruence makes
            // the two eliminations equal whatever the scrutinees. Comparing
            // them would reject a pair the rule accepts. The motive
            // instances agree for the same reason.
            (TmView::ElimEmpty { .. }, TmView::ElimEmpty { .. },) => self.tm_ne_elim_empty(env, &va, &vb),
            // elim_sEmpty neutral congruence (extension) — ElimEmpty's arm
            // with the scrutinees *skipped*: they sit at sEmpty, whose
            // irrelevance arm accepts any two terms, so comparing them
            // would be that arm anyway (docs/kernel/sprop-design.md §5.3). The
            // motive instances agree for the same reason.
            (TmView::ElimSEmpty { .. }, TmView::ElimSEmpty { .. },) => self.tm_ne_elim_s_empty(env, &va, &vb),
            (TmView::ElimSquash { .. }, TmView::ElimSquash { .. },) => self.tm_ne_elim_squash(env, &va, &vb),
            // unsquash_empty neutral congruence — the arguments are skipped,
            // as elim_Empty's are: they sit at ∥Empty∥, which accepts any
            // two terms (metatheory ch. 07 §29).
            (
                TmView::UnsquashEmpty { level: v1, .. },
                TmView::UnsquashEmpty { level: v2, .. },
            ) => {
                self.lev_eq(v1, v2)?;
                Ok((D::empty(env, v1), (*v1).clone()))
            }
            // case neutral congruence (extension); typed like ElimNat — the
            // motive's level, the motive, the branches (at M[inl x/z] /
            // M[inr y/z]) and then the scrutinees via tm_nee; result
            // inferred as M[scrut/z]. Fires only on a neutral scrutinee
            // (canonical inl/inr β-fired in reduce). The scrutinees stay
            // *last*: compared first, they once ran a function_ir certificate
            // out of fuel; no test pins the order now.
            //
            // `A`, `B` and their levels are *not* compared: the scrutinees'
            // type `A + B` forces them (convertible neutrals infer
            // convertible types, and `+` is injective), so on the well-typed
            // inputs conversion presupposes the right side's copies add
            // nothing. The motive and branches are compared in the *left*
            // elimination's stored telescope, which converts with the
            // scrutinee's inferred one, so no type is read off the scrutinee
            // (heather-coq `ELIM_CONGRUENCE.md`, which re-proves the
            // algorithm's soundness and completeness with exactly these
            // premises; issues/conversion-typed-eliminator-congruence.md).
            (TmView::Case { .. }, TmView::Case { .. },) => self.tm_ne_case(env, &va, &vb),
            // elim_W neutral congruence (extension); typed like Case — the
            // motive's level, the motive, the step (at M[sup(a,f)/z] under
            // the (a, f, ih) telescope, as in typing.rs) and then the
            // scrutinees via tm_nee, result inferred as M[scrut/z]; the shape,
            // positions and their levels are forced by the scrutinees' W
            // type and not compared (Case's argument). Fires only on a
            // neutral scrutinee (a canonical sup β-fired in reduce).
            (TmView::ElimW { .. }, TmView::ElimW { .. },) => self.tm_ne_elim_w(env, &va, &vb),
            // elim_Wf neutral congruence (extension): same shape as elim_W's,
            // with the step telescope taken from `wf_step_telescope` — the
            // single source shared with typing.rs, so the two cannot drift.
            // Fires only on a neutral scrutinee; this is what makes two
            // inductions over the *same* open term convertible. The shape,
            // the arity and their level are forced by the scrutinees' Wf
            // type and not compared (Case's argument) — on a Wf-lowered
            // inductive the shape is the sum-of-Σs, so that comparison would
            // be the size of the declaration at every meeting of two matches.
            (TmView::ElimWf { .. }, TmView::ElimWf { .. },) => self.tm_ne_elim_wf(env, &va, &vb),
            // elim_IWf neutral congruence (extension), **typed** from the
            // start (heather-coq ELIM_CONGRUENCE.md, `actmne_elimIWf`): the
            // motive's level, the motive and the step, both in the *left*
            // elimination's telescope, then the scrutinees as neutrals, last
            // as in the other eliminators' arms (a scrutinee-first order ran
            // a certificate test out of fuel there, heather#80). Never the
            // signature `I`/`S`/`n`/`o`/`c`, its two levels or the index:
            // the scrutinees' convertibility at their annotated types forces
            // them, levels included (level uniqueness plus the former's
            // injectivity). Nor the induction hypotheses' types, which equal
            // signatures and equal motives force too (heather-coq#24,
            // `IWf_ihty_eq`). The motive's level stays: it is the one premise
            // the algorithm's soundness argument needs.
            (TmView::ElimIWf { .. }, TmView::ElimIWf { .. },) => self.tm_ne_elim_i_wf(env, &va, &vb),
            // out neutral congruence (extension;
            // docs/kernel/kernel-coinduction-design.md §2.1): the scrutinees as neutrals and nothing else —
            // the signature and the index are forced by their inferred type
            // `M(…)(j)`. The result type is built from the left `out`'s
            // annotations; its Σ is where η then projects the two sides.
            (TmView::Out { .. }, TmView::Out { .. },) => self.tm_ne_out(env, &va, &vb),
            // J neutral congruence (extension beyond ch. 04); typed like
            // Case — the motive's level, the motive, the refl case and then
            // the proofs via tm_nee. `A`, `a`, the right endpoint `u` and
            // `A`'s level are forced by the proofs' type `Id(A; a; u)` and
            // not compared (Case's argument).
            (TmView::J { .. }, TmView::J { .. },) => self.tm_ne_j(env, &va, &vb),
            (TmView::App { .. }, TmView::App { .. },) => self.tm_ne_app(env, &va, &vb),
            // fst/snd neutral congruence (extension; mirrors App — typed, at
            // the Σ inferred for the pair). These arms fire only when the
            // projected pair is itself neutral (η already handled non-neutral
            // pairs in tm_nf).
            (TmView::Fst { .. }, TmView::Fst { .. },) => self.tm_ne_fst(env, &va, &vb),
            (TmView::Snd { .. }, TmView::Snd { .. },) => self.tm_ne_snd(env, &va, &vb),
            (TmView::UApp { .. }, TmView::UApp { .. },) => self.tm_ne_u_app(env, &va, &vb),
            (TmView::CtxApp { .. }, TmView::CtxApp { .. },) => self.tm_ne_ctx_app(env, &va, &vb),
            (TmView::TyApp { .. }, TmView::TyApp { .. },) => self.tm_ne_ty_app(env, &va, &vb),
            (TmView::LetBoxTy { .. }, TmView::LetBoxTy { .. },) => self.tm_ne_let_box_ty(env, &va, &vb),
            (TmView::LetBoxTm { .. }, TmView::LetBoxTm { .. },) => self.tm_ne_let_box_tm(env, &va, &vb),
            (TmView::ElimCodeTy { .. }, TmView::ElimCodeTy { .. },) => self.tm_ne_elim_code_ty(env, &va, &vb),
            (TmView::ElimCodeTm { .. }, TmView::ElimCodeTm { .. },) => self.tm_ne_elim_code_tm(env, &va, &vb),
            _ => Err(NC),
        }
    }

    /// [`Conv::tm_ne`] at two `GlobalTm` neutrals.
    #[inline(never)]
    fn tm_ne_global_tm(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::GlobalTm { var: u1, subst: d1 },
            TmView::GlobalTm { var: u2, subst: d2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_global_tm is given its own arm")
        };
        if u1 != u2 {
            return Err(NC);
        }
        let Some(GlobalBinding::Tm { ctx, layer, ty, level, .. }) =
            lookup(&env.psi, *u1)
        else {
            return Err(NC);
        };
        // i' ∈ {v, c} is forced by the binding form; i' ≤ i:
        if *layer > env.layer {
            return Err(NC);
        }
        let level = level.clone();
        crate::stats::global_ref_rescopes(1);
        let sig = env.cache.sig(*u1, ctx, Some(ty));
        // The binding form fixes the kind at this index, so a `Tm`
        // lookup always finds the `Tm` signature; the guard is a
        // kernel that reports rather than panics on a broken Ψ.
        let Some(ty) = sig.ty.as_ref() else { return Err(NC) };
        self.subst(env, d1, d2, &sig.ctx)?;
        let n = D::subst_len(d1);
        Ok((D::apply_subst_ty(self, env, d1, n, ty)?, level))
    }

    /// [`Conv::tm_ne`] at two `ElimNat` neutrals.
    #[inline(never)]
    fn tm_ne_elim_nat(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimNat { level: v1, motive: m1, base: z1, step: s1, scrut: n1 },
            TmView::ElimNat { level: v2, motive: m2, base: z2, step: s2, scrut: n2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_nat is given its own arm")
        };
        self.lev_eq(v1, v2)?;
        let e_x = D::push_entry(env, &D::nat(env), &Level::Zero);
        self.ty(&e_x, m1, m2, v1)?;
        let base_ty = D::inst_ty(self, env, env, m1, &[D::zero(env)])?;
        self.tm(env, z1, z2, &base_ty, v1)?;
        // M[su x/x] scoped in (Γ, x : Nat, y : M), as in reduce.rs.
        let e_xy = D::push_entry(&e_x, m1, v1);
        let x1 = D::local(&e_xy, LocalVar(1));
        let su_x = D::succ(self, &e_xy, &x1)?;
        let step_ty = D::inst_ty(self, env, &e_xy, m1, std::slice::from_ref(&su_x))?;
        self.tm(&e_xy, s1, s2, &step_ty, v1)?;
        self.tm_nee_c(env, n1, n2)?; // inferred Nat: redundant, ignored
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*v1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimEmpty` neutrals.
    #[inline(never)]
    fn tm_ne_elim_empty(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimEmpty { level: v1, scrut_level: s1, motive: m1, scrut: n1 },
            TmView::ElimEmpty { level: v2, scrut_level: s2, motive: m2, scrut: _ },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_empty is given its own arm")
        };
        self.lev_eq(v1, v2)?;
        self.lev_eq(s1, s2)?;
        let em = D::empty(env, s1);
        let e_x = D::push_entry(env, &em, s1);
        self.ty(&e_x, m1, m2, v1)?;
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*v1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimSEmpty` neutrals.
    #[inline(never)]
    fn tm_ne_elim_s_empty(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimSEmpty { level: v1, scrut_level: s1, motive: m1, scrut: n1 },
            TmView::ElimSEmpty { level: v2, scrut_level: s2, motive: m2, scrut: _ },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_s_empty is given its own arm")
        };
        self.lev_eq(v1, v2)?;
        self.lev_eq(s1, s2)?;
        let em = D::sempty(env, s1);
        let e_x = D::push_entry(env, &em, s1);
        self.ty(&e_x, m1, m2, v1)?;
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*v1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimSquash` neutrals.
    #[inline(never)]
    fn tm_ne_elim_squash(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimSquash {
                src_level: s1,
                dst_level: d1,
                src_ty: a1,
                motive: m1,
                scrut: n1,
            },
            TmView::ElimSquash {
                src_level: s2,
                dst_level: d2,
                src_ty: a2,
                motive: m2,
                scrut: _,
            },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_squash is given its own arm")
        };
        self.lev_eq(s1, s2)?;
        self.lev_eq(d1, d2)?;
        self.ty(env, a1, a2, s1)?;
        let sq_a = D::squash(env, s1, a1);
        let e_z = D::push_entry(env, &sq_a, s1);
        self.ty(&e_z, m1, m2, d1)?;
        // `M` binds over Γ and the scrutinee lives in Γ, as in every other
        // eliminator's conclusion. (This read `&e_z, env` until 2026-12-08:
        // the motive opened one binder too deep, so its `z` was the fresh
        // variable of `e_z` and not the scrutinee —
        // issues/conv-elim-squash-congruence-motive-scope.md.)
        let inner = D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?;
        Ok((D::squash(env, d1, &inner), (*d1).clone()))
    }

    /// [`Conv::tm_ne`] at two `Case` neutrals.
    #[inline(never)]
    fn tm_ne_case(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::Case {
                lhs_level: dl1,
                rhs_level: cl1,
                motive_level: ml1,
                lhs: s1,
                rhs: t1,
                motive: m1,
                case_l: l1,
                case_r: r1,
                scrut: n1,
            },
            TmView::Case {
                motive_level: ml2,
                motive: m2,
                case_l: l2,
                case_r: r2,
                scrut: n2,
                ..
            },
        ) = (va, vb) else {
            unreachable!("tm_ne_case is given its own arm")
        };
        self.lev_eq(ml1, ml2)?;
        let lmax = Level::max((*dl1).clone(), (*cl1).clone());
        let sum = D::sum(self, env, dl1, cl1, s1, t1)?;
        // M scoped in (Γ, z : A + B), as in typing.rs.
        let e_z = D::push_entry(env, &sum, &lmax);
        self.ty(&e_z, m1, m2, ml1)?;
        let s1_up = D::weaken_ty(env, s1, 1);
        let t1_up = D::weaken_ty(env, t1, 1);
        // c_l at M[inl x/z] in (Γ, x : A).
        let e_x = D::push_entry(env, s1, dl1);
        let x0 = D::local(&e_x, LocalVar(0));
        let inl_x =
            D::inj(self, &e_x, true, dl1, cl1, &s1_up, &t1_up, &x0)?;
        let left_ty = D::inst_ty(self, env, &e_x, m1, std::slice::from_ref(&inl_x))?;
        self.tm(&e_x, l1, l2, &left_ty, ml1)?;
        // c_r at M[inr y/z] in (Γ, y : B).
        let e_y = D::push_entry(env, t1, cl1);
        let y0 = D::local(&e_y, LocalVar(0));
        let inr_y =
            D::inj(self, &e_y, false, dl1, cl1, &s1_up, &t1_up, &y0)?;
        let right_ty = D::inst_ty(self, env, &e_y, m1, std::slice::from_ref(&inr_y))?;
        self.tm(&e_y, r1, r2, &right_ty, ml1)?;
        self.tm_nee_c(env, n1, n2)?; // inferred A + B: forces A, B
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimW` neutrals.
    #[inline(never)]
    fn tm_ne_elim_w(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimW {
                shape_level: dl1,
                pos_level: cl1,
                motive_level: ml1,
                shape: s1,
                pos: t1,
                motive: m1,
                step: st1,
                scrut: n1,
            },
            TmView::ElimW { motive_level: ml2, motive: m2, step: st2, scrut: n2, .. },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_w is given its own arm")
        };
        self.lev_eq(ml1, ml2)?;
        let lmax = Level::max((*dl1).clone(), (*cl1).clone());
        let w_ty = D::w(self, env, dl1, cl1, s1, t1)?;
        // M scoped in (Γ, z : W).
        let e_z = D::push_entry(env, &w_ty, &lmax);
        self.ty(&e_z, m1, m2, ml1)?;
        // Steps under (Γ, a : S, f : Π(y:T[a/x]). W,
        // ih : Π(y:T[a/x]). M[f y/z]) at M[sup(a, f)/z] — the same
        // construction as the typing rule.
        let e_a = D::push_entry(env, s1, dl1);
        let a_var = D::local(&e_a, LocalVar(0));
        // T[a/x] in (Γ, a): the positions are a *body* under the
        // shape binder, so this is instantiation, not weakening.
        let t_at_a = D::inst_ty(self, env, &e_a, t1, &[a_var])?;
        let f_ty =
            D::pi(self, &e_a, cl1, &lmax, &t_at_a, &D::weaken_ty(&e_a, &w_ty, 2))?;
        let e_af =
            D::push_entry(&e_a, &f_ty, &Level::max((*cl1).clone(), lmax.clone()));
        let a_var2 = D::local(&e_af, LocalVar(1));
        let t_at_a_af = D::inst_ty(self, env, &e_af, t1, &[a_var2])?;
        let e_afy = D::push_entry(&e_af, &t_at_a_af, cl1);
        let a_var3 = D::local(&e_afy, LocalVar(2));
        let t_at_a_afy = D::inst_ty(self, env, &e_afy, t1, &[a_var3])?;
        let f_y = D::app(
            self,
            &e_afy,
            cl1,
            &lmax,
            &t_at_a_afy,
            &D::weaken_ty(&e_afy, &w_ty, 4),
            &D::local(&e_afy, LocalVar(1)),
            &D::local(&e_afy, LocalVar(0)),
        )?;
        let ih_cod = D::inst_ty(self, env, &e_afy, m1, std::slice::from_ref(&f_y))?;
        let ih_ty = D::pi(self, &e_af, cl1, ml1, &t_at_a_af, &ih_cod)?;
        let e_step =
            D::push_entry(&e_af, &ih_ty, &Level::max((*cl1).clone(), (*ml1).clone()));
        let sup_af = D::sup_at(
            self,
            &e_af,
            &w_ty,
            2,
            &D::local(&e_af, LocalVar(1)),
            &D::local(&e_af, LocalVar(0)),
        )?;
        let step_ty =
            D::inst_ty(self, env, &e_step, m1, &[D::weaken_tm(&e_step, &sup_af, 1)])?;
        self.tm(&e_step, st1, st2, &step_ty, ml1)?;
        self.tm_nee_c(env, n1, n2)?; // inferred W: forces S, T
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimWf` neutrals.
    #[inline(never)]
    fn tm_ne_elim_wf(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimWf {
                level: l1,
                motive_level: ml1,
                shape: s1,
                arity: k1,
                motive: m1,
                step: st1,
                scrut: n1,
            },
            TmView::ElimWf { motive_level: ml2, motive: m2, step: st2, scrut: n2, .. },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_wf is given its own arm")
        };
        self.lev_eq(ml1, ml2)?;
        let wf = D::wf(self, env, l1, s1, k1)?;
        let e_z = D::push_entry(env, &wf, l1);
        self.ty(&e_z, m1, m2, ml1)?;
        let (cs_ty, ih_ty, step_ty) =
            D::wf_step_telescope(self, env, l1, ml1, s1, k1, m1)?;
        let e_a = D::push_entry(env, s1, l1);
        let e_cs = D::push_entry(&e_a, &cs_ty, l1);
        let e_step = D::push_entry(&e_cs, &ih_ty, ml1);
        self.tm(&e_step, st1, st2, &step_ty, ml1)?;
        self.tm_nee_c(env, n1, n2)?; // inferred Wf: forces S, n
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimIWf` neutrals.
    #[inline(never)]
    fn tm_ne_elim_i_wf(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimIWf {
                level: l1,
                idx_level: li1,
                motive_level: ml1,
                idx: x1,
                shape: s1,
                arity: k1,
                out: o1,
                child: c1,
                motive: m1,
                step: st1,
                index: i1,
                scrut: n1,
            },
            TmView::ElimIWf { motive_level: ml2, motive: m2, step: st2, scrut: n2, .. },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_i_wf is given its own arm")
        };
        self.lev_eq(ml1, ml2)?;
        let sig = IWfSigC {
            level: l1,
            idx_level: li1,
            idx: x1,
            shape: s1,
            arity: k1,
            out: o1,
            child: c1,
        };
        let (mot, cs_ty, ih_ty, step_ty) = D::iwf_telescope(self, env, &sig, ml1, m1)?;
        let fl = Level::max((*l1).clone(), (*li1).clone());
        // M in (Γ, j : I, z : IWf(…)(j)).
        let e_j = D::push_entry(env, x1, li1);
        let e_jz = D::push_entry(&e_j, &mot, &fl);
        self.ty(&e_jz, m1, m2, ml1)?;
        // The step in (Γ, a : S, cs, ih).
        let e_a = D::push_entry(env, s1, l1);
        let e_cs = D::push_entry(&e_a, &cs_ty, &fl);
        let e_step = D::push_entry(&e_cs, &ih_ty, ml1);
        self.tm(&e_step, st1, st2, &step_ty, ml1)?;
        self.tm_nee_c(env, n1, n2)?; // inferred IWf: forced, not read
        Ok((D::inst_ty(self, env, env, m1, &[i1.clone(), n1.clone()])?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `Out` neutrals.
    #[inline(never)]
    fn tm_ne_out(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::Out { sig: g1, index: i1, scrut: n1 },
            TmView::Out { scrut: n2, .. },
        ) = (va, vb) else {
            unreachable!("tm_ne_out is given its own arm")
        };
        self.tm_nee_c(env, n1, n2)?; // inferred M: forced, not read
        let ty = D::m_out_ty(self, env, g1, i1)?;
        Ok((ty, Level::max((*g1.level).clone(), g1.family_level())))
    }

    /// [`Conv::tm_ne`] at two `J` neutrals.
    #[inline(never)]
    fn tm_ne_j(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::J {
                ty_level: al1,
                motive_level: ml1,
                ty: s1,
                lhs: a1,
                motive: m1,
                case: c1,
                rhs: r1,
                proof: p1,
            },
            TmView::J { motive_level: ml2, motive: m2, case: c2, proof: p2, .. },
        ) = (va, vb) else {
            unreachable!("tm_ne_j is given its own arm")
        };
        self.lev_eq(ml1, ml2)?;
        // M scoped in (Γ, y : S, p : Id^l(S; a; y)), as in typing.rs.
        let e_y = D::push_entry(env, s1, al1);
        let p_ty = D::id(
            self,
            &e_y,
            al1,
            &D::weaken_ty(&e_y, s1, 1),
            &D::weaken_tm(&e_y, a1, 1),
            &D::local(&e_y, LocalVar(0)),
        )?;
        let e_yp = D::push_entry(&e_y, &p_ty, al1);
        self.ty(&e_yp, m1, m2, ml1)?;
        let refl_a = D::refl(self, env, al1, s1, a1)?;
        let case_ty = D::inst_ty(self, env, env, m1, &[a1.clone(), refl_a])?;
        self.tm(env, c1, c2, &case_ty, ml1)?;
        self.tm_nee_c(env, p1, p2)?; // inferred Id(A; a; u): forces A, a, u
        Ok((D::inst_ty(self, env, env, m1, &[r1.clone(), p1.clone()])?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `App` neutrals.
    #[inline(never)]
    fn tm_ne_app(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::App { levels: ls1, fun: f1, arg: a1 },
            TmView::App { levels: ls2, fun: f2, arg: a2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_app is given its own arm")
        };
        // Levels as the `Fst` arm below: compared when both sides
        // store them, and otherwise the inferred Π's are the answer
        // (`app@`, docs/elaborator/app-by-head-type-design.md §4).
        if let (Some((dl1, cl1)), Some((dl2, cl2))) = (ls1, ls2) {
            self.lev_eq(dl1, dl2)?;
            self.lev_eq(cl1, cl2)?;
        }
        // Typed application rule (extension; the mirror image of the
        // ch. 06 note below its application rule). The paper compares
        // the two stored `x:S.T` annotations and *ignores* the type
        // inferred for the heads, "because we already know ν and ν'
        // are well-typed so the type annotations must be
        // equivalent". That well-typedness runs the other way just
        // as well: each annotation converts with the Π inferred for
        // its own head, the heads convert, and convertible neutrals
        // infer convertible types (ch. 08) — so relating the two
        // annotations to each other adds nothing on the well-typed
        // inputs conversion presupposes. What it *costs* is the
        // whole per-node price of a spine: at every application node
        // the codomain annotation is the entire remaining Π, whose
        // domains are themselves neutral applications with their own
        // annotations, so one n-ary spine would compare n annotation
        // suffixes and recurse into each — the `ty_nf`/`ty_w` stacks
        // and type-closure blowup of
        // issues/application-annotation-sharing-cost.md.
        //
        // So: compare the heads, read the Π they infer, compare the
        // arguments at *its* domain and return *its* codomain. The
        // inferred type is fully δ-reduced ([`Conv::tm_nee`]) and
        // then driven to its head ([`Conv::delta_to_head_ty`]):
        // viewed as it comes, it refuses the dependent fold/tabulate
        // instances (issues/generated-term-oracle-controls-not-convertible.md).
        // The stored annotations are ignored here exactly as the
        // paper ignores the inferred type; the typing seam still checks
        // every annotation against its head's type once, at the
        // term's own check.
        let (w, _) = self.tm_nee_c(env, f1, f2)?;
        let w = self.delta_to_head_ty(env, w)?;
        let TyView::Pi { dom_level, cod_level, dom, cod } = D::view_ty(self, env, &w)
        else {
            return Err(NC);
        };
        let (dom_level, cod_level) = (dom_level.clone(), cod_level.clone());
        self.tm(env, a1, a2, &dom, &dom_level)?;
        Ok((D::inst_ty(self, env, env, &cod, std::slice::from_ref(a1))?, cod_level))
    }

    /// [`Conv::tm_ne`] at two `Fst` neutrals.
    #[inline(never)]
    fn tm_ne_fst(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::Fst { levels: ls1, pair: p1 },
            TmView::Fst { levels: ls2, pair: p2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_fst is given its own arm")
        };
        // Both stored: the redundant cross-check the component
        // spelling affords. Either side a checked spelling: no
        // stored levels to compare, and the inferred Σ below is the
        // answer either way.
        if let (Some((dl1, cl1)), Some((dl2, cl2))) = (ls1, ls2) {
            self.lev_eq(dl1, dl2)?;
            self.lev_eq(cl1, cl2)?;
        }
        // Typed projection rule — the App arm's argument, verbatim:
        // on well-typed inputs each stored Σ annotation converts with
        // the Σ inferred for its own pair, so relating the two
        // annotations to each other adds nothing, and costs the size
        // of the remaining tuple type at *every* node of a projection
        // chain (a Wf record's children tuple is exactly such a chain,
        // and its annotations carry the whole shape).
        let (w, _) = self.tm_nee_c(env, p1, p2)?;
        let w = self.delta_to_head_ty(env, w)?;
        let TyView::Sigma { fst_level, fst, .. } = D::view_ty(self, env, &w) else {
            return Err(NC);
        };
        Ok((fst, fst_level.clone()))
    }

    /// [`Conv::tm_ne`] at two `Snd` neutrals.
    #[inline(never)]
    fn tm_ne_snd(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::Snd { levels: ls1, pair: p1 },
            TmView::Snd { levels: ls2, pair: p2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_snd is given its own arm")
        };
        if let (Some((dl1, cl1)), Some((dl2, cl2))) = (ls1, ls2) {
            self.lev_eq(dl1, dl2)?;
            self.lev_eq(cl1, cl2)?;
        }
        // As for `fst`: the inferred Σ, not the stored annotations.
        let (w, _) = self.tm_nee_c(env, p1, p2)?;
        let w = self.delta_to_head_ty(env, w)?;
        let TyView::Sigma { fst_level, snd_level, fst, snd } = D::view_ty(self, env, &w)
        else {
            return Err(NC);
        };
        let (fst_level, snd_level) = (fst_level.clone(), snd_level.clone());
        let fst_p = D::proj(self, env, true, &fst_level, &snd_level, &fst, &snd, p1)?;
        Ok((D::inst_ty(self, env, env, &snd, std::slice::from_ref(&fst_p))?, snd_level))
    }

    /// [`Conv::tm_ne`] at two `UApp` neutrals.
    #[inline(never)]
    fn tm_ne_u_app(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::UApp { levels: ls1, fun: f1 },
            TmView::UApp { levels: ls2, fun: f2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_u_app is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        let (w, _) = self.tm_nee_c(env, f1, f2)?;
        let TyView::UPi { num_vars, level, body } = D::view_ty(self, env, &w) else {
            return Err(NC);
        };
        if ls1.len() != ls2.len() || ls1.len() != num_vars as usize || ls1.is_empty()
        {
            return Err(NC);
        }
        for (x, y) in ls1.iter().zip(*ls2) {
            self.lev_eq(x, y)?;
        }
        // Written vectors are outermost-first; instantiation wants
        // innermost-first (as in reduce.rs).
        let phi: Vec<Level> = ls1.iter().rev().cloned().collect();
        let l = level.inst_at(&phi, 0);
        Ok((D::inst_univ_ty(self, env, &body, &phi)?, l))
    }

    /// [`Conv::tm_ne`] at two `CtxApp` neutrals.
    #[inline(never)]
    fn tm_ne_ctx_app(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::CtxApp { ctx: c1, fun: f1 },
            TmView::CtxApp { ctx: c2, fun: f2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_ctx_app is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        let (w, _) = self.tm_nee_c(env, f1, f2)?;
        let TyView::CtxPi { level, body } = D::view_ty(self, env, &w) else {
            return Err(NC);
        };
        let level = level.clone();
        self.ctx(env, Layer::Prog, c1, c2)?;
        Ok((D::inst_ctx_ty(self, env, &body, c1)?, level))
    }

    /// [`Conv::tm_ne`] at two `TyApp` neutrals.
    #[inline(never)]
    fn tm_ne_ty_app(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::TyApp { arg: t1, fun: f1 },
            TmView::TyApp { arg: t2, fun: f2 },
        ) = (va, vb) else {
            unreachable!("tm_ne_ty_app is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        let (w, _) = self.tm_nee_c(env, f1, f2)?;
        let TyView::TyPi { ctx, arg_level, body_level, body } = D::view_ty(self, env, &w)
        else {
            return Err(NC);
        };
        let body_level = body_level.clone();
        let e_d = env.in_ctx(ctx.clone(), Layer::Prog);
        let (x, y) =
            (D::embed_ty(&e_d, Rc::clone(t1)), D::embed_ty(&e_d, Rc::clone(t2)));
        self.ty(&e_d, &x, &y, arg_level)?;
        Ok((D::inst_tyarg_ty(self, env, &body, t1)?, body_level))
    }

    /// [`Conv::tm_ne`] at two `LetBoxTy` neutrals.
    #[inline(never)]
    fn tm_ne_let_box_ty(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::LetBoxTy {
                motive_level: ml1,
                code_level: cl1,
                ctx: d1,
                motive: m1,
                body: b1,
                scrut: n1,
            },
            TmView::LetBoxTy {
                motive_level: ml2,
                code_level: cl2,
                ctx: d2,
                motive: m2,
                body: b2,
                scrut: n2,
            },
        ) = (va, vb) else {
            unreachable!("tm_ne_let_box_ty is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        self.lev_eq(ml1, ml2)?;
        self.lev_eq(cl1, cl2)?;
        self.ctx(env, Layer::Prog, d1, d2)?;
        self.tm_nee_c(env, n1, n2)?; // inferred □(Δ ⊢ Ty l): ignored
        let code_ty = D::code_ty(env, d1, cl1);
        let e_x = D::push_entry(env, &code_ty, &Level::Zero);
        self.ty(&e_x, m1, m2, ml1)?;
        // Bodies under Ψ, U : Typ_c(Δ, l) at M[box U/x_T].
        let e_u = env.push_global(GlobalBinding::Ty {
            ctx: (*d1).clone(),
            layer: Layer::Code,
            level: (*cl1).clone(),
        });
        let box_u = D::box_ty(&e_u, Rc::new(gty(0, &d1.shift_global(1))));
        let m_u = D::shift_global_ty(self, &e_u, m1, 1)?;
        let body_ty = D::inst_ty(self, &e_u, &e_u, &m_u, std::slice::from_ref(&box_u))?;
        // The bodies are under `Ψ, U`; their captured scopes are not.
        let x = D::under_tele_tm(self, &e_u, b1, 0, 1)?;
        let y = D::under_tele_tm(self, &e_u, b2, 0, 1)?;
        self.tm(&e_u, &x, &y, &body_ty, ml1)?;
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `LetBoxTm` neutrals.
    #[inline(never)]
    fn tm_ne_let_box_tm(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::LetBoxTm {
                motive_level: ml1,
                code_level: cl1,
                ctx: d1,
                ty: t1,
                motive: m1,
                body: b1,
                scrut: n1,
            },
            TmView::LetBoxTm {
                motive_level: ml2,
                code_level: cl2,
                ctx: d2,
                ty: t2,
                motive: m2,
                body: b2,
                scrut: n2,
            },
        ) = (va, vb) else {
            unreachable!("tm_ne_let_box_tm is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        self.lev_eq(ml1, ml2)?;
        self.lev_eq(cl1, cl2)?;
        self.ctx(env, Layer::Prog, d1, d2)?;
        let e_d = env.in_ctx((*d1).clone(), Layer::Prog);
        let (x, y) =
            (D::embed_ty(&e_d, Rc::clone(t1)), D::embed_ty(&e_d, Rc::clone(t2)));
        self.ty(&e_d, &x, &y, cl1)?;
        self.tm_nee_c(env, n1, n2)?; // inferred □(Δ ⊢ T @ l): ignored
        let code_ty = D::code_tm(env, d1, t1, cl1);
        let e_x = D::push_entry(env, &code_ty, &Level::Zero);
        self.ty(&e_x, m1, m2, ml1)?;
        // Bodies under Ψ, u : Trm_c(Δ ⊢ T @ l) at M[box u/x_t].
        let e_u = env.push_global(GlobalBinding::Tm {
            ctx: (*d1).clone(),
            layer: Layer::Code,
            ty: Rc::clone(t1),
            level: (*cl1).clone(),
            body: None,
        });
        let box_u = D::box_tm(&e_u, Rc::new(gtm(0, &d1.shift_global(1))));
        let m_u = D::shift_global_ty(self, &e_u, m1, 1)?;
        let body_ty = D::inst_ty(self, &e_u, &e_u, &m_u, std::slice::from_ref(&box_u))?;
        let x = D::under_tele_tm(self, &e_u, b1, 0, 1)?;
        let y = D::under_tele_tm(self, &e_u, b2, 0, 1)?;
        self.tm(&e_u, &x, &y, &body_ty, ml1)?;
        Ok((D::inst_ty(self, env, env, m1, std::slice::from_ref(n1))?, (*ml1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimCodeTy` neutrals.
    #[inline(never)]
    fn tm_ne_elim_code_ty(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimCodeTy {
                ty_motive_level: al1,
                tm_motive_level: al2,
                motives: am,
                branches: ab,
                code_level: acl,
                ctx: actx,
                scrut: an,
                rec: arec,
            },
            TmView::ElimCodeTy {
                ty_motive_level: bl1,
                tm_motive_level: bl2,
                motives: bm,
                branches: bb,
                code_level: bcl,
                ctx: bctx,
                scrut: bn,
                rec: brec,
            },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_code_ty is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        self.rec_ca(
            env,
            &RecSide {
                l1: al1,
                l2: al2,
                motives: Rc::clone(am),
                branches: Rc::clone(ab),
                rec: arec.clone(),
            },
            &RecSide {
                l1: bl1,
                l2: bl2,
                motives: Rc::clone(bm),
                branches: Rc::clone(bb),
                rec: brec.clone(),
            },
        )?;
        self.lev_eq(acl, bcl)?;
        self.ctx(env, Layer::Prog, actx, bctx)?;
        // Blocked on box (U^δ): compared syntactically. Otherwise the
        // scrutinees are neutral.
        match (
            D::box_ty_payload(self, env, an)?,
            D::box_ty_payload(self, env, bn)?,
        ) {
            (Some(c1), Some(c2)) => match (&*c1, &*c2) {
                (Type::GlobalTy { .. }, Type::GlobalTy { .. }) if c1 == c2 => {}
                _ => return Err(NC),
            },
            (Some(_), None) | (None, Some(_)) => return Err(NC),
            (None, None) => {
                self.tm_nee_c(env, an, bn)?; // inferred □(Δ ⊢ Ty l): ignored
            }
        }
        let t = D::inst_ty_motive(self, env, arec, &am.ty_motive, acl, actx, an)?;
        Ok((t, (*al1).clone()))
    }

    /// [`Conv::tm_ne`] at two `ElimCodeTm` neutrals.
    #[inline(never)]
    fn tm_ne_elim_code_tm(&mut self, env: &Env<'v>, va: &TmView<'_, 'v, D>, vb: &TmView<'_, 'v, D>) -> R<(D::TyC, Level)> {
        let (
            TmView::ElimCodeTm {
                ty_motive_level: al1,
                tm_motive_level: al2,
                motives: am,
                branches: ab,
                code_level: acl,
                ctx: actx,
                ty: aty,
                scrut: an,
                rec: arec,
            },
            TmView::ElimCodeTm {
                ty_motive_level: bl1,
                tm_motive_level: bl2,
                motives: bm,
                branches: bb,
                code_level: bcl,
                ctx: bctx,
                ty: bty,
                scrut: bn,
                rec: brec,
            },
        ) = (va, vb) else {
            unreachable!("tm_ne_elim_code_tm is given its own arm")
        };
        let env = &env.with_layer(Layer::Meta);
        self.rec_ca(
            env,
            &RecSide {
                l1: al1,
                l2: al2,
                motives: Rc::clone(am),
                branches: Rc::clone(ab),
                rec: arec.clone(),
            },
            &RecSide {
                l1: bl1,
                l2: bl2,
                motives: Rc::clone(bm),
                branches: Rc::clone(bb),
                rec: brec.clone(),
            },
        )?;
        self.lev_eq(acl, bcl)?;
        self.ctx(env, Layer::Prog, actx, bctx)?;
        let e_d = env.in_ctx((*actx).clone(), Layer::Prog);
        let (x, y) = (
            D::embed_ty(&e_d, Rc::clone(aty)),
            D::embed_ty(&e_d, Rc::clone(bty)),
        );
        self.ty(&e_d, &x, &y, &Level::succ((*acl).clone()))?;
        match (
            D::box_tm_payload(self, env, an)?,
            D::box_tm_payload(self, env, bn)?,
        ) {
            (Some(c1), Some(c2)) => match (&*c1, &*c2) {
                (Term::GlobalTm { .. }, Term::GlobalTm { .. }) if c1 == c2 => {}
                _ => return Err(NC),
            },
            (Some(_), None) | (None, Some(_)) => return Err(NC),
            (None, None) => {
                self.tm_nee_c(env, an, bn)?; // inferred □(Δ ⊢ T @ l): ignored
            }
        }
        // Conclusion at l₂ (the ch. 04 typing rule; the ch. 06 rule
        // writes l₁, a typo).
        let t = D::inst_tm_motive(
            self,
            env,
            arec,
            &am.tm_motive,
            acl,
            actx,
            aty,
            an,
        )?;
        Ok((t, (*al2).clone()))
    }

    // -- the C_A bundle for neutral recursors -------------------------------

    /// Ch. 06 `C_A`: motive levels, both motives, and all 65 branches, each
    /// branch compared at its instantiated motive type under its ch. 04
    /// telescope (`G_M G_Typ G_Trm`). Branch types and telescope entry
    /// types are built from the *left* side (left-biased, like all
    /// inference here). The telescope tables live in [`crate::rec`],
    /// shared with the type checker.
    ///
    /// The tables produce **raw syntax** scoped in Γ-plus-telescope, which is
    /// then embedded into the domain at the side's own [`Dom::RecCtx`]; only
    /// Γ's length and base reach [`rec::branch_specs`].
    fn rec_ca(
        &mut self,
        env: &Env<'v>,
        a: &RecSide<'_, 'v, D>,
        b: &RecSide<'_, 'v, D>,
    ) -> R {
        self.lev_eq(a.l1, b.l1)?;
        self.lev_eq(a.l2, b.l2)?;

        // G_M: the two motives, each under its scope.
        let motive_specs = rec::motive_specs(a.l1, a.l2);
        let ma = rec::motive_types(&a.motives);
        let mb = rec::motive_types(&b.motives);
        for (spec, (x, y)) in motive_specs.iter().zip(ma.into_iter().zip(mb)) {
            let e = D::push_spec(env, &spec.tele);
            let x = D::embed_ty_at(&a.rec, &e, Rc::clone(x));
            let y = D::embed_ty_at(&b.rec, &e, Rc::clone(y));
            self.ty(&e, &x, &y, &spec.level)?;
        }

        // G_Typ G_Trm: the 65 branches, each at its instantiated motive
        // type under its telescope.
        for (spec, x, y) in branch_table(a, b, env.shape()) {
            let e = D::push_spec(env, &spec.tele);
            let x = D::embed_tm_at(&a.rec, &e, x);
            let y = D::embed_tm_at(&b.rec, &e, y);
            let ty = D::embed_ty_at(&a.rec, &e, Rc::clone(&spec.ty));
            self.tm(&e, &x, &y, &ty, &spec.level)?;
        }
        Ok(())
    }
}

/// [`Conv::rec_ca`]'s 65 branch rows — the spec from the left side, and both
/// sides' branch terms — on the heap. The tables are arrays of 65, and built
/// in `rec_ca`'s own frame they would make it the fattest frame in
/// conversion, standing under every branch comparison's recursion; built here, the
/// frame that holds them returns before the first comparison
/// (docs/kernel/native-depth-budget-design.md §8).
#[inline(never)]
fn branch_table<'v, D: Dom<'v>>(
    a: &RecSide<'_, 'v, D>,
    b: &RecSide<'_, 'v, D>,
    gamma: CtxShape,
) -> Vec<(rec::BranchSpec, Rc<Term>, Rc<Term>)> {
    let specs = rec::branch_specs(&a.motives, a.l1, a.l2, gamma);
    let ba = rec::branch_terms(&a.branches);
    let bb = rec::branch_terms(&b.branches);
    specs.into_iter().zip(ba.into_iter().zip(bb)).map(|(spec, (x, y))| (spec, Rc::clone(x), Rc::clone(y))).collect()
}

impl<'v> Conv<'v, Values> {
    /// [`Conv::ty_root`] over two *descriptions*
    /// (`docs/elaborator/intro-by-type-design.md` §3.3). The reflexivity shortcut and
    /// the cross-head memo are the checker's, on the descriptions
    /// themselves; what reaches here is a miss, and it evaluates both sides
    /// in this query's arena and then runs the ordinary comparison. δ is as
    /// lazy as `ty_root`'s: the evaluation stops at the value machine's own
    /// weak head normal form and `ty_w` decides when to unfold.
    fn ity_root(&mut self, env: &Env<'v>, a: &ITy, b: &ITy, l: &Level) -> R {
        self.spend()?;
        // Two spellings are walked as `ty_root` walks them, so that the one
        // judgment costs the same budget at either entry (the checker's
        // memos judge a kept pair again through this one).
        if let (ITy::Syn(x), ITy::Syn(y)) = (a, b)
            && let (Some(fa), Some(fb)) = (Former::of_type(x), Former::of_type(y))
            && self.lockstep(&mut Under::new(env, false), fa, fb, false)?
        {
            return Ok(());
        }
        let d = env.len;
        let mut wa = dom::values::eval_ity(self, env, a, d, false)?;
        let mut wb = dom::values::eval_ity(self, env, b, d, false)?;
        self.ty_w(env, &mut wa, &mut wb, l)
    }
}

#[cfg(test)]
mod spelled_tests;
