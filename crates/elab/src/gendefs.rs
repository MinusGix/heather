//! Machine-named Ψ **definitions** for generator-emitted artifacts
//! (`issues/generated-term-defs.md`).
//!
//! The kernel has had bodied globals with layer-indexed transparency since
//! `issues/simulate-conversion-cost.md`, and a user `fn` is Ψ-referenced
//! rather than inlined (`lib.rs`'s header). The *generator's own* artifacts
//! were not: route 2b's index measure `μ` was once a whole `elim_Wf` written
//! out afresh in the family type, several times per eliminator arm
//! (`docs/archive/inductive-fording-lowering.md` §14.2 and §14.9, superseded by the
//! `IWf` route), and this module began as the fix; the type codes, record
//! projections and spine codes below followed.
//!
//! The shape is the shape-declaration precedent: **registered once, at
//! declaration time, under a name the surface cannot write, and never edited
//! afterwards.** Emitted terms reference the definition; δ-unfolding at the
//! computing layers recovers exactly the term that used to be inlined, so
//! nothing downstream changes meaning — only size.
//!
//! Two properties make this safe to do blindly:
//!
//! - **The definitions are closed.** An *index* type is unparameterized by
//!   `inductive.rs`'s own rule (a parameterized index is rejected at the
//!   declaration), so its code is closed for every family that can exist. A
//!   declaration's own devices are closed exactly when it has no type
//!   parameters — see [`GeneratedDefsMut::register_ty_code`]'s boundary note.
//! - **Registration is best-effort.** If any piece fails to build or fails
//!   the kernel gate here, nothing is pushed and the emission site falls back
//!   to writing the term out inline, exactly as before. A definition is a
//!   *size* optimization, never a semantic one, so the fallback is the old
//!   behavior verbatim rather than an error at a span the user never wrote.

use std::borrow::Cow;
use heather_kernel::rc::Rc;

use crate::layered::NameMap;

use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::term::{
    CtxBase, GlobalBinding, GlobalVar, LocalCtx, LocalSubst, LocalVar, SubstTail, Term, Type,
};
use heather_syntax::ast::Span;

use crate::inductive::{IdxTy, Inductive};
use crate::stats::decline;
use crate::{Alias, Cx, Elaborator, R, TyVar};
use crate::layered::{Layer as RegistryLayer, Layered, index_hash};
use crate::indexed::IndexedFamilies;
use crate::inductive::Inductives;
use crate::name_lookup::NameLookup;
use crate::module_delta::DeltasMut;
use crate::iwf_family::IwfFamilyMut;

/// The key of a machine-named definition. Keys are **nominal**: a declaration
/// tag plus, where the device is per-constructor, its position. That is what
/// makes the recognizers re-keyable — a reference to `D#fam` is recognized by
/// *being* `D#fam`, not by having its shape.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum GenDef {
    /// `I#icode : Trm_c(· ⊢ Ty l_I)` — the index type's **code**, consumed as
    /// `El (I#icode^δ)` (`docs/inductives/family-type-code-defs-design.md` §1). Keyed by
    /// the *index* type's tag, shared by every family over that index. An
    /// index type is unparameterized by
    /// `inductive.rs`'s own rule, so this has no closedness boundary at all.
    IdxCode(u32),
    /// `D#tycode : Trm_c(· ⊢ Ty l)` — an **unparameterized, unindexed**
    /// declaration's whole lowered type `⟦D⟧`, consumed as `El (D#tycode^δ)`
    /// (`docs/inductives/family-type-code-defs-design.md` §1, dated extension of
    /// 2026-08-12). Keyed by the declaration's tag. Recursive (a `Type::Wf`)
    /// or not (a sum-of-Σs) — both are Θ(n²) and both are copied Θ(arms)
    /// times by the two `match` lowerings.
    ///
    /// See [`GeneratedDefsMut::register_ty_code`] for the boundary.
    TyCode(u32),
    /// `D#tycode_fn : Π(A₁ : Ty l₁)…(v_m : T_m). Ty l :=
    /// λ(A₁ : Ty l₁)…(v_m : T_m). ⌜⟦D<El A₁,…>(v̄)⟧⌝` — a **parameterized or
    /// value-indexed**, unindexed declaration's lowering, abstracted over its
    /// own telescope, consumed as `El l (app(D#tycode_fn^δ; ā))`
    /// (`docs/inductives/per-instantiation-type-codes-design.md` §2). Keyed by the
    /// declaration's tag: one definition per declaration, not one per
    /// instantiation (§2.3).
    ///
    /// The complement of [`GenDef::TyCode`], which names the whole lowering of
    /// the declarations this one cannot reach. Registered at the
    /// **all-parameters-`Ty 0`** level profile and at no other (§2.1); a
    /// higher-level instantiation fails §4.1's guard and keeps the inline
    /// spelling.
    TyCodeFn(u32),
    /// `D#shape : Trm_c(· ⊢ Ty l)` — a **recursive** declaration's `Wf`
    /// **shape component** (the sum-of-Σs with the recursive fields deleted),
    /// consumed as `El (D#shape^δ)` in a `Supf`/`ElimWf`/`Type::Wf` shape slot
    /// (`docs/inductives/wf-shape-code-design.md` §2). Keyed by the declaration's tag.
    ///
    /// Deliberately *not* [`GenDef::TyCode`]: that names `⟦D⟧ = Wf(S). n`
    /// whole, and no reference to the whole can stand in a slot that holds the
    /// **component** — which is exactly why
    /// [[wf-shape-annotation-slots]] outlived the whole-type code round.
    ShapeCode(u32),
    /// `D#arity : Π(x : El (D#shape^δ)). Nat` — the same declaration's `Wf`
    /// **arity term**, λ-abstracted over the shape binder it is scoped under,
    /// consumed as `app(D#arity^δ; x₀)` in an arity slot (design §2).
    ///
    /// A *function*, not a code: the arity slot holds a `Term` in the extended
    /// context, and the only closed thing that can stand there and reduce back
    /// to `n` is an application of a definition to the binder. It is the
    /// larger of the two slots by several times, measured, which is why it is
    /// named at all rather than left as this issue's opening sentence had it.
    ArityFn(u32),
    /// `D#fam : Trm_c(· ⊢ Π(i : I). Ty l)` — a **route-1** indexed
    /// declaration's family function, consumed as `El l (D#fam^δ i)` (design
    /// §6). Keyed by the indexed declaration's tag. Route 1's family *is* a
    /// type-valued eliminator, so unlike route 2b there is one definition and
    /// not two: naming the function names the whole family. Same closedness
    /// boundary as [`GenDef::TyCode`] (§5).
    Fam(u32),
    /// `D#projⱼ : Trm_c(· ⊢ Π(v : ⟦D⟧). Tⱼ)` — a **record**'s `j`-th field
    /// projection, keyed by the record's tag and the field's index
    /// (`issues/theorem-field-projection-oom.md`).
    ///
    /// Unlike its siblings this one is not only a size optimization. `π_j` is
    /// `fst(sndʲ v)`, and every `fst`/`snd` node carries the Σ components at
    /// its level as annotations, so a later field's type — which mentions the
    /// earlier fields — inlines the earlier projections *with their
    /// annotations*, once per occurrence: the term is exponential in the
    /// field index. Naming each projection makes a field's type mention
    /// `D#projᵢ^δ v` (one node) instead, so the walk, the term it produces,
    /// and everything downstream of both stay linear.
    ///
    /// Same closedness boundary as [`GenDef::TyCode`]: only
    /// an unparameterized record, whose lowering is one closed type.
    RecProj(u32, usize),
    /// `D#tailⱼ : Trm_c(· ⊢ Π(v : ⟦D⟧). Σ…)` — the same record's Σ spine past
    /// entry `j`, the companion [`GenDef::RecProj`] is read off
    /// (`issues/theorem-field-projection-oom.md`).
    ///
    /// `π_j` is `fst` of a *tail*, and a raw `sndʲ` tail makes the kernel
    /// re-check the whole spine below it — carrying the whole remaining record
    /// type — once per level above. Naming each tail makes every one of those
    /// checks local: the pair a `fst`/`snd` is taken of has its Σ type
    /// straight out of Ψ. Registered with, and under the same boundary as,
    /// the projections.
    RecTail(u32, usize),
    /// `D#famⱼ : Trm_c(· ⊢ Π(v : ⟦D⟧). Π(x : Fⱼ). Ty l)` — the same record's
    /// Σ **tail family** at entry `j`, as a code
    /// (`issues/theorem-field-projection-oom.md`).
    ///
    /// The annotation every projection and tail node carries is `El` of this,
    /// which is what keeps their gate checks local: a code is checked, not
    /// reduced, so the earlier projections it mentions stay folded until a
    /// conversion actually needs the type behind them.
    RecFam(u32, usize),
    /// `D#payloadₖ : Trm_c(· ⊢ Ty lₖ) := ⌜⟦cₖ⟧⌝` — the `k`-th constructor's
    /// **payload type** of an unparameterized declaration (a recursive one's
    /// `Wf` shape, since `issues/recursive-spine-codes.md`) with at least two
    /// constructors, consumed as `El (D#payloadₖ^δ)` in the
    /// `Inl`/`Inr` annotations of a constructor value and in a `Case`'s
    /// component slots (`issues/inductive-spelling-codes-nonrecursive.md`).
    /// Keyed by the declaration's tag and the constructor's position.
    ///
    /// The shape-code round rejected this key for **recursive** declarations
    /// on measurement (docs/inductives/wf-shape-code-design.md §5.1: their payloads'
    /// mass is embedded field types `TyCode` already names). A flat sum is
    /// different in kind: it has no `Wf` and no `D#shape`, so without these
    /// the only name it has is the whole type, and every `inl`/`inr` level
    /// below the whole writes its suffix sum out — Θ(n²) per literal.
    /// (2026-10-03: a recursive declaration's shape now takes them too, and
    /// `D#shape` is spelled over them — the §5.1 rejection was about the
    /// payloads' field mass, not the `inl`/`inr` suffix sums, which only
    /// these name.)
    PayloadCode(u32, usize),
    /// `D#suffixₖ : Trm_c(· ⊢ Ty l) := L^δ + R^δ` — the same declaration's
    /// `+` node `k + 1` (`Spine::nodes[k + 1]`, preorder, `crate::sum_layout`),
    /// spelled over the names of its own two sides (each a `D#payload` or
    /// another `D#suffix`) so that each level of an injection costs the
    /// kernel one δ and a syntactic comparison. One per `+` but the whole
    /// sum, which is never a side: on the right-nested layout `D#suffixₖ` is
    /// the suffix sum past constructor `k`, the name's origin.
    SuffixCode(u32, usize),
    /// `D#canon : Π(A₁ : Ty 0)…(v_m : T_m). Π(t : W₀). Ty lw` — a **tier-2**
    /// declaration's leaf predicate (`docs/inductives/inductive-tier2-w-lowering.md`
    /// §2.4, §5), abstracted over the declaration's telescope and the tree,
    /// consumed as `El (app(D#canon^δ; ā, t))` in the second component of
    /// `⟦D⟧ = Σ(t : W₀). El(canon t)`. Keyed by the declaration's tag.
    ///
    /// Unlike every key above, this one is not an emission respelling: the
    /// tier-2 lowering **is** spelled with it (`lower_instance_w`), because
    /// nothing reads the leaf predicate structurally — every reader takes
    /// `⟦D⟧` apart at the `Σ` and the `W` and reuses the second component as
    /// it found it. Inline, the predicate is nearly all of `⟦D⟧`'s mass, and
    /// every `fst`/`snd`/pair annotation of a tier-2 value carries it.
    /// Registered at the all-type-parameters-`Ty 0` profile, as
    /// [`GenDef::TyCodeFn`] is; another profile keeps the inline spelling.
    WCanon(u32),
    /// `D#mshape : Π(A₁ : Ty 0)…(v_m : T_m). Π(i : I). Ty ls` — a `codata`
    /// declaration's shape at index `i` (`docs/inductives/codata-named-signature-design.md`),
    /// consumed as `El (app(D#mshape^δ; ā, i))` in the `M`'s shape slot.
    /// Like [`GenDef::WCanon`] the lowering **is** spelled with it: the
    /// structural readers unfold it (`codata.rs`'s `MParts::read`).
    MShape(u32),
    /// `D#mpos : Π…. Π(i : I). Π(s : El(D#mshape ā i)). Ty lp` — the
    /// positions, the `M`'s position slot.
    MPos(u32),
    /// `D#mnext : Π…. Π(i : I)(s : …)(p : El(D#mpos ā i s)). I` — the child
    /// index of an indexed declaration (an unindexed one has `⟨⟩`).
    MNext(u32),
    /// `D#iarity : Π…. Π(x : S). Nat` — an `IWf`-route family's arity, the
    /// signature's `n` (`docs/inductives/iwf-named-signature-design.md`). Like
    /// [`GenDef::MShape`] the lowering is spelled with it.
    IArity(u32),
    /// `D#iout : Π…. Π(x : S). I` — the same family's output index `o`.
    IOut(u32),
    /// `D#ichild : Π…. Π(x : S)(i : Fin(D#iarity ā x)). I` — its child
    /// index `c`.
    IChild(u32),
    /// `D#idnth : Π…. Π(a : S)(cs : DVec(…))(i : Fin(D#iarity ā a)).
    /// IWf(…)(D#ichild ā a i)` — the `i`th child of a children tuple, the
    /// `dnth` the step telescope's ih type is spelled with.
    IDnth(u32),
}

impl GenDef {
    /// The nominal tag the definition is keyed by: its declaration's, or its
    /// index type's for the index devices.
    pub(crate) fn tag(&self) -> u32 {
        match *self {
            GenDef::IdxCode(t) | GenDef::TyCode(t) | GenDef::TyCodeFn(t) | GenDef::ShapeCode(t)
            | GenDef::ArityFn(t) | GenDef::Fam(t) | GenDef::RecProj(t, _) | GenDef::RecTail(t, _)
            | GenDef::RecFam(t, _) | GenDef::PayloadCode(t, _) | GenDef::SuffixCode(t, _) | GenDef::WCanon(t)
            | GenDef::MShape(t) | GenDef::MPos(t) | GenDef::MNext(t) | GenDef::IArity(t)
            | GenDef::IOut(t) | GenDef::IChild(t) | GenDef::IDnth(t) => t,
        }
    }

    /// The machine name, for diagnostics only — `#` is unwritable at the
    /// surface, the same convention `skeleton_of` uses.
    pub(crate) fn name(&self, owner: &str) -> String {
        match self {
            GenDef::IdxCode(_) => format!("{owner}#icode"),
            GenDef::TyCode(_) => format!("{owner}#tycode"),
            GenDef::TyCodeFn(_) => format!("{owner}#tycode_fn"),
            GenDef::ShapeCode(_) => format!("{owner}#shape"),
            GenDef::ArityFn(_) => format!("{owner}#arity"),
            GenDef::Fam(_) => format!("{owner}#fam"),
            GenDef::RecProj(_, j) => format!("{owner}#proj{j}"),
            GenDef::RecTail(_, j) => format!("{owner}#tail{j}"),
            GenDef::RecFam(_, j) => format!("{owner}#fam{j}"),
            GenDef::PayloadCode(_, k) => format!("{owner}#payload{k}"),
            GenDef::SuffixCode(_, k) => format!("{owner}#suffix{k}"),
            GenDef::WCanon(_) => format!("{owner}#canon"),
            GenDef::MShape(_) => format!("{owner}#mshape"),
            GenDef::MPos(_) => format!("{owner}#mpos"),
            GenDef::MNext(_) => format!("{owner}#mnext"),
            GenDef::IArity(_) => format!("{owner}#iarity"),
            GenDef::IOut(_) => format!("{owner}#iout"),
            GenDef::IChild(_) => format!("{owner}#ichild"),
            GenDef::IDnth(_) => format!("{owner}#idnth"),
        }
    }
}

/// [`GeneratedDefsMut::register_ty_code_fn`]'s definition at one level profile:
/// the open template and its level, the type arguments it was lowered at,
/// and the closed statement, its level and body.
struct CodeFnAt {
    template: Type,
    l: Level,
    targs: Vec<(Type, Level)>,
    ty: Type,
    ty_level: Level,
    body: Term,
}

/// The guard copies of one declaration's `Wf` slot pair
/// (`docs/inductives/wf-shape-code-design.md` §2.3).
#[derive(Clone)]
pub(crate) struct WfSlots {
    /// The shape as `lower_instance` writes it: the raw sum-of-Σs.
    pub(crate) shape: Rc<Type>,
    /// The shape as a *decode* of the whole-type code writes it —
    /// `El ⌜S⌝`, the lazy reduct of `El (D#tycode^δ)`
    /// (`reduce.rs`'s `TmWf` rule). A value built at a **respelled expected
    /// type** arrives with this spelling and no other, which is why the guard
    /// takes two copies and not one: with only the inline copy the whole
    /// constructor-value site — the one the measurement put first — declines
    /// silently. Measured: statements did not move at all until this was
    /// added.
    pub(crate) shape_decoded: Rc<Type>,
    /// The arity term, identical under both spellings (`code_of` keeps a
    /// term slot verbatim, and the decode hands it back unchanged).
    pub(crate) arity: Rc<Term>,
    /// The declaration's level, which is also its shape's.
    pub(crate) level: Level,
}

/// The guard copy of one parameterized or value-indexed declaration's code
/// function (`docs/inductives/per-instantiation-type-codes-design.md` §2.2): the **open
/// template** the body was quoted from, and the definition's own statement.
///
/// The template is what §4.1 hole-matches an inline instantiation against, and
/// the statement is what a use site walks to build the application spine — its
/// `Π` domains are the arguments' types (dependent in general: a value
/// parameter's type may mention an earlier parameter), so one entry answers
/// both "is this that declaration's lowering" and "what does the spine
/// annotate with".
#[derive(Clone)]
pub(crate) struct TyCodeFn {
    /// `⟦D<El A₁,…>(v̄)⟧` under the definition's own binders.
    pub(crate) template: Rc<Type>,
    /// `Π(A₁ : Ty l₁)…(v_m : T_m). Ty l`, closed.
    pub(crate) stmt: Rc<Type>,
    /// The parameter level profile the definition was registered at — all
    /// `Ty 0` today (§2.1), kept explicit so widening is a data change.
    pub(crate) param_levels: Vec<Level>,
    /// The instantiation's own level.
    pub(crate) level: Level,
}

/// The state of §4.1's positional hole-match: which argument each template
/// hole recovered, and the scoping the subject's own position imposes on it.
///
/// Positional, never a scan, which is `issues/tag-types-collide-with-lowerings.md`
/// answered by construction — a declaration's tag Σ is compared for *equality*
/// against the template's own tag Σ at the position the template puts it, so
/// no payload can be mistaken for a tag digit and no tag digit for a payload.
/// A type parameter and a value parameter may be spelled with the same index
/// at their own depths and are never confused, because they are matched by
/// position in the template and live in different sorts of slot.
struct Holes<'a> {
    /// The registry, for [`Holes::see_through`], and the scratch width the
    /// subject is scoped under.
    el: &'a Elaborator,
    g: u32,
    /// The definition's whole telescope, and how much of it is type
    /// parameters — the template spells parameter `i` as `Var(total - 1 - i)`
    /// at its own base depth.
    total: u32,
    np: u32,
    /// A type parameter's recovered argument, **as a code** and never as a
    /// `Type` (`docs/elaborator/telescoped-record-projections-design.md` §2.3). The same
    /// parameter is hit in a type slot (`El (Var i)` against the subject's
    /// `El c`, or against a literal former) and in a term slot (`Var i`
    /// against the subject's `c`, which is what a lowering inherited from
    /// another declaration's spine spells it as), and `Nat` and `El ⌜Nat⌝`
    /// disagree syntactically. Recovering the code makes the two slots one by
    /// construction; the *type* the emission of the argument needs is
    /// `decode_deep (El l c)` and is derived once, in [`GeneratedDefs::instance_match`].
    types: Vec<Option<Rc<Term>>>,
    values: Vec<Option<Rc<Term>>>,
    /// Whether the walk reads through the checked constructor values
    /// (`pair@`, `inl@`, `inr@`). Only a case split's fold asks
    /// ([`DeclAttempt::folding_for_motive`]): every other reader's answers
    /// were settled without it, and the runtime generator's accessor lookup
    /// is one that a newly named instance moves.
    constructor_values: bool,
    /// True when the single-pass match took an arm that could diverge from
    /// substituting the recovered arguments into the template (e.g. a
    /// fallback `==` or template-side `see_through`/`decoded` over a subtree
    /// that still mentions template holes, a level mismatch on a type-hole
    /// `El`, or two occurrences of a type hole reconciled via
    /// `agree_as_codes`). When false, the first pass has already verified the
    /// identity check without materializing `instance_of_template` or running
    /// a second `Holes::ty` walk.
    needs_proof: bool,
    /// The **first** shape the walk stopped on, as a `template/subject` former
    /// pair, for the decline listing.
    ///
    /// A decline here is silent and looks exactly like a device that fired and
    /// lost (§13.10), and "hole-match" on its own says only that; what a
    /// reader needs is *which former* the matcher does not descend into,
    /// because that is the next line of §2.2's list. Two `&'static str`s and a
    /// write on the first failure — no formatting, no allocation, and nothing
    /// at all unless the listing asked.
    why: Option<(&'static str, &'static str)>,
}

/// The former name of a type, for [`Holes::why`].
fn ty_former(t: &Type) -> &'static str {
    match t {
        Type::Nat => "Nat",
        Type::Ty(_) => "Ty",
        Type::El { .. } => "El",
        Type::Pi { .. } => "Pi",
        Type::Sigma { .. } => "Sigma",
        Type::Sum { .. } => "Sum",
        Type::Unit { .. } => "Unit",
        Type::Empty { .. } => "Empty",
        Type::Vec { .. } => "Vec",
        Type::Wf { .. } => "Wf",
        Type::W { .. } => "W",
        Type::Id { .. } => "Id",
        Type::SEq { .. } => "SEq",
        _ => "other-ty",
    }
}

/// `El^l ⌜∥A∥⌝` decoded one step to `∥El^l A∥`, as the kernel's
/// `step_type` does; `None` for anything else.
fn squash_decoded(t: &Type) -> Option<Type> {
    let Type::El { tm, .. } = t else { return None };
    let Term::TmSquash { level, ty } = &**tm else { return None };
    Some(Type::Squash {
        level: level.clone(),
        ty: Rc::new(Type::El { level: level.clone(), tm: Rc::clone(ty) }),
    })
}

/// The former name of a term, for [`Holes::why`].
fn tm_former(t: &Term) -> &'static str {
    match t {
        Term::Var(_) => "Var",
        Term::GlobalTm { .. } => "Global",
        Term::App { .. } | Term::AppAt { .. } => "App",
        Term::Lam { .. } => "Lam",
        Term::Fst { .. } | Term::FstAt { .. } => "Fst",
        Term::Snd { .. } | Term::SndAt { .. } => "Snd",
        Term::Pair { .. } | Term::PairAt { .. } => "Pair",
        Term::Zero | Term::Succ(_) => "Num",
        Term::TmTy(_) => "TmTy",
        Term::TmNat => "TmNat",
        Term::Case { .. } => "Case",
        Term::TmPi { .. } => "TmPi",
        Term::TmSigma { .. } => "TmSigma",
        Term::TmSum { .. } => "TmSum",
        Term::TmId { .. } => "TmId",
        Term::TmVec { .. } => "TmVec",
        Term::TmWf { .. } => "TmWf",
        Term::TmM { .. } => "TmM",
        Term::TmDVec { .. } => "TmDVec",
        Term::TmIWf { .. } => "TmIWf",
        _ => "other-tm",
    }
}

impl Holes<'_> {
    /// The registry's **inline** copy behind `El (D#tycode^δ)` or
    /// `El (app(D#tycode_fn^δ; ā))`, and `None` for everything else — the
    /// recognizer seeing through a *name*
    /// (`docs/elaborator/closed-argument-and-parameter-domain-spelling-design.md` §3).
    ///
    /// Reached only where the two sides already differ at a node, so the fast
    /// path never pays for it, and what it materializes is the copy step 2 was
    /// going to build anyway. Seeing through a **quote** is not the same
    /// sentence and is not here: §5.2 built it and measured a stack overflow,
    /// because a quote can be a multi-megabyte literal while a reference
    /// unspells to the copy the walk was already comparing.
    fn see_through(&self, ty: &Type) -> Option<Type> {
        self.el.unspell_here(ty)
    }

    /// [`Self::see_through`] at a **code**: the inline copy a code reference
    /// names, quoted again via `code_of_rc_root` so cached `Rc<Type>`s hit
    /// `CODE_CACHE` and return a canonical `Rc<Term>`.
    fn see_through_code(&self, t: &Term) -> Option<Rc<Term>> {
        let ty = self.el.unspell_code_here_rc(t)?;
        crate::code::code_of_rc_root(&ty)
    }

    /// Whether two codes recovered for one hole are two spellings of one type,
    /// and which of them to keep.
    ///
    /// The **reference** is kept: that is what the reference carries, what the
    /// emitted argument becomes anyway (`instance_match` re-derives it as
    /// `code_of(emit_ty(decode_deep(El l c)))`, which gives the reference from
    /// either input), and what step 2's copy is then spelled with. When
    /// neither side is a reference the two codes are equal and the choice does
    /// not arise.
    fn agree_as_codes(&self, a: &Rc<Term>, b: &Rc<Term>) -> Option<Rc<Term>> {
        let ia = self.see_through_code(a);
        let ib = self.see_through_code(b);
        let lhs = ia.as_ref().unwrap_or(a);
        let rhs = ib.as_ref().unwrap_or(b);
        (Rc::ptr_eq(lhs, rhs) || *lhs == *rhs)
            .then(|| if ia.is_some() { Rc::clone(a) } else { Rc::clone(b) })
    }

    /// Which parameter, if any, a template variable at walk depth `md` is.
    fn hole(&self, v: u32, md: u32) -> Option<u32> {
        (v >= md && v - md < self.total).then(|| self.total - 1 - (v - md))
    }

    /// Record the first decline and answer `None`, which is what every
    /// caller does with it.
    /// A checked intro form's optional annotation: both absent, or both
    /// present and matching.
    fn annotation(&mut self, template: &Option<Rc<Type>>, subject: &Option<Rc<Type>>, md: u32) -> Option<()> {
        match (template, subject) {
            (None, None) => Some(()),
            (Some(a), Some(b)) => self.ty_rc(a, b, md),
            _ => self.stop("annotation", "one-side"),
        }
    }

    fn stop(&mut self, t: &'static str, s: &'static str) -> Option<()> {
        if self.why.is_none() {
            self.why = Some((t, s));
        }
        None
    }

    /// Place type parameter `i`'s code, or check it against what an earlier
    /// occurrence placed. One entry point for both slots, which is the whole
    /// content of §2.3.
    fn place_ty(&mut self, i: u32, code: Rc<Term>) -> Option<()> {
        if let Some(prev) = &self.types[i as usize] {
            if Rc::ptr_eq(prev, &code) || *prev == code {
                return Some(());
            }
            // A **closed** argument is spelled two ways inside one lowering: a
            // binder's type is a structural read and keeps the inline
            // lowering, while the same type as an application's type argument
            // went through the emission chokepoint and is a reference (§2 of
            // `docs/elaborator/closed-argument-and-parameter-domain-spelling-design.md`).
            // Two codes for one hole agree when their inline copies do.
            if let Some(keep) = self.agree_as_codes(prev, &code) {
                self.types[i as usize] = Some(keep);
                self.needs_proof = true;
                return Some(());
            }
            return self.stop("type-hole", "two-occurrences-disagree");
        }
        self.types[i as usize] = Some(code);
        Some(())
    }

    /// [`Self::ty`] when `subject` is already behind an `Rc`: at `md == 0` a
    /// type hole quotes `subject` via `code_of_rc_root` (hitting `CODE_CACHE`
    /// at the root and preserving canonical `Rc<Term>` pointer identity).
    #[inline]
    fn ty_rc(&mut self, template: &Rc<Type>, subject: &Rc<Type>, md: u32) -> Option<()> {
        let has_holes = self.total > 0 && heather_kernel::subst::local_bound_ty(template) > md;
        if !has_holes && Rc::ptr_eq(template, subject) {
            return Some(());
        }
        if md == 0
            && let Type::El { level: l1, tm } = &**template
            && let Term::Var(LocalVar(v)) = &**tm
            && let Some(i) = self.hole(*v, 0)
            && i < self.np
        {
            if matches!(&**subject, Type::El { level: l2, .. } if l1 != l2) {
                self.needs_proof = true;
            }
            let Some(code) = crate::code::code_of_rc_root(subject) else {
                return self.stop("hole", "not-quotable");
            };
            return self.place_ty(i, code);
        }
        self.ty_with(template, subject, md, has_holes)
    }

    /// `template` against `subject`, both `md` binders inside their own
    /// scopes. Every occurrence of a hole must agree, and everything outside
    /// a hole must be syntactically identical, levels included.
    fn ty(&mut self, template: &Type, subject: &Type, md: u32) -> Option<()> {
        self.ty_with(template, subject, md, self.total > 0)
    }

    fn ty_with(&mut self, template: &Type, subject: &Type, md: u32, has_holes: bool) -> Option<()> {
        if let Type::El { level: l1, tm } = template
            && let Term::Var(LocalVar(v)) = &**tm
            && let Some(i) = self.hole(*v, md)
            && i < self.np
        {
            if matches!(subject, Type::El { level: l2, .. } if l1 != l2) {
                self.needs_proof = true;
            }
            let code = if md == 0 {
                let Some(code) = crate::code::code_of_to_rc(subject) else {
                    return self.stop("hole", "not-quotable");
                };
                code
            } else {
                let Some(here) = strengthened_ty(subject, md) else {
                    return self.stop("hole", "escapes-binder");
                };
                let Some(code) = crate::code::code_of_to_rc(&here) else {
                    return self.stop("hole", "not-quotable");
                };
                code
            };
            return self.place_ty(i, code);
        }
        match (template, subject) {
            (
                Type::Sum { lhs: a1, rhs: b1, lhs_level: l1, rhs_level: r1 },
                Type::Sum { lhs: a2, rhs: b2, lhs_level: l2, rhs_level: r2 },
            ) => {
                (l1 == l2 && r1 == r2).then_some(())?;
                self.ty_rc(a1, a2, md)?;
                self.ty_rc(b1, b2, md)
            }
            (
                Type::Sigma { fst: a1, snd: b1, fst_level: l1, snd_level: r1 },
                Type::Sigma { fst: a2, snd: b2, fst_level: l2, snd_level: r2 },
            ) => {
                (l1 == l2 && r1 == r2).then_some(())?;
                self.ty_rc(a1, a2, md)?;
                self.ty_rc(b1, b2, md + 1)
            }
            (
                Type::Pi { dom: a1, cod: b1, dom_level: l1, cod_level: r1 },
                Type::Pi { dom: a2, cod: b2, dom_level: l2, cod_level: r2 },
            ) => {
                (l1 == l2 && r1 == r2).then_some(())?;
                self.ty_rc(a1, a2, md)?;
                self.ty_rc(b1, b2, md + 1)
            }
            (
                Type::Squash { level: l1, ty: a1 },
                Type::Squash { level: l2, ty: a2 },
            ) => {
                (l1 == l2).then_some(())?;
                self.ty_rc(a1, a2, md)
            }
            (
                Type::Wf { shape: s1, arity: _, level: v1 },
                Type::Wf { shape: s2, arity: _, level: v2 },
            ) => {
                // The arity is a term under the shape's binder and a function
                // of the shape; the re-lowering derives it, so declining to
                // descend costs nothing and matching it would be a second
                // syntax to keep in step (§4.1).
                (v1 == v2).then_some(())?;
                self.ty_rc(s1, s2, md)
            }
            (
                Type::Vec { elem: e1, len: n1, level: v1 },
                Type::Vec { elem: e2, len: n2, level: v2 },
            ) => {
                (v1 == v2).then_some(())?;
                self.tm_rc(n1, n2, md)?;
                self.ty_rc(e1, e2, md)
            }
            // A tier-2 lowering (docs/inductives/inductive-tier2-w-lowering.md): the
            // positions are scoped under the shape's binder. No declaration
            // with a registered code function lowers onto `W` today, so this
            // is reached from [`Elaborator::constructor_spelling`]'s computed
            // template (issues/higher-kinded-classes.md).
            (
                Type::W { shape: s1, pos: p1, shape_level: l1, pos_level: r1 },
                Type::W { shape: s2, pos: p2, shape_level: l2, pos_level: r2 },
            ) => {
                (l1 == l2 && r1 == r2).then_some(())?;
                self.ty_rc(s1, s2, md)?;
                self.ty_rc(p1, p2, md + 1)
            }
            (
                Type::Id { ty: t1, lhs: a1, rhs: b1, level: v1 },
                Type::Id { ty: t2, lhs: a2, rhs: b2, level: v2 },
            )
            | (
                Type::SEq { ty: t1, lhs: a1, rhs: b1, level: v1 },
                Type::SEq { ty: t2, lhs: a2, rhs: b2, level: v2 },
            ) if std::mem::discriminant(template) == std::mem::discriminant(subject) => {
                (v1 == v2).then_some(())?;
                self.ty_rc(t1, t2, md)?;
                self.tm_rc(a1, a2, md)?;
                self.tm_rc(b1, b2, md)
            }
            (Type::El { tm: c1, level: v1 }, Type::El { tm: c2, level: v2 }) => {
                (v1 == v2).then_some(())?;
                self.tm_rc(c1, c2, md)
            }
            // A codata field (`docs/inductives/codata-named-signature-design.md` §4): the
            // signature's components under their binders, then the index.
            // Named signatures make these the `El (D#mshape ā i)` spines the
            // `El` arm reads.
            (Type::M { sig: g1, index: j1 }, Type::M { sig: g2, index: j2 }) => {
                (g1.level == g2.level && g1.pos_level == g2.pos_level && g1.idx_level == g2.idx_level)
                    .then_some(())?;
                self.ty_rc(&g1.idx, &g2.idx, md)?;
                self.ty_rc(&g1.shape, &g2.shape, md + 1)?;
                self.ty_rc(&g1.pos, &g2.pos, md + 2)?;
                self.tm_rc(&g1.next, &g2.next, md + 3)?;
                self.tm_rc(j1, j2, md)
            }
            (a, b) => {
                if a == b {
                    if has_holes {
                        self.needs_proof = true;
                    }
                    return Some(());
                }
                // The former-mismatch arm, and the only place §3's relation is
                // consulted: the subject first, then the template. Every arm
                // above is untouched, so nothing that matches today matches
                // differently. `hole-match-Wf/El`, `Sigma/El` and `Sum/El` are
                // one relation seen at three formers and leave together (§3.1).
                if let Some(seen) = self.see_through(b) {
                    return self.ty_with(a, &seen, md, has_holes);
                }
                if let Some(seen) = self.see_through(a) {
                    if has_holes {
                        self.needs_proof = true;
                    }
                    return self.ty_with(&seen, b, md, has_holes);
                }
                // The same component, **quoted** rather than named
                // (`docs/elaborator/instance-match-quote-arm-design.md` §1): `El «Nat»`
                // against the primitive the binder spells, and `El «Σ…»`
                // against the inline Σ it denotes — one relation at two
                // depths. `Nat` has no name to take, so the arm above cannot
                // reach it in principle.
                //
                // **One head step, never `decode_deep`** (§2). The refuted
                // unbounded arm materialized the whole literal at every
                // mismatch node and overflowed the stack on a
                // multi-megabyte quote; [`crate::inductive::decoded`] is the
                // kernel's own `step_type` at the head, O(1) per node, and
                // the components below stay quoted until the walk reaches
                // them. What bounds the walk that follows is the
                // **template** — a declaration's own lowering — because the
                // two sides descend in lockstep.
                if let Cow::Owned(seen) = crate::inductive::decoded(b) {
                    return self.ty_with(a, &seen, md, has_holes);
                }
                if let Cow::Owned(seen) = crate::inductive::decoded(a) {
                    if has_holes {
                        self.needs_proof = true;
                    }
                    return self.ty_with(&seen, b, md, has_holes);
                }
                // `El ⌜∥A∥⌝` against `∥A∥`: the same one head step, which
                // `decoded` leaves to the kernel. Read here alone, where a
                // record with a squashed field meets its own lowering; the
                // shared decode also feeds emitted annotations, whose
                // spelling of a squash `known` matches hypotheses by.
                if let Some(seen) = squash_decoded(b) {
                    return self.ty_with(a, &seen, md, has_holes);
                }
                if let Some(seen) = squash_decoded(a) {
                    if has_holes {
                        self.needs_proof = true;
                    }
                    return self.ty_with(&seen, b, md, has_holes);
                }
                self.stop(ty_former(a), ty_former(b))
            }
        }
    }

    /// A **term** slot of the template: a parameter's hole, the two formers a
    /// parameter hides behind, a closed global, or syntax that must match
    /// exactly.
    ///
    /// The matcher may be as incomplete as convenient and can never be wrong
    /// — [`GeneratedDefs::instance_match`]'s step 2 requires the template *at the
    /// recovered arguments* to be the subject syntactically — so each arm
    /// below is a decline turned into a match and never an answer that has to
    /// be argued for. What is *not* free is leaving one out: the decline is
    /// today's inline spelling, and a device that names some declarations and
    /// not others is a regression rather than a small win
    /// (`docs/elaborator/telescoped-record-projections-design.md` §2.4).
    #[inline]
    fn place_tm_hole(&mut self, i: u32, here: Rc<Term>) -> Option<()> {
        // A **type** parameter met in a term slot: its code (§2.3). The
        // template spells `T` as `El (Var i)` where a type stands and as
        // the bare `Var i` — its code — inside the `app(list_len; …)` and
        // `app(Le; …)` spines it inherits from another declaration, and
        // the subject carries the argument's code there.
        if i < self.np {
            return self.place_ty(i, here);
        }
        let slot = (i - self.np) as usize;
        if let Some(prev) = &self.values[slot] {
            if Rc::ptr_eq(prev, &here) || *prev == here {
                return Some(());
            }
            return self.stop("value-hole", "two-occurrences-disagree");
        }
        self.values[slot] = Some(here);
        Some(())
    }

    #[inline]
    fn tm_rc(&mut self, template: &Rc<Term>, subject: &Rc<Term>, md: u32) -> Option<()> {
        let has_holes = self.total > 0 && heather_kernel::subst::local_bound(template) > md;
        if !has_holes && Rc::ptr_eq(template, subject) {
            return Some(());
        }
        if md == 0
            && let Term::Var(LocalVar(v)) = &**template
            && let Some(i) = self.hole(*v, 0)
        {
            return self.place_tm_hole(i, Rc::clone(subject));
        }
        self.tm_with(template, subject, md, has_holes)
    }

    fn tm_with(&mut self, template: &Term, subject: &Term, md: u32, has_holes: bool) -> Option<()> {
        if let Term::Var(LocalVar(v)) = template
            && let Some(i) = self.hole(*v, md)
        {
            let Some(here) = strengthened_tm(subject, md) else {
                return self.stop("hole", "escapes-binder");
            };
            return self.place_tm_hole(i, Rc::new(here));
        }
        match (template, subject) {
            // A **closed** global — a `GlobalTm` substituting nothing — is
            // the same constant wherever it stands: the index is the whole
            // content. Its empty substitution records nothing about the
            // context it sits in, so the template's copy (in the telescope)
            // and the subject's (at the use site) are one spelling
            // (`issues/empty-substitution-tail-decoration.md`; while the tail
            // recorded a length this arm had to look past it, §2.1).
            (
                Term::GlobalTm { var: v1, subst: s1 },
                Term::GlobalTm { var: v2, subst: s2 },
            ) if s1.terms.is_empty()
                && s2.terms.is_empty()
                && matches!(s1.tail, SubstTail::Empty)
                && matches!(s2.tail, SubstTail::Empty) =>
            {
                (v1 == v2).then_some(())
            }
            // §2.2: the two formers a parameter hides behind in every
            // declaration of `lib/std` and `lib/std/parser`. `Certified`'s
            // `begin` occurs only as `begin.offset` and its `relation` only
            // applied; `Exists`'s `P` only as `P(witness)`. Neither is ever
            // bare, so without these arms neither is ever placed. Each
            // further former would be another decline, never a wrong answer,
            // so the set stays the measured one.
            (
                Term::App {
                    fun: f1,
                    dom_level: dl1,
                    cod_level: cl1,
                    dom: d1,
                    cod: c1,
                    arg: a1,
                },
                Term::App {
                    fun: f2,
                    dom_level: dl2,
                    cod_level: cl2,
                    dom: d2,
                    cod: c2,
                    arg: a2,
                },
            ) => {
                (dl1 == dl2 && cl1 == cl2).then_some(())?;
                self.tm_rc(f1, f2, md)?;
                self.ty_rc(d1, d2, md)?;
                // The codomain binds the argument.
                self.ty_rc(c1, c2, md + 1)?;
                self.tm_rc(a1, a2, md)
            }
            // `app@` on either side (docs/elaborator/app-by-head-type-design.md §6.2):
            // no annotation, so head and argument are all there is to place
            // a hole in, and an `app` against it is the same former.
            (a, b) if crate::spelling::is_app(a) && crate::spelling::is_app(b) => {
                let (f1, a1) = crate::spelling::app_of(a)?;
                let (f2, a2) = crate::spelling::app_of(b)?;
                self.tm_rc(f1, f2, md)?;
                self.tm_rc(a1, a2, md)
            }
            (
                Term::Fst {
                    fst_level: fl1,
                    snd_level: sl1,
                    fst_ty: f1,
                    snd_ty: s1,
                    pair: p1,
                },
                Term::Fst {
                    fst_level: fl2,
                    snd_level: sl2,
                    fst_ty: f2,
                    snd_ty: s2,
                    pair: p2,
                },
            )
            | (
                Term::Snd {
                    fst_level: fl1,
                    snd_level: sl1,
                    fst_ty: f1,
                    snd_ty: s1,
                    pair: p1,
                },
                Term::Snd {
                    fst_level: fl2,
                    snd_level: sl2,
                    fst_ty: f2,
                    snd_ty: s2,
                    pair: p2,
                },
            ) if std::mem::discriminant(template) == std::mem::discriminant(subject) => {
                (fl1 == fl2 && sl1 == sl2).then_some(())?;
                self.ty_rc(f1, f2, md)?;
                // The Σ's tail binds the first component.
                self.ty_rc(s1, s2, md + 1)?;
                self.tm_rc(p1, p2, md)
            }
            // The checked projections, `fst@`/`snd@` (docs/elaborator/intro-by-type-design.md):
            // a record type whose parameter its fields read through a
            // projection — `U(x)` with `ok: x.k = v` — carries the parameter
            // under one, and without this arm the parameter is never placed
            // and the instance spells as the bare name
            // (issues/implicit-from-record-parameter-type.md). Same spelling
            // on both sides only: step 2's walk is syntactic.
            (Term::FstAt { pair: p1 }, Term::FstAt { pair: p2 })
            | (Term::SndAt { pair: p1 }, Term::SndAt { pair: p2 }) => self.tm_rc(p1, p2, md),
            // The checked constructor values, `inr@`/`pair@`: a field that
            // states what a call returns, `ec: st3(b) = Some(out)`, carries
            // the parameter inside one, and without these arms that
            // record's instances are never named, so a case split abstracts
            // inside its lowering
            // (issues/named-match-third-level-kernel-rejects.md). Read for
            // that fold alone ([`Holes::constructor_values`]).
            (Term::PairAt { ty: t1, fst: f1, snd: s1 }, Term::PairAt { ty: t2, fst: f2, snd: s2 })
                if self.constructor_values =>
            {
                self.annotation(t1, t2, md)?;
                self.tm_rc(f1, f2, md)?;
                self.tm_rc(s1, s2, md)
            }
            (Term::InlAt { ty: t1, val: v1 }, Term::InlAt { ty: t2, val: v2 })
            | (Term::InrAt { ty: t1, val: v1 }, Term::InrAt { ty: t2, val: v2 })
                if self.constructor_values
                    && std::mem::discriminant(template) == std::mem::discriminant(subject) =>
            {
                self.annotation(t1, t2, md)?;
                self.tm_rc(v1, v2, md)
            }
            // A tier-2 lowering's positions are a `case` over the shape
            // (docs/inductives/inductive-tier2-w-lowering.md), and a payload type sits
            // in its branch types. The motive and both branches bind the
            // scrutinee's component. Reached from
            // [`Elaborator::constructor_spelling`]'s computed template
            // (issues/higher-kinded-classes.md).
            (
                Term::Case {
                    lhs_level: ll1,
                    rhs_level: rl1,
                    motive_level: ml1,
                    lhs: l1,
                    rhs: r1,
                    motive: m1,
                    case_l: cl1,
                    case_r: cr1,
                    scrut: t1,
                },
                Term::Case {
                    lhs_level: ll2,
                    rhs_level: rl2,
                    motive_level: ml2,
                    lhs: l2,
                    rhs: r2,
                    motive: m2,
                    case_l: cl2,
                    case_r: cr2,
                    scrut: t2,
                },
            ) => {
                (ll1 == ll2 && rl1 == rl2 && ml1 == ml2).then_some(())?;
                self.ty_rc(l1, l2, md)?;
                self.ty_rc(r1, r2, md)?;
                self.ty_rc(m1, m2, md + 1)?;
                self.tm_rc(cl1, cl2, md + 1)?;
                self.tm_rc(cr1, cr2, md + 1)?;
                self.tm_rc(t1, t2, md)
            }
            (a, b) => {
                if a == b {
                    if has_holes {
                        self.needs_proof = true;
                    }
                    return Some(());
                }
                // §3 at the code layer: the same component, quoted. A type
                // argument that went through the chokepoint is `D#tycode^δ`
                // where the binder-type occurrence's code is `TmSum(…)`.
                if let Some(seen) = self.see_through_code(b) {
                    return self.tm_with(a, &seen, md, has_holes);
                }
                if let Some(seen) = self.see_through_code(a) {
                    if has_holes {
                        self.needs_proof = true;
                    }
                    return self.tm_with(&seen, b, md, has_holes);
                }
                self.stop(tm_former(a), tm_former(b))
            }
        }
    }
}

/// `t`, scoped `d` binders inside the subject, as it is scoped outside
/// them (a hole hit `md` binders inside the subject is scoped `md` deeper
/// than the reference that will carry it); `None` when it mentions any of
/// the innermost `d`.
///
/// The kernel's inverse shift, which keeps the strengthened copies of one
/// node one node across a declaration's calls (`ShiftMemoScope`). A
/// substitution dropping the `d` binders, checked by shifting back, built a
/// fresh copy of the hole's whole subject per instance match, so a chain of
/// `∃` matches whose predicates mention the previous witness doubled per
/// level (issues/exists-chain-projection-types-copied.md).
fn strengthened_ty(t: &Type, d: u32) -> Option<Type> {
    t.unshift_local(d)
}

/// [`strengthened_ty`] for a term.
fn strengthened_tm(t: &Term, d: u32) -> Option<Term> {
    t.unshift_local(d)
}

/// The identity substitution of `cx` extended by `d` binders — the
/// β-substitution [`GeneratedDefs::gen_spine`] needs to walk a dependent
/// telescope at the depth the subject sits at.
fn id_subst_at(cx: &Cx, d: u32) -> LocalSubst {
    let m = cx.gamma.entries.len() as u32 + d;
    let tail = match cx.gamma.base {
        CtxBase::Nil => SubstTail::Empty,
        CtxBase::Var(g) => SubstTail::Wk { len: m, ctx_var: g },
    };
    LocalSubst {
        tail,
        terms: Term::var_rcs_descending(m),
    }
}

/// How many arguments a code function's statement takes.
fn pi_arity(stmt: &Type) -> usize {
    let mut n = 0;
    let mut cur = stmt;
    while let Type::Pi { cod, .. } = cur {
        n += 1;
        cur = cod;
    }
    n
}

/// The template at `args` — the inline lowering behind a saturated
/// `app(D#tycode_fn^δ; ā)` (`docs/inductives/per-instantiation-type-codes-design.md`
/// §4.2). Substituting the arguments for the definition's own binders puts a
/// **code** where the template has `El (Var i)`, which is the kernel's own
/// decode spelling; `decode_deep` is what turns that back into the identity
/// every structural reader anchors on.
///
/// The substitution's tail is the empty one: the template is scoped in `Θ`
/// alone, and `args` may be scoped in any context, since an empty tail
/// records none (`heather_kernel::term::LocalSubst`).
///
/// **Asked once per instance.** An elaboration asks for few instances and
/// asks for each many times, at arguments that are equal and seldom the same
/// nodes: a width literal is a node per mention, and an argument read out of
/// a substituted type is that substitution's copy. The answer is a function
/// of the template and the arguments alone, so it is kept ([`Instances`]) and
/// handed out again, which also makes equal instances one piece of syntax to
/// everything downstream that stops at a shared node.
fn instance_of_template(entry: &TyCodeFn, args: &[Rc<Term>]) -> Type {
    (*instance_of_template_rc(entry, args)).clone()
}

fn instance_of_template_rc(entry: &TyCodeFn, args: &[Rc<Term>]) -> Rc<Type> {
    // A template nothing else holds was computed for this one question
    // (`Elaborator::constructor_spelling`) and will not be asked about again.
    // The count is a filter and never part of the answer.
    if Rc::strong_count(&entry.template) == 1 {
        return Rc::new(instance_of_template_built(entry, args));
    }
    INSTANCES.with(|kept| {
        if let Some(known) = kept.borrow().find_by_ptr(entry, args) {
            #[cfg(debug_assertions)]
            if crate::readback::sampled() {
                assert!(*known == instance_of_template_built(entry, args), "a kept template instance is not the one built");
            }
            return known;
        }
        let shape = {
            let mut tbl = kept.borrow_mut();
            args_shape_with(args, &mut tbl.shape_seen)
        };
        let key = (Rc::as_ptr(&entry.template) as usize, shape);
        let found = kept.borrow().find(key, entry, args);
        if let Some(known) = found {
            #[cfg(debug_assertions)]
            if crate::readback::sampled() {
                assert!(*known == instance_of_template_built(entry, args), "a kept template instance is not the one built");
            }
            kept.borrow_mut().remember_ptr(entry, args, &known);
            return known;
        }
        let at = Rc::new(instance_of_template_built(entry, args));
        kept.borrow_mut().keep(key, entry, args, &at);
        at
    })
}

/// [`instance_of_template`], built.
fn instance_of_template_built(entry: &TyCodeFn, args: &[Rc<Term>]) -> Type {
    let subst = LocalSubst {
        tail: SubstTail::Empty,
        terms: args.to_vec(),
    };
    let at = entry.template.apply_local(&subst);
    crate::inductive::decode_deep(&at).unwrap_or(at)
}

type FastMap<K, V> = NameMap<K, V>;

/// The template instances this thread has built
/// ([`instance_of_template`]), by the template's address and the outer shape
/// of the arguments ([`args_shape`]), plus an O(1) pointer-identity fast path
/// for repeated calls with the exact same `Rc<Term>` argument pointers.
#[derive(Default)]
struct Instances {
    by_ptr: FastMap<(usize, u64), Vec<(Rc<Type>, Vec<Rc<Term>>, Rc<Type>)>>,
    by_shape: FastMap<(usize, u64), Vec<(Rc<Type>, Vec<Rc<Term>>, Rc<Type>)>>,
    shape_seen: FastMap<usize, u64>,
    held: usize,
    ptr_held: usize,
}

#[inline]
fn args_ptr_hash(args: &[Rc<Term>]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = crate::layered::NameHasher::default();
    args.len().hash(&mut h);
    for a in args {
        (Rc::as_ptr(a) as usize).hash(&mut h);
    }
    h.finish()
}

impl Instances {
    /// Past this many instances the shape table starts over.
    const BOUND: usize = 1 << 8;
    /// Pointer-identity fast-path capacity; cleared independently of `by_shape`
    /// so freshly built unshared argument pointers keep getting cached.
    const PTR_BOUND: usize = 1 << 12;

    fn find_by_ptr(&self, entry: &TyCodeFn, args: &[Rc<Term>]) -> Option<Rc<Type>> {
        let ptr_key = (Rc::as_ptr(&entry.template) as usize, args_ptr_hash(args));
        self.by_ptr
            .get(&ptr_key)?
            .iter()
            .find(|(template, known, _)| {
                Rc::ptr_eq(template, &entry.template)
                    && known.len() == args.len()
                    && known.iter().zip(args).all(|(a, b)| Rc::ptr_eq(a, b))
            })
            .map(|(_, _, at)| Rc::clone(at))
    }

    fn find(&self, key: (usize, u64), entry: &TyCodeFn, args: &[Rc<Term>]) -> Option<Rc<Type>> {
        self.by_shape
            .get(&key)?
            .iter()
            .find(|(template, known, _)| Rc::ptr_eq(template, &entry.template) && known[..] == *args)
            .map(|(_, _, at)| Rc::clone(at))
    }

    fn remember_ptr(&mut self, entry: &TyCodeFn, args: &[Rc<Term>], at: &Rc<Type>) {
        if self.ptr_held >= Self::PTR_BOUND {
            self.by_ptr.clear();
            self.ptr_held = 0;
        }
        self.ptr_held += 1;
        let ptr_key = (Rc::as_ptr(&entry.template) as usize, args_ptr_hash(args));
        self.by_ptr
            .entry(ptr_key)
            .or_default()
            .push((Rc::clone(&entry.template), args.to_vec(), Rc::clone(at)));
    }

    fn keep(&mut self, key: (usize, u64), entry: &TyCodeFn, args: &[Rc<Term>], at: &Rc<Type>) {
        if self.held >= Self::BOUND {
            self.by_ptr.clear();
            self.by_shape.clear();
            self.held = 0;
            self.ptr_held = 0;
        }
        self.held += 1;
        let ptr_key = (Rc::as_ptr(&entry.template) as usize, args_ptr_hash(args));
        self.by_ptr.entry(ptr_key).or_default().push((Rc::clone(&entry.template), args.to_vec(), Rc::clone(at)));
        self.by_shape.entry(key).or_default().push((Rc::clone(&entry.template), args.to_vec(), Rc::clone(at)));
    }
}

thread_local! {
    static INSTANCES: std::cell::RefCell<Instances> = std::cell::RefCell::new(Instances::default());
}

pub(crate) fn clear_instances() {
    INSTANCES.with(|cell| {
        *cell.borrow_mut() = Instances::default();
    });
}

/// A hash of a template's arguments, whole: the formers, literals,
/// variables and global references met in a walk through the code formers,
/// applications and the substitutions on global references. It is never the
/// answer ([`Instances::find`] compares the arguments), so a former this
/// does not descend into costs collisions and nothing else, and it need not
/// learn a new one.
///
/// Whole, because a bucket is scanned with `==`: a hash of the arguments'
/// first few nodes put up to fifty instances of one template in a bucket
/// for `x86_64::decode_opcode_reference`, whose arguments are large codes
/// that agree far down, and the scan was a third of that declaration
/// (`issues/template-instance-table-deep-compare.md`). A shared node is
/// hashed once per call, so the walk is linear in the arguments' DAG and
/// not in their tree.
#[cfg(test)]
fn args_shape(args: &[Rc<Term>]) -> u64 {
    let mut seen = FastMap::default();
    args_shape_with(args, &mut seen)
}

fn args_shape_with(args: &[Rc<Term>], seen: &mut FastMap<usize, u64>) -> u64 {
    use std::hash::{Hash, Hasher};
    seen.clear();
    struct Walk<'a> {
        /// The hash of each shared compound node walked, by address. Reused
        /// across calls via `Instances::shape_seen` so small walks pay zero
        /// HashMap allocation/rehash overhead.
        seen: &'a mut FastMap<usize, u64>,
    }
    impl Walk<'_> {
        fn node(&mut self, t: &Rc<Term>) -> u64 {
            let is_leaf = matches!(
                &**t,
                Term::Var(_)
                    | Term::Zero
                    | Term::NatLit(_)
                    | Term::Triv { .. }
                    | Term::TmNat
                    | Term::TmTy(_)
                    | Term::TmUnit { .. }
                    | Term::TmEmpty { .. }
                    | Term::TmSEmpty { .. }
            ) || matches!(&**t, Term::GlobalTm { subst, .. } if subst.terms.is_empty());
            if is_leaf {
                return self.hash(t);
            }
            let shared = Rc::strong_count(t) > 1;
            let at = Rc::as_ptr(t) as usize;
            if shared && let Some(&h) = self.seen.get(&at) {
                return h;
            }
            let h = self.hash(t);
            if shared {
                self.seen.insert(at, h);
            }
            h
        }
        fn hash(&mut self, t: &Term) -> u64 {
            let mut h = crate::layered::WordHasher::default();
            std::mem::discriminant(t).hash(&mut h);
            let sub = |c: &Rc<Term>, h: &mut crate::layered::WordHasher, w: &mut Walk<'_>| w.node(c).hash(h);
            match t {
                Term::Var(v) => v.hash(&mut h),
                Term::NatLit(n) => n.hash(&mut h),
                Term::GlobalTm { var, subst } => {
                    var.hash(&mut h);
                    subst.terms.len().hash(&mut h);
                    for c in &subst.terms {
                        sub(c, &mut h, self);
                    }
                }
                Term::Succ(a) | Term::TmFin { len: a } | Term::TmSquash { ty: a, .. } => sub(a, &mut h, self),
                Term::App { fun: a, arg: b, .. }
                | Term::AppAt { fun: a, arg: b }
                | Term::TmPi { dom: a, cod: b, .. }
                | Term::TmSigma { fst: a, snd: b, .. }
                | Term::TmSum { lhs: a, rhs: b, .. }
                | Term::TmW { shape: a, pos: b, .. }
                | Term::TmVec { elem: a, len: b, .. }
                | Term::TmWf { shape: a, arity: b, .. }
                | Term::TmDVec { len: a, fam: b, .. } => {
                    sub(a, &mut h, self);
                    sub(b, &mut h, self);
                }
                Term::TmId { ty, lhs, rhs, .. } | Term::TmSEq { ty, lhs, rhs, .. } => {
                    sub(ty, &mut h, self);
                    sub(lhs, &mut h, self);
                    sub(rhs, &mut h, self);
                }
                Term::Case { case_l, case_r, scrut, .. } => {
                    sub(case_l, &mut h, self);
                    sub(case_r, &mut h, self);
                    sub(scrut, &mut h, self);
                }
                _ => {}
            }
            h.finish()
        }
    }
    let mut walk = Walk { seen };
    let mut h = crate::layered::NameHasher::default();
    args.len().hash(&mut h);
    for arg in args {
        walk.node(arg).hash(&mut h);
    }
    let out = h.finish();
    walk.seen.clear();
    out
}

/// The guard copies of one non-recursive declaration's spine codes
/// ([`GenDef::PayloadCode`]/[`GenDef::SuffixCode`]): the **inline** spine
/// the codes were minted from, exactly as `Elaborator::spine` reads it off
/// the registered lowering, so a reference can only ever stand for the
/// component it decodes to — the same structural guard as [`WfSlots`] and
/// [`GenDefLayer::ty_code`], at the spine's granularity.
#[derive(Clone)]
pub(crate) struct SpineCodes {
    /// `(⟦cₖ⟧, lₖ)` per constructor.
    pub(crate) ctors: Vec<(Rc<Type>, Level)>,
    /// `(the sum, its level)` per `+`, in the layout's preorder; `nodes[0]`
    /// is the whole.
    pub(crate) nodes: Vec<(Rc<Type>, Level)>,
}

/// Per component, whether `spine`'s is structurally the registered one —
/// [`GeneratedDefs::spine_refs_by_position`]'s guard, at the cost of the
/// payloads rather than of the sums.
///
/// [`Elaborator::spine`] reads each `+` node's two sides off it without
/// copying, so on either side a node's children *are* its sides' components.
/// Compared deeply, the nodes alone are a node per payload per enclosing `+`
/// per mention (Θ(n²) right-nested), and a spine rebuilt from a whnf shares no
/// `Rc` with the registered copy for `==` to stop at. Walked bottom-up
/// instead (reverse preorder: a node's children number after it), a node
/// whose `+` links its own spine's side components on both sides is equal
/// exactly when its two levels are and those components were — `==` on the
/// node, with the children's answers already in hand. A node that does not
/// link that way (a code, a re-spelled copy) is compared deeply as before.
fn spine_agreement(spine: &crate::inductive::Spine, codes: &SpineCodes) -> (Vec<bool>, Vec<bool>) {
    use crate::sum_layout::{Child, Node};
    let ctors: Vec<bool> = spine
        .ctors
        .iter()
        .zip(&codes.ctors)
        .map(|((c, _), (reg, _))| *c == *reg)
        .collect();
    // The `+` of `nodes[j]`, if its sides are its children's components
    // themselves.
    fn link<'a>(
        cs: &[(Rc<Type>, Level)],
        ns: &'a [(Rc<Type>, Level)],
        node: &Node,
        j: usize,
    ) -> Option<(&'a Level, &'a Level)> {
        let side = |c: Child| match c {
            Child::Leaf(k) => &cs[k].0,
            Child::Node(m) => &ns[m].0,
        };
        match &*ns[j].0 {
            Type::Sum {
                lhs_level,
                rhs_level,
                lhs,
                rhs,
            } if Rc::ptr_eq(lhs, side(node.lhs)) && Rc::ptr_eq(rhs, side(node.rhs)) => Some((lhs_level, rhs_level)),
            _ => None,
        }
    }
    let mut nodes = vec![false; spine.nodes.len()];
    for j in (0..nodes.len()).rev() {
        let node = spine.layout.node(j);
        let agrees = |c: Child| match c {
            Child::Leaf(k) => ctors[k],
            Child::Node(m) => nodes[m],
        };
        let same = match (
            link(&spine.ctors, &spine.nodes, node, j),
            link(&codes.ctors, &codes.nodes, node, j),
        ) {
            (Some(a), Some(b)) => a == b && agrees(node.lhs) && agrees(node.rhs),
            _ => spine.nodes[j].0 == codes.nodes[j].0,
        };
        nodes[j] = same;
    }
    (ctors, nodes)
}

/// One append-only generated-definition delta. Its lookup views are sealed
/// together at the semantic-image boundary.
#[derive(Clone, Default)]
struct GenDefLayer {
    /// Key → absolute Ψ index (the `GlobalInfo::abs` convention).
    by_key: NameMap<GenDef, u32>,
    /// Absolute Ψ index → key. The recognizers' half.
    by_abs: NameMap<u32, GenDef>,
    /// Per route-1 declaration tag with a registered [`GenDef::Fam`], the two
    /// levels an occurrence needs to spell `El l (D#fam^δ i)`: the family's
    /// own level `l` and the index type's `l_I`. They are a property of the
    /// declaration, not of the use site — which holds only because the
    /// definition exists solely for an unparameterized declaration, where the
    /// two-pass level computation has one answer forever (design §5).
    fam_lvl: NameMap<u32, (Level, Level)>,
    /// Per declaration tag with a registered [`GenDef::TyCode`], the
    /// **inline** `⟦D⟧` the code was minted from and its level.
    ///
    /// The inline copy is not a convenience: it is the use-site *guard*.
    /// [`GeneratedDefs::closed_type_ref`] hands out the reference only when the type
    /// in front of it is structurally that exact lowering, so a reference can
    /// never stand for a type it does not decode to — the tag alone would be
    /// a nominal claim about a type the emission site read from somewhere
    /// else. (Tags are unique per declaration and codes are minted only for
    /// unparameterized declarations, so this can only ever *decline*; it costs
    /// one structural comparison per `match` and buys the property outright.)
    ty_code: NameMap<u32, (Rc<Type>, Level)>,
    /// Per declaration tag with a registered [`GenDef::TyCodeFn`], the open
    /// template and statement the definition was minted from
    /// ([`TyCodeFn`]) — the use-site guard, exactly as
    /// [`GenDefLayer::ty_code`]'s inline copy is, with the hole-matching and
    /// re-lowering of `docs/inductives/per-instantiation-type-codes-design.md` §4.1 in
    /// place of one structural comparison.
    ty_code_fn: NameMap<u32, TyCodeFn>,
    /// Per declaration tag with a registered [`GenDef::ShapeCode`] **and**
    /// [`GenDef::ArityFn`], the **inline** `Wf` slot pair the two were minted
    /// from and the declaration's level.
    ///
    /// The pair is the use-site guard, exactly as [`GenDefs::ty_code`]'s copy
    /// is: [`GeneratedDefs::wf_slot_refs`] hands out the references only when the
    /// slots in front of it are structurally *those* slots, so a reference can
    /// never stand for a shape it does not decode to. Both entries are written
    /// together or not at all — a spelled shape with an inline arity would be
    /// correct but is never useful, and the pairing is what lets every use
    /// site ask one question (design §2.3).
    wf_slots: NameMap<u32, WfSlots>,
    /// Per declaration tag whose whole spine registered (a recursive one's:
    /// its shape's)
    /// ([`GeneratedDefsMut::register_spine_codes`]), the inline spine the codes
    /// were minted from — the use-site guard, written all-or-nothing.
    spine_codes: NameMap<u32, SpineCodes>,
}

/// [`GenDefLayer`]'s tables, as the layer index numbers them.
const BY_KEY: usize = 0;
const BY_ABS: usize = 1;
const FAM_LVL: usize = 2;
const TY_CODE: usize = 3;
const TY_CODE_FN: usize = 4;
const WF_SLOTS: usize = 5;
const SPINE_CODES: usize = 6;

impl RegistryLayer for GenDefLayer {
    const TABLES: usize = 7;

    fn keys(&self, table: usize, out: &mut dyn FnMut(u64)) {
        match table {
            BY_KEY => self.by_key.keys().for_each(|k| out(index_hash(k))),
            BY_ABS => self.by_abs.keys().for_each(|k| out(index_hash(k))),
            FAM_LVL => self.fam_lvl.keys().for_each(|k| out(index_hash(k))),
            TY_CODE => self.ty_code.keys().for_each(|k| out(index_hash(k))),
            TY_CODE_FN => self.ty_code_fn.keys().for_each(|k| out(index_hash(k))),
            WF_SLOTS => self.wf_slots.keys().for_each(|k| out(index_hash(k))),
            SPINE_CODES => self.spine_codes.keys().for_each(|k| out(index_hash(k))),
            _ => unreachable!("GenDefLayer has {} tables", Self::TABLES),
        }
    }

    #[inline]
    fn table_is_empty(&self, table: usize) -> bool {
        match table {
            BY_KEY => self.by_key.is_empty(),
            BY_ABS => self.by_abs.is_empty(),
            FAM_LVL => self.fam_lvl.is_empty(),
            TY_CODE => self.ty_code.is_empty(),
            TY_CODE_FN => self.ty_code_fn.is_empty(),
            WF_SLOTS => self.wf_slots.is_empty(),
            SPINE_CODES => self.spine_codes.is_empty(),
            _ => unreachable!("GenDefLayer has {} tables", Self::TABLES),
        }
    }
}

/// Whether `t` names a binding of Ψ at all, constant or variable. Not a
/// question a shift can answer: a reference to a committed definition is
/// unchanged by every weakening. A guard that means "this is a literal" asks
/// this (`issues/literal-guards-read-constants-as-closed.md`).
pub(crate) fn names_global(t: &Term) -> bool {
    t.reindex_global(&mut |_| None).is_none()
}

/// The registry: immutable image layers plus one suffix delta. The two
/// directions remain in the same layer and are kept in step by
/// [`GeneratedDefsMut::push_gen_def`].
#[derive(Clone, Default)]
pub(crate) struct GenDefs {
    tables: Layered<GenDefLayer>,
}

impl GenDefs {
    pub(crate) fn semantic_snapshot(&self) -> Self {
        let mut defs = self.clone();
        if !defs.tables.current().by_key.is_empty() {
            defs.tables.seal_current();
        }
        defs
    }

    fn contains_key(&self, key: &GenDef) -> bool {
        self.abs_for(key).is_some()
    }

    pub(crate) fn abs_for(&self, key: &GenDef) -> Option<&u32> {
        self.tables.find(BY_KEY, key, |layer| layer.by_key.get(key))
    }

    pub(crate) fn key_for_abs(&self, abs: &u32) -> Option<&GenDef> {
        self.tables.find(BY_ABS, abs, |layer| layer.by_abs.get(abs))
    }

    fn fam_levels(&self, tag: &u32) -> Option<&(Level, Level)> {
        self.tables.find(FAM_LVL, tag, |layer| layer.fam_lvl.get(tag))
    }

    fn ty_code(&self, tag: &u32) -> Option<&(Rc<Type>, Level)> {
        self.tables.find(TY_CODE, tag, |layer| layer.ty_code.get(tag))
    }

    fn has_ty_codes(&self) -> bool {
        !self.tables.current().ty_code.is_empty() || self.tables.sealed_holds_any(TY_CODE)
    }

    fn ty_code_fn(&self, tag: &u32) -> Option<&TyCodeFn> {
        self.tables.find(TY_CODE_FN, tag, |layer| layer.ty_code_fn.get(tag))
    }

    fn has_ty_code_fns(&self) -> bool {
        !self.tables.current().ty_code_fn.is_empty() || self.tables.sealed_holds_any(TY_CODE_FN)
    }

    pub(crate) fn has_ty_code_fn(&self, tag: u32) -> bool {
        self.ty_code_fn(&tag).is_some()
    }

    pub(crate) fn insert_ty_code_fn(&mut self, tag: u32, value: TyCodeFn) {
        self.tables.current_mut().ty_code_fn.insert(tag, value);
    }

    fn wf_slots(&self, tag: &u32) -> Option<&WfSlots> {
        self.tables.find(WF_SLOTS, tag, |layer| layer.wf_slots.get(tag))
    }

    pub(crate) fn has_binding(&self, key: &GenDef, abs: u32) -> bool {
        self.contains_key(key) || self.key_for_abs(&abs).is_some()
    }

    pub(crate) fn has_ty_code(&self, tag: u32) -> bool {
        self.ty_code(&tag).is_some()
    }

    pub(crate) fn has_wf_slot_entry(&self, tag: u32) -> bool {
        self.wf_slots(&tag).is_some()
    }

    pub(crate) fn has_fam_level_entry(&self, tag: u32) -> bool {
        self.fam_levels(&tag).is_some()
    }

    fn has_wf_slots(&self) -> bool {
        !self.tables.current().wf_slots.is_empty() || self.tables.sealed_holds_any(WF_SLOTS)
    }

    fn spine_codes(&self, tag: &u32) -> Option<&SpineCodes> {
        self.tables.find(SPINE_CODES, tag, |layer| layer.spine_codes.get(tag))
    }

    fn has_spine_codes(&self) -> bool {
        !self.tables.current().spine_codes.is_empty() || self.tables.sealed_holds_any(SPINE_CODES)
    }

    pub(crate) fn has_spine_code_entry(&self, tag: u32) -> bool {
        self.spine_codes(&tag).is_some()
    }

    pub(crate) fn insert_spine_codes(&mut self, tag: u32, value: SpineCodes) {
        self.tables.current_mut().spine_codes.insert(tag, value);
    }

    pub(crate) fn insert_ty_code(&mut self, tag: u32, value: (Rc<Type>, Level)) {
        self.tables.current_mut().ty_code.insert(tag, value);
    }

    pub(crate) fn insert_wf_slots(&mut self, tag: u32, value: WfSlots) {
        self.tables.current_mut().wf_slots.insert(tag, value);
    }

    pub(crate) fn insert_fam_levels(&mut self, tag: u32, value: (Level, Level)) {
        self.tables.current_mut().fam_lvl.insert(tag, value);
    }

    pub(crate) fn insert_binding(&mut self, key: GenDef, abs: u32) {
        let layer = self.tables.current_mut();
        layer.by_key.insert(key, abs);
        layer.by_abs.insert(abs, key);
    }

    #[cfg(test)]
    pub(crate) fn shares_sealed_with(&self, other: &Self) -> bool {
        self.tables.shares_sealed_with(&other.tables)
    }
}

/// Generated definitions' part of the elaborator.
pub(crate) struct GeneratedDefs<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for GeneratedDefs<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

/// Generated definitions' part of the elaborator that writes: registering what a declaration generates.
pub(crate) struct GeneratedDefsMut<'e>(pub(crate) &'e mut Elaborator);

impl std::ops::Deref for GeneratedDefsMut<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl std::ops::DerefMut for GeneratedDefsMut<'_> {
    fn deref_mut(&mut self) -> &mut Elaborator {
        self.0
    }
}

impl GeneratedDefsMut<'_> {
    // -- registration -------------------------------------------------------

    /// Register everything `ind` owes, at its declaration. Errors are
    /// swallowed by design (see the module header): the emission sites all
    /// fall back to inlining.
    pub(crate) fn register_gen_defs(&mut self, ind: &Rc<Inductive>, span: Span) {
        if ind.skel.is_none() {
            // Route 1 (design §6): the family function, and the index type's
            // code for the `Π`'s domain. The index type's *devices* are route
            // 2b's inversion machinery and route 1 emits none of them, so
            // they are not registered here.
            if ind.index.is_some() {
                if let Some(IdxTy::Decl(iind)) = ind.index_ty.as_ref() {
                    let iind = Rc::clone(iind);
                    self.register_idx_code(&iind, span);
                }
                self.register_fam(ind, span);
                return;
            }
            // Unindexed, tier 1 or tier 0: the declaration's own lowered type
            // gets a code, so that the `match` lowerings can *name* `⟦D⟧`
            // instead of writing it out ~21 times per arm
            // ([[wf-field-conversion-cost]], design §10).
            self.register_ty_code(ind, span);
            // …and, for exactly the declarations that one returns from, the
            // code *function* over the declaration's own telescope
            // (`docs/inductives/per-instantiation-type-codes-design.md` §2).
            self.register_ty_code_fn(ind, span);
            // …and a record's fields get their projections, which is the one
            // device here that a *user-written* term reaches directly.
            self.register_rec_projs(ind, span);
            return;
        }
        // The `IWf` route (`docs/kernel/iwf-former-design.md` §8): the index type's
        // code, and the signature's three index functions
        // (`docs/inductives/iwf-named-signature-design.md`).
        if let Some(IdxTy::Decl(iind)) = ind.index_ty.as_ref() {
            let iind = Rc::clone(iind);
            self.register_idx_code(&iind, span);
        }
        IwfFamilyMut(self).register_iwf_sig(ind, span);
    }

    /// `I#icode := ⌜⟦I⟧⌝`, the index type's code (design §1.1). Best-effort:
    /// a `None` from `code_of` or a gate failure skips registration and every
    /// occurrence stays inline, exactly as before.
    fn register_idx_code(&mut self, iind: &Rc<Inductive>, span: Span) {
        let key = GenDef::IdxCode(iind.tag);
        if self.types.gdefs().contains_key(&key) {
            return;
        }
        let cx = Cx::empty();
        let Ok((ity, ilvl)) = self.lower_instance(&cx, iind, &[], &[], span) else {
            return;
        };
        let Some(body) = crate::code::code_of(&ity) else {
            return;
        };
        let ty = Type::Ty(ilvl.clone());
        // A term of type `Ty l` lives at `1 + l` (the Tarski formation rule).
        let _ = self.push_gen_def(key, &iind.name, ty, Level::succ(ilvl), body, span);
    }

    /// `D#tycode := ⌜⟦D⟧⌝`, a declaration's own whole lowered type
    /// (design §1.1, §10.2 — the 2026-08-12 extension). Best-effort like every
    /// other piece here: no code means every occurrence stays inline, exactly
    /// as before.
    ///
    /// **Boundary — two conditions, each for its own reason.**
    ///
    /// - *Unparameterized* (§14.12 of the fording doc): `⟦D⟧` of
    ///   a parameterized declaration is monomorphized per instantiation
    ///   (`Cx::tyvars`), so it is not one closed type but one per
    ///   instantiation, and a definition is registered where the
    ///   instantiations are not yet known.
    /// - *Unindexed*: an indexed family's use-site type mentions the index, so
    ///   there is no single type to name (that is route 1's
    ///   [`GenDef::Fam`], which names the *function*). This function is
    ///   reached only off `register_gen_defs`'s unindexed branch.
    ///
    /// A **non-recursive** declaration gets one too, and that is deliberate
    /// rather than incidental: its lowering is a bare sum-of-Σs, which is
    /// exactly as large as a `Wf`'s and grows by the same quadratic law, and
    /// it is very often the *motive* of a `match` on something else
    /// (`cert_body : Ir -> CertOut` — the container is recursive, the answer
    /// is not). Restricting to recursive declarations left the single largest
    /// occurrence site in the round's own fixture untouched; measured.
    fn register_ty_code(&mut self, ind: &Rc<Inductive>, span: Span) {
        if !ind.params.is_empty() || !ind.valparams.is_empty() {
            return;
        }
        let key = GenDef::TyCode(ind.tag);
        if self.types.gdefs().contains_key(&key) {
            return;
        }
        let cx = Cx::empty();
        let Ok((d_ty, l)) = self.lower_instance(&cx, ind, &[], &[], span) else {
            return;
        };
        // The recognizer's own precondition, checked here rather than assumed:
        // `respell_ty` finds this code by running `tag_of` over a type and
        // looking the answer up, so a lowering `tag_of` does not route back to
        // *this* declaration must not be registered — the reference would be
        // unreachable at best and, if some other declaration's `tag_of` landed
        // here, wrong. (`tag_of` also rejects the shapes with no tag at all,
        // which is the same set this used to exclude by hand.)
        if self.tag_of(&d_ty).map(|i| i.tag) != Some(ind.tag) {
            return;
        }
        if crate::code::code_of(&d_ty).is_none() {
            return;
        }
        // The inline lowering as a code.
        let inline_body = || crate::code::code_of(&d_ty).expect("checked above");
        // A flat declaration names its spine *first*, and its whole-type code
        // is then spelled over those names rather than as the inline literal
        // (`issues/inductive-spelling-codes-nonrecursive.md`): `El (D#tycode^δ)`
        // meets the injection spellings at every constructor label the
        // kernel checks, and with the literal body that comparison decoded
        // and walked the whole sum-of-Σs in the value domain, once per
        // label — measured as the largest single bucket of the five-node
        // FunctionIR/x86 module. With the named body, one δ exposes the same
        // `Sum(El (D#payload₀^δ), El (D#suffix₀^δ))` the label carries.
        // The guard copy is the inline lowering either way.
        let body = if ind.recursive {
            // The same move for a `Wf`: name the slot pair first and spell the
            // whole type over it, since every constructor value carries
            // `Wf(El (D#shape^δ); app(D#arity^δ; x))` and one δ of this code
            // then exposes exactly that, where the literal body made the
            // kernel walk the inline shape against the reference.
            self.register_wf_slots(ind, &d_ty, &l, span);
            let named = match &d_ty {
                Type::Wf { level, shape, arity } => GeneratedDefs(self)
                    .wf_slot_refs(shape, arity)
                    .map(|(shape, arity)| Type::Wf {
                        level: level.clone(),
                        shape: Rc::new(shape),
                        arity: Rc::new(arity),
                    }),
                _ => None,
            };
            named
                .and_then(|t| crate::code::code_of(&t))
                .unwrap_or_else(inline_body)
        } else {
            match self.register_spine_codes(ind, &d_ty, &l, span) {
                Some(named) => named,
                // One constructor (every record) has no spine to name, but
                // its field types still do: the emission spelling, as a
                // payload code's, so one δ exposes `Σ(El (F#tycode^δ)). …` —
                // what the constructor tuple is annotated with — rather than
                // `F` inline, walked per constructor value.
                None => GeneratedDefs(self)
                    .respell_ty_deep(&cx, &d_ty, 0)
                    .and_then(|t| crate::code::code_of(&t))
                    .unwrap_or_else(inline_body),
            }
        };
        let ty = Type::Ty(l.clone());
        if self
            .push_gen_def(key, &ind.name, ty, Level::succ(l.clone()), body, span)
            .is_ok()
        {
            DeltasMut(self).semantic_commit_gen_ty_code(ind.tag, Rc::new(d_ty.clone()), l.clone());
        }
    }

    /// `D#tycode_fn := λ(A₁ : Ty 0)…(v_m : T_m). ⌜⟦D<El A₁,…>(v̄)⟧⌝`, a
    /// **parameterized or value-indexed** declaration's lowering abstracted
    /// over its own telescope (`docs/inductives/per-instantiation-type-codes-design.md`
    /// §2). The complement of [`Self::register_ty_code`]'s boundary: reached
    /// off the same unindexed branch, for exactly the declarations that one
    /// returns from.
    ///
    /// Registration is at the **all-parameters-`Ty 0`** profile (§2.1) — the
    /// elaborator mints no level variables, so one closed λ fixes one
    /// profile, and a higher-level instantiation declines at §4.1's guard and
    /// keeps today's inline spelling. Best-effort like every other `GenDef`.
    fn register_ty_code_fn(&mut self, ind: &Rc<Inductive>, span: Span) {
        if ind.params.is_empty() && ind.valparams.is_empty() {
            return;
        }
        let key = GenDef::TyCodeFn(ind.tag);
        if self.types.gdefs().contains_key(&key) {
            return;
        }
        let profile = vec![Level::Zero; ind.params.len()];
        let Some(CodeFnAt { template, l, targs, ty, ty_level, body }) = GeneratedDefs(self).tycode_fn_at_profile(ind, &profile, span) else {
            return;
        };
        if self
            .push_gen_def(key, &ind.name, ty.clone(), ty_level, body, span)
            .is_ok()
        {
            DeltasMut(self).semantic_commit_gen_ty_code_fn(
                ind.tag,
                TyCodeFn {
                    template: Rc::new(template),
                    stmt: Rc::new(ty),
                    param_levels: targs.iter().map(|(_, l)| l.clone()).collect(),
                    level: l,
                },
            );
        }
    }
}

impl GeneratedDefs<'_> {
    /// `register_ty_code_fn`'s definition at a parameter level **profile**:
    /// the body `λ(A₁ : Ty l₁)…(v̄). ⌜⟦D<El A₁,…>(v̄)⟧⌝`, its statement, and
    /// the open template it was quoted from. The registered definition is
    /// the all-`Ty 0` profile; an exporter asks for the others
    /// ([`Elaborator::tycode_fn_at`]).
    fn tycode_fn_at_profile(&self, ind: &Rc<Inductive>, profile: &[Level], span: Span) -> Option<CodeFnAt> {
        let (cx, binders, targs, vargs) = self.tycode_fn_telescope_at(ind, profile, span)?;
        let (template, l) = self.lower_instance(&cx, ind, &targs, &vargs, span).ok()?;
        // `register_ty_code`'s precondition, for the same reason (§2.2): the
        // guard finds this entry by running `tag_of` over an instantiation, so
        // a template whose own tag read does not route back here must not be
        // registered.
        if self.tag_of(&template).map(|i| i.tag) != Some(ind.tag) {
            return None;
        }
        // Quote the spelling the emission chokepoint would emit — registered
        // sub-lowerings as references — not the raw inline lowering: what the
        // kernel decodes from behind the reference then matches, component
        // for component, the annotation `project_field`'s walk writes, and
        // the `Fst`/`Snd` rule's check of that annotation against the
        // receiver's reference stops paying a δ per component
        // (`docs/elaborator/record-projection-reference-design.md` §9.8). The stored
        // `template` stays inline: §4's inverse re-lowers against it.
        let quoted = self.annotation_type(&cx, &template, 0);
        let code = crate::code::code_of(&quoted)?;
        let mut ty = Type::Ty(l.clone());
        let mut ty_level = Level::succ(l.clone());
        let mut body = code;
        // The statement's domains — which are also the `App.dom` annotations
        // `gen_spine` writes at every use site — take the emission spelling
        // ([`Self::emitted_tel`]). The λ's domains must be the same terms, so
        // both loops read this one list.
        let binders = self.emitted_tel(&binders);
        for (dom, dom_level) in binders.iter().rev() {
            body = Term::Lam {
                dom_level: dom_level.clone(),
                cod_level: ty_level.clone(),
                dom: Rc::new(dom.clone()),
                body: Rc::new(body),
            };
            ty = Type::Pi {
                dom_level: dom_level.clone(),
                cod_level: ty_level.clone(),
                dom: Rc::new(dom.clone()),
                cod: Rc::new(ty),
            };
            ty_level = Level::max(dom_level.clone(), ty_level);
        }
        Some(CodeFnAt { template, l, targs, ty, ty_level, body })
    }
}

impl Elaborator {
    /// The whole-type code function of the unindexed declaration with tag
    /// `tag` at the type parameters' levels `profile`, with the
    /// declaration's module-qualified name: closed and scoped in Ψ as it
    /// stands (the code itself for a declaration with no parameters), `None`
    /// where the lowering or its quotation declines. A use at a profile
    /// other than the registered one is spelled inline, and so is every use
    /// of a declaration whose own code was not registered; an exporter
    /// realises each as a native inductive from this
    /// (`issues/export-inductive-coverage.md`).
    pub fn tycode_fn_at(&self, tag: u32, profile: &[Level]) -> Option<(String, Term)> {
        let ind = Rc::clone(self.types.by_tag(tag)?);
        if profile.len() != ind.params.len() {
            return None;
        }
        let code = GeneratedDefs(self).tycode_fn_at_profile(&ind, profile, Span { start: 0, end: 0 })?.body;
        Some((crate::names::qkey(&ind.scope.module, &ind.name), code))
    }
}

impl GeneratedDefs<'_> {
    /// A declaration's telescope with every domain in the **emission**
    /// spelling (`docs/elaborator/annotation-component-respell-design.md` §2.5/§2.6).
    ///
    /// A `Π` domain is an annotation slot like any other, and this one is
    /// written into more `App` nodes than most: [`Self::gen_spine`] reads it
    /// off `TyCodeFn::stmt` for every argument of a code-function spine, and
    /// [`saturate`] reads it off `D#projⱼ`'s statement for every field read at
    /// an instantiation. Left inline it meets, at each of them, the
    /// *reference* the argument's own type carries — which is the `El(?)`
    /// against `Wf` row `docs/elaborator/telescoped-record-projections-design.md` §3.2
    /// predicted and the emission walker reports as `App.dom`/`App.cod` on a
    /// telescoped record's field read. So it takes the chokepoint, and the two
    /// sides are one term instead of a conversion.
    ///
    /// Each domain is scoped under the ones before it, so the context grows
    /// with the walk; the names are the walk's own, since emission reads
    /// nothing but `Γ`'s length and base.
    ///
    /// **Only the domains.** `tycode_fn_telescope`'s own `cx`, `targs` and
    /// `vargs` stay structural: they are what [`Elaborator::lower_instance`] builds
    /// the **template** from, and the template is the inline identity §4's
    /// inverse re-lowers against (`register_ty_code_fn` quotes the emitted
    /// copy for the *body* and stores the inline one).
    pub(crate) fn emitted_tel(&self, binders: &[(Type, Level)]) -> Vec<(Type, Level)> {
        let mut cx = Cx::empty();
        let mut out = Vec::with_capacity(binders.len());
        for (i, (dom, level)) in binders.iter().enumerate() {
            out.push((self.annotation_type(&cx, dom, 0), level.clone()));
            cx.push(format!("#t{i}"), dom.clone(), level.clone());
        }
        out
    }

    /// The code function's own telescope: the context its body is built in,
    /// each binder's `(dom, dom_level)` **scoped under the binders before it**
    /// (which is what a `Π` domain is), and the argument lists that lower the
    /// open template in the full context.
    ///
    /// The type parameters install the `Cx::tyvars` entry a `(A : Type<l>)`
    /// binder already installs (`expr.rs`'s `extend_lambda_context`); the
    /// value parameters install the binder *and* the alias, so that a later
    /// value parameter's declared type reads the earlier ones by name exactly
    /// as [`Elaborator::valparam_args`] lets a use site read them (§2). `None`
    /// when a declared value-parameter type does not elaborate here, which is
    /// this device's only decline.
    #[allow(clippy::type_complexity)]
    pub(crate) fn tycode_fn_telescope(
        &self,
        ind: &Rc<Inductive>,
        span: Span,
    ) -> Option<(
        Cx,
        Vec<(Type, Level)>,
        Vec<(Type, Level)>,
        Vec<(Term, Type, Level)>,
    )> {
        self.tycode_fn_telescope_at(ind, &vec![Level::Zero; ind.params.len()], span)
    }

    /// [`Self::tycode_fn_telescope`] with type parameter `i` at `Ty
    /// profile[i]`.
    #[allow(clippy::type_complexity)]
    fn tycode_fn_telescope_at(
        &self,
        ind: &Rc<Inductive>,
        profile: &[Level],
        span: Span,
    ) -> Option<(
        Cx,
        Vec<(Type, Level)>,
        Vec<(Type, Level)>,
        Vec<(Term, Type, Level)>,
    )> {
        let _ = span;
        let np = ind.params.len();
        let nv = ind.valparams.len();
        let total = np + nv;
        let mut cx = Cx::empty();
        let mut binders: Vec<(Type, Level)> = Vec::with_capacity(total);
        for (i, p) in ind.params.iter().enumerate() {
            // §2.1: the registered profile is all `Ty 0`.
            let l = profile[i].clone();
            binders.push((Type::Ty(l.clone()), Level::succ(l.clone())));
            cx.push(format!("#p{i}"), Type::Ty(l.clone()), Level::succ(l.clone()));
            cx.tyvars.push(TyVar {
                name: p.clone(),
                ty: Type::El {
                    level: l.clone(),
                    tm: Rc::new(Term::Var(LocalVar(0))),
                },
                level: l,
                depth: cx.names.len(),
            });
        }
        for (j, (pname, pty)) in ind.valparams.iter().enumerate() {
            let (ty, level) = {
                let _scope = self.use_inductive_scope(ind);
                self.elab_ty(&cx, pty).ok()?
            };
            binders.push((ty.clone(), level.clone()));
            cx.push(format!("#v{j}"), ty.clone(), level.clone());
            cx.aliases.push(Rc::new(Alias {
                skel: None,
                name: pname.clone(),
                depth: cx.names.len(),
                term: Rc::new(Term::Var(LocalVar(0))),
                ty,
                level,
                spliced: None,
                shifted: Default::default(),
            }));
            if let Some((sym, _)) = ind.op_symbols.iter().find(|(_, n)| n == pname) {
                cx.op_locals.push((sym.clone(), pname.clone()));
            }
        }
        let targs = (0..np)
            .map(|i| {
                (
                    Type::El {
                        level: profile[i].clone(),
                        tm: Rc::new(Term::Var(LocalVar((total - 1 - i) as u32))),
                    },
                    profile[i].clone(),
                )
            })
            .collect();
        let vargs = (0..nv)
            .map(|j| {
                let k = np + j;
                let (ty, level) = &binders[k];
                (
                    Term::Var(LocalVar((total - 1 - k) as u32)),
                    ty.shift_local((total - k) as u32),
                    level.clone(),
                )
            })
            .collect();
        Some((cx, binders, targs, vargs))
    }
}

impl GeneratedDefsMut<'_> {
    /// `D#payloadₖ := ⌜⟦cₖ⟧⌝` per constructor and `D#suffixₖ :=
    /// D#payload_{k+1}^δ + D#suffix_{k+1}^δ` per `+` of a declaration's
    /// sum-of-Σs (`issues/inductive-spelling-codes-nonrecursive.md`) — for a
    /// **recursive** one, of its `Wf`'s shape (`spine` unwraps it;
    /// `issues/recursive-spine-codes.md`) — registered off
    /// [`Self::register_ty_code`]'s own lowering under its
    /// boundary (unparameterized, unindexed, `tag_of` routes back) and only
    /// for a declaration with at least two constructors — with one, the
    /// whole type already names the only payload there is.
    ///
    /// Returns the **named** spelling of the sum's code,
    /// `D#payload₀^δ + D#suffix₀^δ`, for the caller to register as
    /// `D#tycode`'s body (flat) or `D#shape`'s (recursive); `None` when anything declined, in which case the
    /// guard entry is not written and every use site keeps the inline spine
    /// exactly as before. Best-effort and **all-or-nothing** like the `Wf`
    /// slot pair: a definition that passed the gate before a later one
    /// failed stays in Ψ, unreferenced and harmless, but no guard entry means
    /// no reference is ever handed out.
    ///
    /// Each payload's body is the emission spelling
    /// ([`GeneratedDefs::respell_ty_deep`] of the inline payload): its embedded field
    /// types are `El (F#tycode^δ)` where `F` has a code, so the definition is
    /// small and decodes to what a respelled field tuple is annotated with.
    /// The suffixes reference the payloads and each other, never a literal,
    /// so every level of an `inr` chain costs one δ and an `==`.
    fn register_spine_codes(
        &mut self,
        ind: &Rc<Inductive>,
        d_ty: &Type,
        l: &Level,
        span: Span,
    ) -> Option<Term> {
        let n = ind.ctors.len();
        if n < 2 || self.types.gdefs().has_spine_code_entry(ind.tag) {
            return None;
        }
        let spine = self.spine(d_ty, l, n, span).ok()?;
        let cx = Cx::empty();
        for (k, (ctor, lk)) in spine.ctors.iter().enumerate() {
            let emit = GeneratedDefs(self).respell_ty_deep(&cx, ctor, 0);
            let body = crate::code::code_of(emit.as_ref().unwrap_or(ctor))?;
            self.push_gen_def(
                GenDef::PayloadCode(ind.tag, k),
                &ind.name,
                Type::Ty(lk.clone()),
                Level::succ(lk.clone()),
                body,
                span,
            )
            .ok()?;
        }
        // A node's code mentions its sides' codes, so the walk is bottom-up
        // (reverse preorder); the whole sum is the caller's to register.
        use crate::sum_layout::Child;
        let side_ref = |me: &Self, c: Child| -> Option<Term> {
            match c {
                Child::Leaf(k) => me.gen_ref(GenDef::PayloadCode(ind.tag, k)),
                Child::Node(j) => me.gen_ref(GenDef::SuffixCode(ind.tag, j - 1)),
            }
        };
        let sum_body = |me: &Self, j: usize| -> Option<Term> {
            let node = spine.layout.node(j);
            Some(Term::TmSum {
                lhs_level: spine.lhs(j).1.clone(),
                rhs_level: spine.rhs(j).1.clone(),
                lhs: Rc::new(side_ref(me, node.lhs)?),
                rhs: Rc::new(side_ref(me, node.rhs)?),
            })
        };
        for j in (1..spine.nodes.len()).rev() {
            let body = sum_body(self, j)?;
            let lk = &spine.nodes[j].1;
            self.push_gen_def(
                GenDef::SuffixCode(ind.tag, j - 1),
                &ind.name,
                Type::Ty(lk.clone()),
                Level::succ(lk.clone()),
                body,
                span,
            )
            .ok()?;
        }
        let whole = sum_body(self, 0)?;
        DeltasMut(self).semantic_commit_gen_spine_codes(
            ind.tag,
            SpineCodes {
                ctors: spine.ctors,
                nodes: spine.nodes,
            },
        );
        Some(whole)
    }

    /// `D#projⱼ := λ(v : ⟦D⟧). fst(sndʲ v)`, one per field of a **record**
    /// (`issues/theorem-field-projection-oom.md`).
    ///
    /// This is [`Elaborator::project_field`]'s spine walk, run once at the
    /// declaration instead of once per use — and, crucially, run with each
    /// field's projection replaced by a *reference* to the definition just
    /// registered for it before it is substituted into the tail. That
    /// substitution is where the blow-up lived: the payload is a `fst` node
    /// carrying the Σ components at its level, so inlining it into a later
    /// field's type copies those annotations once per occurrence, and the
    /// annotations of *that* field are then the payload one level down. With
    /// a reference standing in, every payload is one node and the walk is
    /// linear — which is also what makes the definitions themselves small
    /// enough to gate one after another.
    ///
    /// Three definitions per spine entry, each naming one thing the walk
    /// would otherwise write out again at every entry above it:
    /// [`GenDef::RecFam`] the Σ tail family (as a code — see its own note),
    /// [`GenDef::RecProj`] the field, [`GenDef::RecTail`] the pair the entry
    /// above is taken of.
    ///
    /// **Boundaries (§13 of
    /// `docs/inductives/per-instantiation-type-codes-design.md` widened them).** A record
    /// only. A *parameterized or value-indexed* one is registered over its own
    /// telescope, with the record binder typed by the instantiation's
    /// **reference** — `Π(A₁ : Ty l₁)…(v : El l (app(D#tycode_fn^δ; ā))). Fⱼ`
    /// — so that the domain instantiated at a use site's `ā` *is* the
    /// receiver's own type and the kernel's `App` rule matches it
    /// syntactically. That needs the code function, so a declaration whose
    /// `register_ty_code_fn` declined keeps the inline walk.
    ///
    /// The **dependency** gate ([`GeneratedDefs::record_spine_is_dependent`])
    /// applies to a *closed* record only. There it is the whole precondition:
    /// the inline walk's exponent comes from substituting a payload into the
    /// tails, so a non-dependent spine is linear already and the definitions
    /// would be all cost. At a telescope the reason to name is a different
    /// one — the receiver's type is a reference, and every `Fst`/`Snd` the
    /// inline walk builds makes the kernel reconstitute `Σ(fst). snd` and
    /// convert the reference against it (§10's regression, and by measurement
    /// its dominant payers — `MachineState<M>`, `StackAccess<M>`, `And<P, Q>`
    /// — are exactly the *non*-dependent ones). So a telescope registers
    /// whatever its spine does.
    ///
    /// Best-effort, like everything here: a failure at field `j` stops the
    /// walk, leaves fields `< j` registered (they are correct and useful on
    /// their own), and every later field's projection is inlined as before.
    fn register_rec_projs(&mut self, ind: &Rc<Inductive>, span: Span) {
        if !ind.is_record {
            return;
        }
        let nfields = ind.ctors[0].fields.len();
        if nfields == 0
            || self
                .types
                .gdefs()
                .contains_key(&GenDef::RecProj(ind.tag, 0))
        {
            return;
        }
        let telescoped = !ind.params.is_empty() || !ind.valparams.is_empty();
        // The declaration's own telescope and the context it lowers in —
        // `register_ty_code_fn`'s, verbatim, which is what makes the two
        // definitions' arguments the same `ā` at every use site.
        let (tel, cx, targs, vargs) = if telescoped {
            let Some((cx, binders, targs, vargs)) = GeneratedDefs(self).tycode_fn_telescope(ind, span) else {
                decline!("register_rec_projs", &ind.name, "telescope");
                return;
            };
            // The same emitted domains `register_ty_code_fn` gives
            // `D#tycode_fn`'s own statement, for the same reason and so that
            // the two definitions' `Π`s over `Θ` are one spelling: `saturate`
            // reads these back at every field read.
            (GeneratedDefs(self).emitted_tel(&binders), cx, targs, vargs)
        } else {
            (Vec::new(), Cx::empty(), Vec::new(), Vec::new())
        };
        let Ok((template, l)) = self.lower_instance(&cx, ind, &targs, &vargs, span) else {
            decline!("register_rec_projs", &ind.name, "lowering");
            return;
        };
        // The use site finds these by the tag it read off the receiver's type,
        // exactly as `register_ty_code`'s reference does; a lowering whose tag
        // does not route back here must not be named.
        if self.tag_of(&template).map(|i| i.tag) != Some(ind.tag) {
            decline!("register_rec_projs", &ind.name, "tag-route");
            return;
        }
        // The record binder's type. At a telescope it is the reference and
        // nothing else will do: the domain a use site's argument is checked
        // against is this type at `ā`, and the receiver's own type is the
        // reference at `ā`. `respell_ty` recovers the telescope's binders as
        // its arguments — the identity spine — and proves the reference means
        // the template, so a decline here is exactly the case with no name to
        // use. A closed record has no reference, and its binder takes the
        // spelling a statement gives the record (the emission chokepoint):
        // that is the receiver's type at every use site, and the inline
        // template differs from it wherever a field's type is a coded
        // declaration. `Target`'s `X86Profile` is one, inline twenty times the
        // size of its name, and every `t.r` converted the two
        // (`issues/native-lemma-kernel-steps.md`).
        let d_ty = Rc::new(if telescoped {
            let Some(r) = GeneratedDefs(self).respell_ty(&cx, &template) else {
                decline!("register_rec_projs", &ind.name, "binder-reference");
                return;
            };
            r
        } else {
            self.annotation_type(&cx, &template, 0)
        });
        // The definitions' own context: `·, θ̄, v : R`, which is where the
        // whole walk lives — the field types come out of it scoped exactly as
        // a Π's codomain needs them.
        let mut vcx = cx;
        vcx.push("v".to_string(), (*d_ty).clone(), l.clone());
        // `cur` stays the **inline** spine: it is what the Σ components are
        // read off, and reading them off the reference would only mean
        // decoding it again at every entry.
        let mut cur = template.shift_local(1);
        // Two devices, two shapes, and one gate that points opposite ways on
        // them (§13.3 and §13.6 of
        // `docs/inductives/per-instantiation-type-codes-design.md`).
        //
        // **Closed, dependent.** The named tail family: the reason to name is
        // the inline walk's *exponent*, which comes from substituting a
        // payload into the tails, so a non-dependent closed spine is linear
        // already and the definitions would be all cost.
        //
        // **Telescoped, non-dependent.** The simple shape: the reason to name
        // is keeping the receiver's own reference off the kernel's `Fst`/`Snd`
        // rule, which any spine pays and whose measured payers
        // (`MachineState<M>`, `StackAccess<M>`, `And<P, Q>`) are the
        // non-dependent ones. Its bodies write the tail out, and one
        // `fst(sndʲ v)` is what the kernel walks in `j + 1` steps with no δ at
        // evaluation — which is what `reused_callee`'s certificate needs
        // (§13.6).
        //
        // **Telescoped, dependent** (`docs/telescoped-record-projections-
        // design.md` §3). The *closed* triple with the declaration's own `Θ`
        // in front. The simple shape's written-out tail **is** the exponent
        // here — the tail at entry `j` is the whole rest of the record with
        // the earlier projections substituted in — and §13.6's argument
        // against the named tails at a telescope was made on non-dependent
        // spines, where nothing is substituted into a tail and the code costs
        // δ per entry per read for nothing. On a dependent spine that trade
        // reverses: `probes/t_pc1..4@ef3961a` are zero misses and zero evaluator steps
        // at every depth and abort on emitted-term *size*.
        //
        // So the **dependency** test chooses the shape and the **telescope**
        // chooses whether there is a `Θ` in front — four combinations, three
        // devices — and the one declined cell is the closed non-dependent
        // record, §13.6's own deliberate omission, whose walk is linear
        // already and whose definitions would be all cost.
        let dependent = GeneratedDefs(self).record_spine_is_dependent(&vcx, &cur, nfields, span);
        if !telescoped && !dependent {
            decline!(
                "register_rec_projs",
                &ind.name,
                "dependency-gate-nondependent-closed"
            );
            return;
        }
        let simple = telescoped && !dependent;
        let mut pair: Rc<Term> = Rc::new(Term::Var(LocalVar(0)));
        // Entry 0 of the Σ spine is the nominal tag (docs/language/surface-records.md
        // §3.3), so field `j` is entry `j + 1`.
        for step in 0..=nfields {
            let Ok(Type::Sigma {
                fst_level,
                snd_level,
                fst,
                snd,
            }) = self.whnf(&vcx, &cur, span)
            else {
                decline!("register_rec_projs", &ind.name, "spine-entry-{step}");
                return;
            };
            // The field type the *definitions* carry takes the emission
            // spelling, exactly as `project_field`'s fallback walk respells
            // the ones its `Fst`/`Snd` nodes carry: `Fⱼ` is read back out of
            // the projection's own statement at every use site, so a
            // monomorphized one here is a monomorphized `App.cod` at every
            // field read (the emission walker's residue rose 260 → 328
            // before this line, §13.7 item 3).
            //
            // The **tail** is deliberately not respelled with it. It is the
            // whole rest of the record at every entry, and `emit_ty` tries
            // the instance guard at every node it walks: on the eleven-field
            // cross-referencing record of
            // `crates/elab/tests/record_projection_size.rs` that walk is
            // itself the blow-up the device exists to prevent (§13.10). The
            // tail only ever reaches a use site through `D#recfamⱼ`'s code,
            // which the use site does not read annotations off.
            let fst = self.emit_ty(&vcx, &fst, 0).map_or(fst, Rc::new);
            let structural = Rc::clone(&snd);
            // The Σ's *tail family* — the whole rest of the record, as a type
            // family over this entry — named as a code, and the annotation
            // every node below carries is the decode of it. That is what keeps
            // the gate checks local: a type spelled `El (D#fam^δ v x)` is
            // checked by looking one binding up in Ψ, where the spelled-out
            // one is checked by walking the rest of the record and reducing
            // every reference it meets, once per entry of the spine.
            //
            // **Not at a telescope** (§13.6, amended by the fix pass). There
            // the definitions are the *simple* ones: the tail is written out
            // and no `D#recfam`/`D#tail` is registered, so the body of
            // `D#projⱼ` is one `fst(sndʲ v)` the kernel walks in `j + 1`
            // steps. The named tail's whole point is to bound what a
            // **dependent** spine copies, and a telescope registers only
            // non-dependent spines; what the chain costs instead is δ per
            // entry per read *at evaluation*, which is what a certificate
            // that computes through a field read pays. It is 510 exhausted
            // 2²⁰-step evaluator budgets on `reused_callee`'s certificate —
            // see §13.6.
            let tail_ann = if simple {
                Rc::clone(&snd)
            } else {
                let Some(tf) = self.push_tail_fam(
                    ind, step, &tel, &d_ty, &l, &fst, &fst_level, &snd, &snd_level, &vcx, span,
                ) else {
                    decline!("register_rec_projs", &ind.name, "tail-family-{step}");
                    return;
                };
                tf
            };
            let pair_g = Rc::clone(&pair);
            let proj = Rc::new(Term::Fst {
                fst_level: fst_level.clone(),
                snd_level: snd_level.clone(),
                fst_ty: Rc::clone(&fst),
                snd_ty: Rc::clone(&tail_ann),
                pair: Rc::clone(&pair_g),
            });
            let rest = Rc::new(Term::Snd {
                fst_level: fst_level.clone(),
                snd_level: snd_level.clone(),
                fst_ty: Rc::clone(&fst),
                snd_ty: Rc::clone(&tail_ann),
                pair: pair_g,
            });
            // The field's own projection. The tag (entry 0) is nobody's field
            // and gets none: it is a closed numeral, and nothing later refers
            // to it.
            let (payload, rest, tail_ann) = if step == 0 {
                (proj, rest, tail_ann)
            } else {
                let key = GenDef::RecProj(ind.tag, step - 1);
                let Some(payload) = self.push_proj_def(
                    key, ind, &tel, &d_ty, &l, &fst, &fst_level, &proj, &vcx, span,
                ) else {
                    decline!("register_rec_projs", &ind.name, "projection-{}", step - 1);
                    return;
                };
                // Ψ just grew by one. Everything carried past the push names
                // committed definitions only, so it is unchanged
                // (`crates/kernel/DESIGN.md`, "Constants are addressed from
                // the start of Ψ").
                (payload, rest, tail_ann)
            };
            if step == nfields {
                return;
            }
            if simple {
                // No tail definition: the chain is the `Snd` node itself, and
                // the walk's own copy of the tail advances by substitution as
                // it always did. Ψ did not grow past the projection, so
                // nothing shifts here.
                cur = structural.apply_local(&LocalSubst::id(&vcx.gamma).extended(payload));
                pair = rest;
                continue;
            }
            // The tail past this entry. Its statement is the family applied to
            // this entry's projection — one node, where the kernel's own `snd`
            // rule would produce the family's whole body with the projection
            // substituted through it.
            let cod = instantiate_fam(&tail_ann, &payload, &vcx.gamma);
            let key = GenDef::RecTail(ind.tag, step);
            let Some(next) = self.push_proj_def(
                key, ind, &tel, &d_ty, &l, &cod, &snd_level, &rest, &vcx, span,
            ) else {
                decline!("register_rec_projs", &ind.name, "tail-{step}");
                return;
            };
            // The walk itself keeps the spelled-out tail: it is what the next
            // entry's components are read off, and reading them off the code
            // would only mean decoding it again.
            cur = structural.apply_local(&LocalSubst::id(&vcx.gamma).extended(payload));
            pair = next;
        }
    }
}

impl GeneratedDefs<'_> {
    /// Does any entry of the record's Σ spine occur in the entries after it?
    ///
    /// This is the whole precondition of the device. The inline walk in
    /// [`Elaborator::project_field`] duplicates its payload once per
    /// occurrence of the entry it substitutes, so a record whose later field
    /// types never mention the earlier fields has a walk that is already
    /// linear and gains nothing from a name — while every record pays the
    /// gate checks that registering the definitions costs. A plain data
    /// record is therefore left exactly as it was.
    ///
    /// Occurrence is decided by *doing* the substitution twice with two
    /// different payloads and comparing: the traversal rewrites a
    /// substitution's tails whatever it does with the variable, so comparing
    /// against the un-substituted tail would report every global reference as
    /// a use. The two payloads are closed and differ, so the results differ
    /// exactly where the binder occurs. Nothing here is type-checked — this
    /// is a syntactic question and both probes are thrown away.
    ///
    /// A wrong answer is only ever a wrong *choice*: `false` keeps the walk
    /// that has always been there, and `true` registers definitions that face
    /// the gate like everything else. That is what makes probing with terms
    /// of the wrong type acceptable here and nowhere else.
    fn record_spine_is_dependent(
        &self,
        vcx: &Cx,
        record_ty: &Type,
        nfields: usize,
        span: Span,
    ) -> bool {
        let mut cur = record_ty.clone();
        let probe =
            |t: &Rc<Type>, x: Term| t.apply_local(&LocalSubst::id(&vcx.gamma).extended(Rc::new(x)));
        for _ in 0..=nfields {
            let Ok(Type::Sigma { snd, .. }) = self.whnf(vcx, &cur, span) else {
                // Not a spine this walk understands: leave it to the walk that
                // will meet the same wall at the use site and report there.
                return false;
            };
            let one = probe(&snd, Term::Zero);
            if one != probe(&snd, Term::TmNat) {
                return true;
            }
            cur = one;
        }
        false
    }
}

impl GeneratedDefsMut<'_> {
    /// `D#famⱼ := λ(v : ⟦D⟧). λ(x : Fⱼ). ⌜Sⱼ⌝`, the Σ tail family at spine
    /// entry `j`, and the annotation that stands for `Sⱼ` afterwards:
    /// `El (D#famⱼ^δ v x)`, scoped in `·, v, x` exactly as `Sⱼ` was.
    ///
    /// A code and not a type, because a code is *checked* rather than
    /// *reduced*: `Sⱼ` mentions the earlier projections, and every kernel
    /// visit to a spelled-out `Sⱼ` reduces those references — down a chain as
    /// long as the spine, copying the annotations at every link. Behind a code
    /// they are terms in a body nobody unfolds until a conversion actually
    /// needs the type.
    ///
    /// **At a telescope (§13).** `tel` is the declaration's own
    /// `(A₁ : Ty l₁)…(v_m : T_m)`, empty for a closed record; the statement is
    /// `Π tel. Π(v : R). Π(x : Fⱼ). Ty l'` and the occurrence applies the
    /// definition to the telescope's binders before `v` and `x`. `R` is the
    /// record's binder type — the *reference* `El (app(D#tycode_fn^δ; θ̄))`
    /// for a parameterized declaration, which is the whole point of §13.
    #[allow(clippy::too_many_arguments)]
    fn push_tail_fam(
        &mut self,
        ind: &Rc<Inductive>,
        step: usize,
        tel: &[(Type, Level)],
        d_ty: &Rc<Type>,
        l: &Level,
        fst: &Rc<Type>,
        fst_level: &Level,
        snd: &Rc<Type>,
        snd_level: &Level,
        vcx: &Cx,
        span: Span,
    ) -> Option<Rc<Type>> {
        let key = GenDef::RecFam(ind.tag, step);
        let code_ty = Type::Ty(snd_level.clone());
        let code_level = Level::succ(snd_level.clone());
        let inner_level = Level::max(fst_level.clone(), code_level.clone());
        // `Π(x : Fⱼ). Ty l'` — scoped in `·, θ̄, v`, where `Fⱼ` is.
        let inner = Type::Pi {
            dom_level: fst_level.clone(),
            cod_level: code_level.clone(),
            dom: Rc::clone(fst),
            cod: Rc::new(code_ty.clone()),
        };
        let (ty, level) = wrap_tel(
            tel,
            Type::Pi {
                dom_level: l.clone(),
                cod_level: inner_level.clone(),
                dom: Rc::clone(d_ty),
                cod: Rc::new(inner),
            },
            Level::max(l.clone(), inner_level.clone()),
        );
        let body = wrap_tel_lam(
            tel,
            Term::Lam {
                dom_level: l.clone(),
                cod_level: inner_level.clone(),
                dom: Rc::clone(d_ty),
                body: Rc::new(Term::Lam {
                    dom_level: fst_level.clone(),
                    cod_level: code_level.clone(),
                    dom: Rc::clone(fst),
                    body: Rc::new(crate::code::code_of(snd)?),
                }),
            },
            Level::max(l.clone(), inner_level),
        );
        self.push_gen_def(key, &ind.name, ty.clone(), level, body, span)
            .ok()?;
        // The occurrence, scoped in `·, θ̄, v, x` — one binder past `vcx`,
        // which is where the Σ's tail lives.
        let mut xcx = vcx.clone();
        xcx.push("x".to_string(), (**fst).clone(), fst_level.clone());
        let fun = self.gen_ref(key)?;
        let (tm, _, _) = saturate(
            &xcx.gamma,
            fun,
            &ty,
            &tel_self_args(tel.len(), 2),
        )?;
        Some(Rc::new(Type::El {
            level: snd_level.clone(),
            tm: Rc::new(tm),
        }))
    }

    /// Push one `Π(v : ⟦D⟧). cod` definition whose body is `λ(v : ⟦D⟧). node`,
    /// and answer with `key^δ v` — the reference that stands for `node` in
    /// everything built afterwards. `None` if the gate refused it, which is
    /// [`GeneratedDefsMut::register_rec_projs`]'s cue to stop and leave the rest
    /// inline.
    ///
    /// Everything handed in is scoped in `·, v` (or, for `dom`, in `·`) and in
    /// the Ψ *before* the push; the reference that comes back is scoped in the
    /// Ψ after it, so a caller that keeps anything else across the call has to
    /// [`shift_global`](Type::shift_global) it by one.
    #[allow(clippy::too_many_arguments)]
    fn push_proj_def(
        &mut self,
        key: GenDef,
        ind: &Rc<Inductive>,
        tel: &[(Type, Level)],
        dom: &Rc<Type>,
        dom_level: &Level,
        cod: &Type,
        cod_level: &Level,
        node: &Rc<Term>,
        vcx: &Cx,
        span: Span,
    ) -> Option<Rc<Term>> {
        let (ty, level) = wrap_tel(
            tel,
            Type::Pi {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: Rc::clone(dom),
                cod: Rc::new(cod.clone()),
            },
            Level::max(dom_level.clone(), cod_level.clone()),
        );
        let body = wrap_tel_lam(
            tel,
            Term::Lam {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: Rc::clone(dom),
                body: Rc::clone(node),
            },
            Level::max(dom_level.clone(), cod_level.clone()),
        );
        self.push_gen_def(key, &ind.name, ty.clone(), level, body, span)
            .ok()?;
        let fun = self.gen_ref(key)?;
        let (tm, _, _) = saturate(
            &vcx.gamma,
            fun,
            &ty,
            &tel_self_args(tel.len(), 1),
        )?;
        Some(Rc::new(tm))
    }
}

impl GeneratedDefs<'_> {
    /// `app(D#projⱼ^δ; ā, v)` and its type, for a projection of field `idx`
    /// off `value` at the instantiation `ā`
    /// (`issues/theorem-field-projection-oom.md`;
    /// `docs/inductives/per-instantiation-type-codes-design.md` §13). `ā` is empty for a
    /// closed record, and `None` comes back whenever the record has no
    /// registered projection or the arguments do not saturate its telescope —
    /// every such site keeps the inline walk.
    /// Did this declaration's projections register under the **dependent**
    /// shape — the closed triple, tail family and all?
    ///
    /// The tail family is the discriminator and is the only one there is: the
    /// simple telescoped device writes its tails out and registers no
    /// [`GenDef::RecFam`], so one Ψ lookup separates the two cells without a
    /// second record of what [`GeneratedDefsMut::register_rec_projs`] decided.
    /// [`crate::inductive::project_field`]'s receiver gate asks, because the
    /// dependent device is exempt from it at every receiver exactly as the
    /// closed one is (`docs/elaborator/telescoped-record-projections-design.md` §4).
    pub(crate) fn rec_projs_are_dependent(&self, tag: u32) -> bool {
        self.types
            .gdefs()
            .abs_for(&GenDef::RecFam(tag, 0))
            .is_some()
    }

    pub(crate) fn rec_proj_ref_at(
        &self,
        cx: &Cx,
        tag: u32,
        idx: usize,
        args: &[Rc<Term>],
        value: &Rc<Term>,
    ) -> Option<(Term, Type, Level)> {
        let key = GenDef::RecProj(tag, idx);
        let fun = self.gen_ref(key)?;
        // The Π is read back out of Ψ rather than remembered from the
        // registration: a stored copy would carry the global indices of the
        // Ψ it was built in, and every declaration since has moved them. The
        // reference's own variable gives the rescoping, exactly as it does for
        // a binding's type in `typing.rs` (`shift_global(v + 1)`).
        let Term::GlobalTm { var, .. } = &fun else {
            return None;
        };
        let abs = *self.types.gdefs().abs_for(&key)? as usize;
        let GlobalBinding::Tm { ty, .. } = self.psi.bindings.get(abs)? else {
            return None;
        };
        let stmt = ty.shift_global(var.rescope());
        let mut spine: Vec<Rc<Term>> = args.to_vec();
        spine.push(Rc::clone(value));
        saturate(&cx.gamma, fun, &stmt, &spine)
    }

    /// The arguments a use site must apply `D`'s telescoped definitions to,
    /// for a receiver whose type is `D` at an instantiation (§13). Two routes,
    /// and both hand back the *emitted* spelling — the same `ā` the type's own
    /// reference carries, so the definition's domain at `ā` and the receiver's
    /// type are one term:
    ///
    /// - the type is already `El (app(D#tycode_fn^δ; ā))`, and its own spine
    ///   is the answer;
    /// - the type is the inline instantiation, and §4.1's hole-match (with
    ///   its proof) recovers them — the arguments [`Self::instance_ref`] would
    ///   build the reference from, exposed rather than re-matched.
    ///
    /// `Some(vec![])` for an unparameterized declaration, which takes no
    /// arguments and needs no recovery.
    pub(crate) fn instance_args(&self, cx: &Cx, ind: &Inductive, ty: &Type) -> Option<Vec<Rc<Term>>> {
        if ind.params.is_empty() && ind.valparams.is_empty() {
            return Some(Vec::new());
        }
        if let Type::El { tm, .. } = ty
            && let Some((GenDef::TyCodeFn(tag), args)) = self.gen_app_of(tm)
            && tag == ind.tag
        {
            return Some(args);
        }
        let (_, args) = self.instance_match(cx, ind, ty, 0, 0)?;
        Some(args)
    }

    /// The value arguments of an instance of `D`, for a diagnostic that has
    /// to say which instance it means (`BitVec(8)`, not `BitVec`). The type
    /// is scoped `under` binders past `cx`, as the speller walks it; the
    /// hole-match is the same checked one [`Self::instance_args`] uses, so a
    /// type that is not an instance declines rather than mis-reads.
    pub(crate) fn display_vargs(&self, cx: &Cx, ind: &Inductive, ty: &Type, under: u32) -> Option<Vec<Rc<Term>>> {
        let np = ind.params.len();
        self.display_args(cx, ind, ty, under).map(|args| args[np..].to_vec())
    }

    /// [`Self::display_vargs`] with the type arguments before them, as
    /// codes: what a source spelling needs to write `D<Ā>(v̄)` whole.
    pub(crate) fn display_args(&self, cx: &Cx, ind: &Inductive, ty: &Type, under: u32) -> Option<Vec<Rc<Term>>> {
        let args = match ty {
            Type::El { tm, .. } => match self.gen_app_of(tm) {
                Some((GenDef::TyCodeFn(tag), args)) if tag == ind.tag => args,
                _ => self.instance_match(cx, ind, ty, under, 0)?.1,
            },
            _ => self.instance_match(cx, ind, ty, under, 0)?.1,
        };
        (args.len() == ind.params.len() + ind.valparams.len()).then_some(args)
    }
}

impl GeneratedDefsMut<'_> {
    /// `D#shape := ⌜S⌝` and `D#arity := λ(x : El (D#shape^δ)). n`, for a
    /// **recursive** declaration whose lowering is `Wf(x : S). n`
    /// (`docs/inductives/wf-shape-code-design.md` §2.1). Runs off `register_ty_code`'s own
    /// lowering, so it inherits that function's boundary verbatim
    /// (unparameterized, unindexed, `tag_of`-routes-back) and the two
    /// registrations always agree about what `⟦D⟧` is.
    ///
    /// Best-effort like every other piece here, and **all-or-nothing**: the
    /// guard entry is written only when both definitions passed the gate, so a
    /// half-registered pair can never hand out half a spelling.
    fn register_wf_slots(&mut self, ind: &Rc<Inductive>, d_ty: &Type, l: &Level, span: Span) {
        let Type::Wf { shape, arity, .. } = d_ty else {
            // Non-recursive: a sum-of-Σs has no slots to name. `TyCode` is the
            // whole story there.
            return;
        };
        let skey = GenDef::ShapeCode(ind.tag);
        let akey = GenDef::ArityFn(ind.tag);
        if self.types.gdefs().contains_key(&skey)
            || self.types.gdefs().contains_key(&akey)
        {
            return;
        }
        // The emission spelling, as a payload code's: embedded field types
        // are `El (F#tycode^δ)`, which is what a constructor value's own
        // payload annotations carry. The literal body made one δ of the
        // reference expose the inline field lowerings instead, walked against
        // those names per constructor (`Instruction`: ~13 K kernel steps).
        let cx = Cx::empty();
        // A shape with at least two constructors names its spine first and is
        // spelled over those names (`issues/recursive-spine-codes.md`): the
        // flat round's move one level down, since `S` *is* a flat sum-of-Σs —
        // the recursive positions live in the arity, not in `S`. One δ of
        // `D#shape` then exposes `D#payload₀^δ + D#suffix₀^δ`, which is what a
        // constructor label's `inl`/`inr` chain carries (`respell_spine` takes
        // the names by position), where the literal body made the kernel walk
        // the inline suffix sums against the reference once per level. The
        // arity's case tree keeps its inline annotations: respelling them
        // moved no miss and cost evaluator steps (the δs are paid wherever
        // the arity is *computed*, not only where it is compared).
        // Measured on `lib/certgen/ir_v1.hthr` + `lib/certgen/certgen_code.hthr`, 2026-10-03.
        let scode = match self.register_spine_codes(ind, d_ty, l, span) {
            Some(named) => named,
            None => {
                // A spine that declined part way pushed its first payloads.
                let emitted = GeneratedDefs(self).respell_ty_deep(&cx, shape, 0);
                let Some(scode) = crate::code::code_of(emitted.as_ref().unwrap_or(shape)) else {
                    return;
                };
                scode
            }
        };
        if self
            .push_gen_def(
                skey,
                &ind.name,
                Type::Ty(l.clone()),
                Level::succ(l.clone()),
                scode.clone(),
                span,
            )
            .is_err()
        {
            return;
        }
        // The λ's domain is the shape *reference* just registered: the arity
        // definition is the one place where writing the shape out again would
        // undo half of what this pair buys.
        let Some(sref) = GeneratedDefs(self).gen_type_ref(skey, l) else {
            return;
        };
        let ty = Type::Pi {
            dom_level: l.clone(),
            cod_level: Level::Zero,
            dom: Rc::new(sref.clone()),
            cod: Rc::new(Type::Nat),
        };
        let body = Term::Lam {
            dom_level: l.clone(),
            cod_level: Level::Zero,
            dom: Rc::new(sref),
            body: Rc::clone(arity),
        };
        if self
            .push_gen_def(akey, &ind.name, ty, l.clone(), body, span)
            .is_ok()
        {
            let shape_decoded = Rc::new(Type::El {
                level: l.clone(),
                tm: Rc::new(scode),
            });
            DeltasMut(self).semantic_commit_gen_wf_slots(
                ind.tag,
                WfSlots {
                    shape: Rc::clone(shape),
                    shape_decoded,
                    arity: Rc::clone(arity),
                    level: l.clone(),
                },
            );
        }
    }
}

impl GeneratedDefs<'_> {
    /// `El (D#shape^δ)` and `app(D#arity^δ; x₀)` for a `Wf`'s slot pair, if and
    /// only if the pair in front of us **is** the one the two definitions were
    /// minted from (design §2.3's guard). `None` is every emission site's cue
    /// to keep the slots inline, exactly as before.
    ///
    /// The shape reference is scoped in `cx`; the arity reference is scoped one
    /// binder deeper, because an arity slot is always read under the shape's
    /// own binder (`x : S`) — that asymmetry is the whole of the bookkeeping
    /// here, and getting it wrong is a kernel `SubstMismatch`, not a wrong
    /// answer.
    pub(crate) fn wf_slot_refs(&self, shape: &Type, arity: &Term) -> Option<(Type, Term)> {
        if !self.types.gdefs().has_wf_slots() {
            return None;
        }
        // A shape spelled over its spine's names decodes to a sum of neutral
        // references, which `tag_of` cannot see through; the inline
        // components behind them name the declaration.
        let ind = self.tag_of(shape).or_else(|| {
            let unspelled = self.unspell_sum_components(&crate::inductive::decoded(shape))?;
            self.tag_of(&unspelled)
        })?;
        let slots = self.types.gdefs().wf_slots(&ind.tag)?;
        let l = &slots.level;
        let (guard_shape, guard_arity) = (&slots.shape, &slots.arity);
        if **guard_arity != *arity {
            return None;
        }
        // The decode copy is `El` of `D#shape`'s *body*: the spelling the
        // kernel's unfolding of the reference gives, over the spine's names
        // and named field types. Either copy names committed definitions
        // only, so both are compared as stored.
        if **guard_shape != *shape && *slots.shape_decoded != *shape {
            return None;
        }
        let sref = self.gen_type_ref(GenDef::ShapeCode(ind.tag), l)?;
        let fun = self.gen_ref(GenDef::ArityFn(ind.tag))?;
        let aref = crate::spelling::checked_app(
            Rc::new(fun),
            l.clone(),
            Level::Zero,
            Rc::new(sref.shift_local(1)),
            // `Nat` binds nothing, so the `App`'s codomain needs no shift.
            Rc::new(Type::Nat),
            Rc::new(Term::Var(LocalVar(0))),
        );
        Some((sref, aref))
    }

    /// The code of the declared type `tag` as a term, with its type and
    /// that type's level: `D#tycode` at its universe for a declaration with
    /// no parameters, `D#tycode_fn` at its statement (a function into a
    /// universe) for one with some. What a generator's `Global` of a type
    /// stands for (`host.rs`).
    pub(crate) fn type_code_term(&self, tag: u32) -> Option<(Term, Type, Level)> {
        if let Some((_, level)) = self.types.gdefs().ty_code(&tag) {
            let level = level.clone();
            let head = self.gen_ref(GenDef::TyCode(tag))?;
            return Some((head, Type::Ty(level.clone()), Level::succ(level)));
        }
        let entry = self.ty_code_fn_entry(tag)?;
        let head = self.gen_ref(GenDef::TyCodeFn(tag))?;
        let ty = Type::clone(&entry.stmt);
        let level = match &ty {
            Type::Ty(level) => Level::succ(level.clone()),
            Type::Pi { dom_level, cod_level, .. } => Level::max(dom_level.clone(), cod_level.clone()),
            _ => return None,
        };
        Some((head, ty, level))
    }

    /// Closed-registration lookup, not the default API for annotations.
    /// Parameterized declarations have a TyCodeFn and deliberately decline
    /// here; emission callers should use [`Elaborator::annotation_type`].
    ///
    /// `El l (D#tycode^δ)` for `inline`, if and only if `inline` **is** the
    /// lowering `D#tycode` was minted from (design §1.3 + the guard note on
    /// [`GenDefs::ty_code`]). `None` means no closed registration matched;
    /// parameterized or component naming may still apply.
    pub(crate) fn closed_type_ref(&self, tag: u32, inline: &Type) -> Option<Type> {
        let (registered, level) = self.types.gdefs().ty_code(&tag)?;
        if **registered != *inline {
            return None;
        }
        self.gen_type_ref(GenDef::TyCode(tag), level)
    }

    /// `f` of the declaration's spine codes, the registry's own copy: it
    /// names committed definitions only, so it is the same type in every
    /// world that can see the declaration
    /// (`crates/kernel/DESIGN.md`, "Constants are addressed from the start
    /// of Ψ"). `None` when there are none.
    fn with_spine<R>(&self, tag: u32, f: impl FnOnce(&SpineCodes) -> R) -> Option<R> {
        self.types.gdefs().spine_codes(&tag).map(f)
    }

    /// `lowered` spelled with the **registered** lowering's own nodes when it
    /// is that lowering ([`GeneratedDefsMut::register_ty_code`]'s guard copy), else as it
    /// came.
    ///
    /// Every guard that decides whether a reference may stand for a
    /// declaration's type or one of its spine components (`closed_type_ref`,
    /// [`Self::spine_refs_by_position`]) is a structural `==` against that
    /// copy, and a freshly lowered type shares no `Rc` with it, so each
    /// constructor value of an `n`-form declaration walked the whole `⟦D⟧`
    /// again (`issues/wide-inductive-constructor-mention-cost.md`). Paid once
    /// here per mention of the type's name, the same order as the lowering
    /// itself, those `==`s then stop at the first shared child. The two are
    /// equal, so which copy stands is a matter of sharing only.
    pub(crate) fn share_registered_lowering(&self, tag: u32, lowered: (Type, Level)) -> (Type, Level) {
        let registered = self
            .types
            .gdefs()
            .ty_code(&tag)
            .map(|(registered, _)| Rc::clone(registered));
        match registered {
            Some(registered) if *registered == lowered.0 => ((*registered).clone(), lowered.1),
            _ => lowered,
        }
    }

    /// [`Self::closed_type_ref`] with the tag read out of the type instead of
    /// supplied: `Some(El (D#tycode^δ))` when `ty` **is** some declaration's
    /// registered lowering, `None` otherwise.
    ///
    /// Two filters, both needed. `tag_of` is a *structural* read and will walk
    /// into a `Sum`/`Σ` to find a tag, so it can name a declaration whose
    /// `⟦D⟧` is not `ty` at all; the structural comparison inside
    /// `closed_type_ref` is what turns that into a decline rather than a wrong
    /// reference. And `tag_of` goes through `decoded`, which leaves an `El` of
    /// a neutral code exactly as it is — so an already-reference-spelled type
    /// declines here too, and this is idempotent.
    /// A second route follows it when it declines
    /// (`docs/inductives/per-instantiation-type-codes-design.md` §4.1): the same tag read
    /// naming a declaration with a code *function*, whose instantiation is
    /// recovered by positional hole-matching and **proved** by re-lowering.
    pub(crate) fn respell_ty(&self, cx: &Cx, ty: &Type) -> Option<Type> {
        self.respell_ty_at(cx, ty, 0, 0)
    }

    /// [`Self::respell_ty`] for an occurrence sitting `d` binders past `cx` in
    /// a world with `g` scratch globals. The closed route mints against `cx`
    /// and shifts (a type equal to the registry's closed copy is itself
    /// closed, so only the substitution tail's length moves); the instance
    /// route mints **at depth**, because an open instance's recovered
    /// arguments mention the binders the walk has crossed and must be carried
    /// verbatim (§4.1's depth paragraph).
    pub(crate) fn respell_ty_at(&self, cx: &Cx, ty: &Type, d: u32, g: u32) -> Option<Type> {
        let ind = self.tag_of(ty)?;
        if let Some(r) = self.closed_type_ref(ind.tag, ty) {
            return Some(if d == 0 { r } else { r.shift_local(d) });
        }
        // The one decline this site can report that the instance route cannot:
        // an *unparameterized* declaration whose tag routed back here and whose
        // registered lowering is not this type — `closed_type_ref`'s structural
        // guard turning a `tag_of` walk into a decline — or one that never
        // registered a whole-type code. The parameterized declines below all
        // print their own reason.
        if ind.params.is_empty() && ind.valparams.is_empty() {
            decline!("respell_ty_at", &ind.name, "no-closed-code");
            return None;
        }
        self.instance_ref(cx, &ind, ty, d, g)
    }

    /// A type of a generic declaration that registered **no** code function
    /// — a tier-2 one such as `Tac<A>`, which names its leaf predicate and
    /// nothing else — spelled as its constructor applied to its type
    /// arguments, `El l (app(λ x̄. ⌜D<El x̄>⌝; ā))`
    /// (issues/higher-kinded-classes.md, piece 1). What
    /// [`Self::respell_ty`] gives a declaration that registered one, for the
    /// one reader that needs an application whatever the head:
    /// the unifier's applied meta, `?M(⌜Nat⌝) ≟ Tac<Nat>`, whose aligned
    /// spine then learns `?M` as the λ. The arguments are recovered the way
    /// [`Self::instance_match`] recovers them, against the code function
    /// computed (not registered) here, and its identity step is what makes
    /// the guess sound. `None` for every other declaration, including one
    /// that registered a code function: [`Self::respell_ty`] is its route.
    ///
    /// Computes the declaration's open lowering per call, and is reached only
    /// from that one unifier arm, after the registered route declined.
    /// [`slot_lambda`] for a written `λ (x: Type) => D<…, x, …>` whose binder
    /// sits exactly at `D`'s declared slot (default: the last parameter) and
    /// nowhere else, checked against a constructor type `Ty l_s → Ty l`
    /// (docs/language/classes/lambda-carrier-instances-design.md §7.3 reader 3): the same term
    /// the unifier learns at a use site, so an instance carrier written this
    /// way and a `?M` solved from `Result<Nat, Bool>` meet structurally. At
    /// the last slot it is η-short, `app(D#tycode_fn^δ; ā)`. `Ok(None)` for
    /// every other λ, which is then checked as an ordinary one.
    pub(crate) fn check_slot_lambda(
        &self,
        cx: &Cx,
        binders: &[heather_syntax::LamBinder],
        body: &heather_syntax::Expr,
        expected: &Type,
        span: Span,
    ) -> R<Option<Term>> {
        let [binder] = binders else { return Ok(None) };
        if binder.implicit {
            return Ok(None);
        }
        let Some((name, targs)) = crate::inductive::named_head(body) else { return Ok(None) };
        let Some(ind) = self.lookup_inductive(name).cloned() else { return Ok(None) };
        if targs.len() != ind.params.len()
            || ind.params.is_empty()
            || !ind.valparams.is_empty()
            || ind.index.is_some()
            || ind.codata
            || !ind.co_index.is_empty()
            || self.shadowed(cx, name)
        {
            return Ok(None);
        }
        let Some(s) = slot_of_lambda(&binder.name, targs) else { return Ok(None) };
        if s != ind.varies.unwrap_or(ind.params.len() - 1) {
            return Ok(None);
        }
        let Type::Pi { dom, cod, .. } = self.whnf(cx, expected, span)? else { return Ok(None) };
        let (Type::Ty(l_s), Type::Ty(want)) = (&*dom, &*cod) else { return Ok(None) };
        let Some(entry) = self.ty_code_fn_entry(ind.tag) else { return Ok(None) };
        if !entry.level.equiv(want) || !entry.param_levels.get(s).is_some_and(|l| l.equiv(l_s)) {
            return Ok(None);
        }
        let mut codes: Vec<Rc<Term>> = Vec::with_capacity(targs.len());
        for (i, targ) in targs.iter().enumerate() {
            if i == s {
                codes.push(Rc::new(Term::Zero));
                continue;
            }
            let (t, l) = self.elab_ty(cx, targ)?;
            if !entry.param_levels[i].equiv(&l) {
                return Ok(None);
            }
            codes.push(Rc::new(crate::expr::ExprElab::quote_type_at(self.0, cx, &t, &l, &l, span)?));
        }
        if s + 1 == codes.len() {
            codes.pop();
            return Ok(self.code_fn_prefix(cx, ind.tag, &codes));
        }
        let Some(head) = self.gen_ref(GenDef::TyCodeFn(ind.tag)) else { return Ok(None) };
        Ok(Some(slot_lambda(&head, &codes, s, l_s.clone(), want.clone())))
    }

    /// A type `El(app(D#tycode_fn^δ; a₀ … a_{n−1}))` read as the type
    /// constructor at `D`'s **declared** slot `s` applied to `a_s`
    /// (docs/language/classes/lambda-carrier-instances-design.md §7.2): the pair
    ///
    /// ```text
    /// ( λ (x: Ty l_s). app(D#tycode_fn^δ; a₀↑ … a_{s−1}↑, x, a_{s+1}↑ … a_{n−1}↑),  a_s )
    /// ```
    ///
    /// for the unifier's applied meta `?M(p) ≟ D<ā>`, which then learns `?M`
    /// as the λ and pairs `p` with `a_s`. `None` when `D` declares no slot or
    /// its slot is the last parameter: the aligned spine already learns the
    /// η-short `app(D#tycode_fn^δ; a₀ … a_{n−2})` there.
    pub(crate) fn slot_view(&self, tm: &Term) -> Option<(Term, Term)> {
        let (GenDef::TyCodeFn(tag), args) = self.gen_app_of(tm)? else { return None };
        let ind = self.types.by_tag(tag)?;
        let s = ind.varies?;
        if s + 1 == ind.params.len() || args.len() != ind.params.len() || !ind.valparams.is_empty() {
            return None;
        }
        let entry = self.ty_code_fn_entry(tag)?;
        let mut head = tm;
        while let Some((fun, _)) = crate::spelling::app_of(head) {
            head = fun;
        }
        let lam = slot_lambda(head, &args, s, entry.param_levels.get(s)?.clone(), entry.level.clone());
        Some((lam, (*args[s]).clone()))
    }

    pub(crate) fn constructor_spelling(&self, cx: &Cx, ty: &Type, span: Span) -> Option<Type> {
        // Primitive `∥A∥` as a `Type → Type` constructor (`λ A => ⌜∥El A∥⌝`),
        // letting `Bind` / `Pointed` resolve directly on `∥A∥` with no wrapper
        // record (issues/proof-worlds-native-inside.md).
        if let Type::Squash { level, ty: inner } = &*crate::inductive::decoded(ty)
            && let Some(arg) = crate::code::code_of(inner)
        {
            let lam = Term::Lam {
                dom_level: level.plus(1),
                cod_level: level.plus(1),
                dom: Rc::new(Type::Ty(level.clone())),
                body: Rc::new(Term::TmSquash {
                    level: level.clone(),
                    ty: Rc::new(Term::Var(LocalVar(0))),
                }),
            };
            return Some(Type::El {
                level: level.clone(),
                tm: Rc::new(Term::AppAt { fun: Rc::new(lam), arg: Rc::new(arg) }),
            });
        }
        let ind = self.tag_of(ty)?;
        // A codata declaration and one with value parameters after its type
        // parameters (`CoTree<R>(E)`) have a constructor too: the value
        // arguments are fixed inside the λ, as the leading type arguments
        // are (issues/codata-type-constructor-carrier.md).
        if ind.params.is_empty()
            || ind.index.is_some()
            || !ind.co_index.is_empty()
            || !ind.members.is_empty()
            || self.ty_code_fn_entry(ind.tag).is_some()
        {
            return None;
        }
        let profile = vec![Level::Zero; ind.params.len()];
        let at = self.tycode_fn_at_profile(&ind, &profile, span)?;
        let entry = TyCodeFn {
            template: Rc::new(at.template),
            stmt: Rc::new(at.ty),
            param_levels: at.targs.iter().map(|(_, l)| l.clone()).collect(),
            level: at.l,
        };
        let (level, args) = self.instance_match_entry(cx, &ind, &entry, ty, 0, 0)?;
        let np = ind.params.len();
        let mut head = if ind.valparams.is_empty() {
            Inductives(self).generic_former_lambda(cx, &ind, &entry.param_levels, span).ok()?
        } else {
            // The value arguments are fixed under the type binders, so none
            // of their types may read a type parameter (`Parser<T>(x: T)`
            // would make the fixed `x` ill typed at any other `T`).
            let mut tel = (*entry.stmt).clone();
            let mut doms = Vec::new();
            while let Type::Pi { dom, cod, .. } = tel {
                doms.push(dom);
                tel = (*cod).clone();
            }
            for (k, dom) in doms.iter().enumerate().skip(np) {
                if (0..np).any(|i| crate::unification::mentions_binder(dom, k as u32, (k - 1 - i) as u32)) {
                    return None;
                }
            }
            let mut cur = Type::clone(&entry.stmt);
            let mut vargs = Vec::with_capacity(ind.valparams.len());
            for (k, arg) in args.iter().enumerate() {
                let Type::Pi { dom_level, dom, cod, .. } = cur else { return None };
                if k >= np {
                    vargs.push(((**arg).clone(), (*dom).clone(), dom_level));
                }
                cur = cod.apply_local(&id_subst_at(cx, 0).extended(Rc::clone(arg)));
            }
            Inductives(self).generic_former_lambda_with_values(cx, &ind, &vargs, &entry.param_levels, span).ok()?
        };
        // The constructor's own type: the statement's type binders over
        // `Ty l`, without the value binders the constructor fixed.
        let former = if ind.valparams.is_empty() {
            Rc::clone(&entry.stmt)
        } else {
            let mut doms = Vec::with_capacity(np);
            let mut tel = (*entry.stmt).clone();
            while doms.len() < np {
                let Type::Pi { dom_level, dom, cod, .. } = tel else { return None };
                doms.push((dom_level, dom));
                tel = (*cod).clone();
            }
            let mut ty = Type::Ty(entry.level.clone());
            let mut ty_level = Level::succ(entry.level.clone());
            for (dom_level, dom) in doms.into_iter().rev() {
                ty = Type::Pi { dom_level: dom_level.clone(), cod_level: ty_level.clone(), dom, cod: Rc::new(ty) };
                ty_level = Level::max(dom_level, ty_level);
            }
            Rc::new(ty)
        };
        let mut cur = Type::clone(&former);
        for arg in args.iter().take(np) {
            let Type::Pi {
                dom_level,
                cod_level,
                dom,
                cod,
            } = cur
            else {
                return None;
            };
            head = crate::spelling::checked_app(
                Rc::new(head),
                dom_level,
                cod_level,
                dom,
                Rc::clone(&cod),
                Rc::clone(arg),
            );
            cur = cod.apply_local(&id_subst_at(cx, 0).extended(Rc::clone(arg)));
        }
        matches!(cur, Type::Ty(_)).then_some(Type::El {
            level,
            tm: Rc::new(head),
        })
    }

    /// `El l (app(D#tycode_fn^δ; ā))` for an inline instantiation of a
    /// parameterized or value-indexed declaration (§4.1). Two steps, and the
    /// second is what makes the first sound: the arguments are **guessed** by
    /// positional hole-matching against the registered open template, and the
    /// template at that guess is then required to be the subject
    /// syntactically.
    /// The matcher may be as incomplete as convenient and can never be wrong,
    /// so every shape it cannot place — an unfamiliar former, a value
    /// parameter at a slot the type walk does not pass, a level profile other
    /// than the registered one — is today's inline spelling.
    ///
    /// The recovered arguments are themselves emitted before the spine is
    /// built, so a nested instantiation composes references at every level
    /// and no literal is left anywhere.
    fn instance_ref(&self, cx: &Cx, ind: &Inductive, ty: &Type, d: u32, g: u32) -> Option<Type> {
        let (level, args) = self.instance_match(cx, ind, ty, d, g)?;
        let Some(spine) = self.gen_spine(cx, ind.tag, &args, d) else {
            decline!("instance_ref", &ind.name, "spine");
            return None;
        };
        Some(Type::El {
            level,
            tm: Rc::new(spine),
        })
    }

    /// The registered [`TyCodeFn`] of a declaration: its template and the
    /// statement of `D#tycode_fn`, as stored. Both name committed
    /// definitions only, so they are the same terms in every world that can
    /// see the declaration, whatever was committed or pushed since
    /// (`crates/kernel/DESIGN.md`, "Constants are addressed from the start
    /// of Ψ"). Until 2026-11-10 a reader had to say which world it compared
    /// in, and the entry was rescoped to it at every read
    /// (`docs/elaborator/telescoped-record-projections-design.md` §2.1).
    pub(crate) fn ty_code_fn_entry(&self, tag: u32) -> Option<TyCodeFn> {
        self.types.gdefs().ty_code_fn(&tag).cloned()
    }

    /// `body[ā]` for an application `u^δ ā` of the registered definition
    /// `key` whose arguments are scoped in a context of `len` entries over
    /// `base`: the stored body, its leading `λ`s peeled one per argument
    /// and instantiated. `None` when `key` is not
    /// registered or has fewer `λ`s than arguments. The structural readers of
    /// a named codata signature unfold through this
    /// (`docs/inductives/codata-named-signature-design.md` §3).
    pub(crate) fn unfold_gen_app(&self, key: GenDef, args: &[Rc<Term>]) -> Option<Term> {
        let abs = *self.types.gdefs().abs_for(&key)?;
        let (_, body) = NameLookup(self).global_body_at(abs as usize)?;
        let mut cur: &Term = &body;
        for _ in args {
            let Term::Lam { body, .. } = cur else {
                return None;
            };
            cur = body;
        }
        let subst = LocalSubst { tail: SubstTail::Empty, terms: args.to_vec() };
        Some(cur.apply_local(&subst))
    }

    /// [`Self::instance_ref`]'s two steps without the spine: the recovered
    /// arguments, **emitted**, and the instantiation's level. Split out so
    /// that a use site which needs the same `ā` for a *different* definition
    /// over the same telescope — a record's projections (§13) — asks the one
    /// question rather than re-matching.
    pub(crate) fn instance_match(
        &self,
        cx: &Cx,
        ind: &Inductive,
        ty: &Type,
        d: u32,
        g: u32,
    ) -> Option<(Level, Vec<Rc<Term>>)> {
        let _phase = crate::stats::guard(crate::stats::Timer::InstanceMatch);
        let key = crate::attempt::InstanceMatchKey {
            tag: ind.tag,
            base: match cx.gamma.base {
                CtxBase::Nil => None,
                CtxBase::Var(v) => Some(v.key()),
            },
            len: cx.gamma.entries.len(),
            d,
            g,
            scope: self.psi.bindings.len() as u32,
            for_motive: self.attempt.folding_for_motive.get(),
        };
        if let Some((_, known)) = self.attempt.instance_matches.borrow().get(&key).and_then(|seen| seen.iter().find(|(t, _)| t == ty)) {
            return known.clone();
        }
        let found = self.instance_match_uncached(cx, ind, ty, d, g);
        self.attempt.instance_matches.borrow_mut().entry(key).or_default().push((ty.clone(), found.clone()));
        found
    }

    /// [`Self::instance_match`] without its memo; `instance_match_calls`
    /// counts these.
    fn instance_match_uncached(
        &self,
        cx: &Cx,
        ind: &Inductive,
        ty: &Type,
        d: u32,
        g: u32,
    ) -> Option<(Level, Vec<Rc<Term>>)> {
        crate::stats::count(crate::stats::Counter::InstanceMatchCalls);
        let Some(entry) = self.ty_code_fn_entry(ind.tag) else {
            decline!("instance_match", &ind.name, "no-tycode-fn");
            return None;
        };
        self.instance_match_entry(cx, ind, &entry, ty, d, g)
    }

    /// [`Self::instance_match_uncached`] against a given code function's
    /// `entry` — the registered one, or one computed for a declaration that
    /// registered none ([`Self::constructor_spelling`]). The identity step
    /// below is what makes either sound: the template at the recovered
    /// arguments must be the subject.
    fn instance_match_entry(
        &self,
        cx: &Cx,
        ind: &Inductive,
        entry: &TyCodeFn,
        ty: &Type,
        d: u32,
        g: u32,
    ) -> Option<(Level, Vec<Rc<Term>>)> {
        let np = entry.param_levels.len();
        let arity = pi_arity(&entry.stmt);
        if arity != np + ind.valparams.len() {
            decline!("instance_match", &ind.name, "arity-profile");
            return None;
        }
        let mut holes = Holes {
            el: self,
            g,
            total: arity as u32,
            np: np as u32,
            types: vec![None; np],
            values: vec![None; arity - np],
            constructor_values: self.attempt.folding_for_motive.get(),
            needs_proof: false,
            why: None,
        };
        if holes.ty(&entry.template, ty, 0).is_none() {
            // The former pair the walk stopped on, not just "hole-match":
            // that is the next line of §2.2's list, and without it a reader
            // has to re-derive it from the source every time.
            let (t, s) = holes.why.unwrap_or(("?", "level-profile"));
            decline!("instance_match", &ind.name, "hole-match-{t}/{s}");
            return None;
        }
        let Holes { types, values, needs_proof, .. } = holes;
        let Some(codes) = types.into_iter().collect::<Option<Vec<Rc<Term>>>>() else {
            decline!("instance_match", &ind.name, "unplaced-type-param");
            return None;
        };
        let Some(values) = values.into_iter().collect::<Option<Vec<Rc<Term>>>>() else {
            decline!("instance_match", &ind.name, "unplaced-value-param");
            return None;
        };
        // Step 2, the proof. What has to be true is that the reference's own
        // meaning is this type, and the reference's meaning is exactly the
        // template at the recovered arguments — so that is what is compared,
        // rather than a second lowering that would have to agree with the
        // template anyway (§4.1, amended 2026-09-10).
        //
        // When `needs_proof` is false, pass 1 already visited every sub-node
        // with the exact same structural/see-through/decoded rules and every
        // fallback `==` / template-side unfold was on a hole-free subtree, so
        // `proof.ty(&instance_of_template(entry, &inline), ty, 0)` is
        // guaranteed to succeed without materializing `copy` or walking `ty` a
        // second time (`issues/instance-match-walks-the-template-twice.md`).
        let run_proof = || -> Option<()> {
            let mut inline: Vec<Rc<Term>> = Vec::with_capacity(codes.len() + values.len());
            inline.extend(codes.iter().map(Rc::clone));
            inline.extend(values.iter().map(Rc::clone));
            let copy = instance_of_template(entry, &inline);
            let mut proof = Holes {
                el: self,
                g,
                total: 0,
                np: 0,
                types: Vec::new(),
                values: Vec::new(),
                constructor_values: self.attempt.folding_for_motive.get(),
                needs_proof: false,
                why: None,
            };
            if proof.ty(&copy, ty, 0).is_none() {
                let (t, s) = proof.why.unwrap_or(("?", "level-profile"));
                decline!("instance_match", &ind.name, "identity-match-{t}/{s}");
                return None;
            }
            Some(())
        };
        if needs_proof {
            run_proof()?;
        } else {
            #[cfg(debug_assertions)]
            if crate::readback::sampled() {
                assert!(
                    run_proof().is_some(),
                    "single-pass instance_match accepted `{}` where step 2 declined",
                    ind.name
                );
            }
        }
        // The arguments the reference will carry: a type argument goes
        // through `emit_ty_in` and `code_of` first (§4.1), so
        // `List<BitVec(8)>` becomes `app(List#tycode_fn^δ;
        // app(BitVec#tycode_fn^δ; 8))` with no literal at any level.
        //
        // The *type* a recovered code stands for is `decode_deep (El l c)`
        // (§2.3) — derived here, where the emission needs it, rather than
        // carried alongside the code and kept in step with it. A declined
        // emission keeps the recovered code itself, which is already the
        // spelling the subject wrote.
        let mut args: Vec<Rc<Term>> = Vec::with_capacity(codes.len() + values.len());
        for (c, level) in codes.iter().zip(&entry.param_levels) {
            // Primitive/variable codes never respell under `respell_ty_deep_in`.
            if matches!(
                &**c,
                Term::TmNat
                    | Term::TmUnit { .. }
                    | Term::TmEmpty { .. }
                    | Term::TmSEmpty { .. }
                    | Term::TmTy(_)
                    | Term::Var(_)
            ) {
                args.push(Rc::clone(c));
                continue;
            }
            let t = crate::inductive::decode_code_deep(level, c);
            match self.respell_ty_deep_in(cx, &t, d, g) {
                Some(emitted) => {
                    let Some(code) = crate::code::code_of_to_rc(&emitted) else {
                        decline!("instance_match", &ind.name, "emitted-argument-not-quotable");
                        return None;
                    };
                    args.push(code);
                }
                None => args.push(Rc::clone(c)),
            }
        }
        args.extend(values.iter().map(Rc::clone));
        Some((entry.level.clone(), args))
    }

    /// The application spine of a code function at recovered arguments, with
    /// each `App`'s annotations read off the definition's own `Π` as it is
    /// walked — which is where a dependent telescope's later domains come
    /// from.
    /// `El (app(D#tycode_fn^δ; ā))` with its level: the type of declaration
    /// `tag` at arguments recovered from another of its instantiations
    /// ([`Self::instance_match`]). A merged class's dictionary is assembled at
    /// its parents' types read this way (`Elaborator::join_parents`).
    pub(crate) fn instance_type_at(&self, cx: &Cx, tag: u32, args: &[Rc<Term>]) -> Option<(Type, Level)> {
        let entry = self.ty_code_fn_entry(tag)?;
        let mut cur = Type::clone(&entry.stmt);
        for arg in args {
            let Type::Pi { cod, .. } = cur else { return None };
            cur = cod.apply_local(&id_subst_at(cx, 0).extended(Rc::clone(arg)));
        }
        let Type::Ty(level) = cur else { return None };
        let spine = self.gen_spine(cx, tag, args, 0)?;
        Some((Type::El { level: level.clone(), tm: Rc::new(spine) }, level))
    }

    /// `app(D#tycode_fn^δ; ā)` for a **leading** prefix `ā` of the code
    /// function's parameters, in `cx`: the type constructor that fixes them
    /// and abstracts the rest, η-short (docs/language/classes/lambda-carrier-instances-design.md
    /// §7.2). With every argument given it is [`Self::gen_spine`]'s spine.
    pub(crate) fn code_fn_prefix(&self, cx: &Cx, tag: u32, args: &[Rc<Term>]) -> Option<Term> {
        let entry = self.ty_code_fn_entry(tag)?;
        let mut head = self.gen_ref(GenDef::TyCodeFn(tag))?;
        let mut cur = Type::clone(&entry.stmt);
        for arg in args {
            let Type::Pi {
                dom_level,
                cod_level,
                dom,
                cod,
            } = cur
            else {
                return None;
            };
            head = crate::spelling::checked_app(
                Rc::new(head),
                dom_level,
                cod_level,
                dom,
                Rc::clone(&cod),
                Rc::clone(arg),
            );
            cur = cod.apply_local(&id_subst_at(cx, 0).extended(Rc::clone(arg)));
        }
        Some(head)
    }

    fn gen_spine(&self, cx: &Cx, tag: u32, args: &[Rc<Term>], d: u32) -> Option<Term> {
        let entry = self.ty_code_fn_entry(tag)?;
        let mut head = self.gen_ref(GenDef::TyCodeFn(tag))?;
        let mut cur = Type::clone(&entry.stmt);
        for arg in args {
            let Type::Pi {
                dom_level,
                cod_level,
                dom,
                cod,
            } = cur
            else {
                return None;
            };
            head = crate::spelling::checked_app(
                Rc::new(head),
                dom_level,
                cod_level,
                dom,
                Rc::clone(&cod),
                Rc::clone(arg),
            );
            cur = cod.apply_local(&id_subst_at(cx, d).extended(Rc::clone(arg)));
        }
        matches!(cur, Type::Ty(_)).then_some(head)
    }

    /// `El (D#payloadₖ^δ)` or `El (D#suffixₖ^δ)` for `ty`, if and only if
    /// `ty` **is** the `k`-th component of the spine `D`'s codes were minted
    /// from ([`GenDefLayer::spine_codes`]'s guard) — the spine-level twin of
    /// [`Self::closed_type_ref`], found by a scan over the registered components.
    /// `None` is the cue to keep the inline spelling.
    ///
    /// **Not** a fallback of [`Self::respell_ty`], deliberately: a scan
    /// matches components by value, not by position, and while the tag was a
    /// binary Σ-nest (until 2026-09-26) the nullary payload `Σ(Unit). Unit` of
    /// the declaration with nominal tag 0 was also the digit-1 component of
    /// every other declaration's *tag type* — so a scan reached from a deep
    /// walk spelled the tag types inside
    /// every later lowering as `El (Bool#payload₀^δ)`, convertible and
    /// unreadable (81 failures on the 2026-09-06 full suite). Only
    /// [`Self::spine_refs_by_position`] hands these out at emission, where
    /// the whole spine's tag says whose components they are.
    #[cfg(test)]
    pub(crate) fn spine_type_ref(&self, cx: &Cx, tag: u32, ty: &Type) -> Option<Type> {
        self.with_spine(tag, |codes| {
            if let Some((k, (_, l))) = codes.ctors.iter().enumerate().find(|(_, (c, _))| **c == *ty) {
                return self.gen_type_ref(GenDef::PayloadCode(tag, k), l);
            }
            let (j, (_, l)) = codes.nodes.iter().enumerate().skip(1).find(|(_, (t, _))| **t == *ty)?;
            self.spine_node_ref(tag, j, l)
        })?
    }

    /// The reference for `Spine::nodes[j]`: `D#suffix_{j-1}`, and none for
    /// the whole sum, which is never a side of a `+`.
    fn spine_node_ref(&self, tag: u32, j: usize, l: &Level) -> Option<Type> {
        self.gen_type_ref(GenDef::SuffixCode(tag, j.checked_sub(1)?), l)
    }

    /// [`GeneratedDefs::spine_type_ref`] **by position**, for the emission copy of a
    /// spine ([`Inductives::respell_spine`]): component `k` of `spine` takes
    /// its reference when it is structurally the registered component `k`,
    /// so the guard is one comparison per component rather than a scan, and
    /// two constructors with identical payloads keep their own names. `None`
    /// when the declaration has no spine codes or the spines disagree in
    /// length, which is every caller's cue to fall back to the deep respell.
    pub(crate) fn spine_refs_by_position(
        &self,
        tag: u32,
        spine: &crate::inductive::Spine,
    ) -> Option<(Vec<Option<Type>>, Vec<Option<Type>>)> {
        if !self.types.gdefs().has_spine_codes() {
            return None;
        }
        self.with_spine(tag, |codes| {
            let n = codes.ctors.len();
            if spine.ctors.len() != n || spine.nodes.len() != codes.nodes.len() {
                return None;
            }
            let (ctor_same, node_same) = spine_agreement(spine, codes);
            let ctors = ctor_same
                .iter()
                .zip(&codes.ctors)
                .enumerate()
                .map(|(k, (same, (_, l)))| {
                    same.then(|| self.gen_type_ref(GenDef::PayloadCode(tag, k), l))
                        .flatten()
                })
                .collect();
            let nodes = node_same
                .iter()
                .zip(&codes.nodes)
                .enumerate()
                .map(|(j, (same, (_, l)))| {
                    same.then(|| self.spine_node_ref(tag, j, l))
                        .flatten()
                })
                .collect();
            Some((ctors, nodes))
        })?
    }

    /// The `Wf` slot **pair** in the emission spelling: the two components
    /// respelled together or not at all.
    ///
    /// Not [`Elaborator::emit_ty`] of the former they reconstitute: a slot holds the
    /// *component*, and since
    /// `docs/inductives/per-instantiation-type-codes-design.md` a monomorphized `Wf` has
    /// a name for the whole — which is exactly what may not stand here
    /// (`docs/inductives/wf-shape-code-design.md` §2, §8). `None` keeps both slots as
    /// they are, which is what every caller does with it.
    pub(crate) fn emit_wf_slots(
        &self,
        cx: &Cx,
        shape: &Type,
        arity: &Term,
        depth: u32,
    ) -> Option<(Rc<Type>, Rc<Term>)> {
        let shape = self.emit_ty(cx, shape, depth)?;
        let arity = self.respell_arity_at(cx, arity, depth + 1, 0).ok()??;
        Some((Rc::new(shape), Rc::new(arity)))
    }
}

impl Elaborator {
    /// **The one emission chokepoint** for an annotation slot's spelling
    /// (`docs/elaborator/annotation-component-respell-design.md` §2.5): the inline form
    /// where the decode handed back a code literal
    /// ([`crate::inductive::decode_deep`]), with registered sub-lowerings then
    /// respelled as references ([`GeneratedDefs::respell_ty_deep`]). `None` when both
    /// leave it alone, so the caller keeps its original and its sharing.
    ///
    /// Every constructor of a `Term`/`Type` **annotation** slot in the
    /// elaborator goes through this; a structural read keeps the inline copy
    /// (`docs/inductives/wf-shape-code-design.md` §4). `emission_walk` reports any slot
    /// this would still change.
    /// Use [`Self::annotation_type`] when writing an annotation and only use
    /// this optional form when the caller needs to distinguish a rewrite
    /// from an unchanged type (e.g. the emission walker or shared Rc slots).
    pub(crate) fn emit_ty(&self, cx: &Cx, ty: &Type, depth: u32) -> Option<Type> {
        GeneratedDefs(self).emit_ty_in(cx, ty, depth, 0)
    }

    /// Default representation for an emitted annotation: closed references,
    /// parameterized instances and component respelling all go through the
    /// same policy. A declined rewrite keeps the original type, so callers
    /// cannot accidentally omit a naming route when choosing a fallback.
    ///
    /// `depth` counts binders beyond `cx`, exactly as in [`Self::emit_ty`].
    /// This is for annotations only: structural readers keep their original
    /// type, and Wf shape/arity slots use [`GeneratedDefs::emit_wf_slots`] together.
    pub(crate) fn annotation_type(&self, cx: &Cx, ty: &Type, depth: u32) -> Type {
        self.emit_ty(cx, ty, depth).unwrap_or_else(|| ty.clone())
    }
}

impl GeneratedDefs<'_> {
    /// [`Elaborator::emit_ty`] for a slot living in an application's **scratch
    /// world** ([`Self::respell_ty_deep_in`]'s `scratch`).
    pub(crate) fn emit_ty_in(&self, cx: &Cx, ty: &Type, depth: u32, scratch: u32) -> Option<Type> {
        match crate::inductive::decode_deep(ty) {
            Some(inline) => Some(
                self.respell_ty_deep_in(cx, &inline, depth, scratch)
                    .unwrap_or(inline),
            ),
            None => self.respell_ty_deep_in(cx, ty, depth, scratch),
        }
    }

    /// [`Self::respell_ty`] applied **component-wise**
    /// (`docs/elaborator/annotation-component-respell-design.md`): rebuild `ty` with
    /// every sub-type that *is* a registered declaration's lowering replaced
    /// by its `El (D#tycode^δ)` reference. `None` when nothing respelled, so
    /// callers keep their original (and its sharing) untouched.
    ///
    /// `depth` is how many binders `ty` sits under, past `cx` — the reference
    /// is minted against `cx` and shifted by `depth` plus however many binders
    /// the walk itself crosses (`Pi` cod, `Sigma` snd). Sound because a type
    /// that compares equal to the registry's **closed** copy is itself closed,
    /// so the shift only fixes the substitution tail's length, exactly as the
    /// `match`-motive respell's `shift_local(1)` does.
    ///
    /// Only **type** components are walked (`Pi`, `Sigma`, `Sum`, `Vec` elem,
    /// `Wf` shape, `Id`/`SEq` ty). Terms inside types — `Id` endpoints, `Vec`
    /// lengths, `El` codes — are not: annotations live in type slots, and the
    /// statement-side cascade (design §2.1) makes newly emitted terms small at
    /// the source. An `El`-headed reference declines at the top (`respell_ty`
    /// is idempotent) and has no walked components, so this is idempotent too.
    pub(crate) fn respell_ty_deep(&self, cx: &Cx, ty: &Type, depth: u32) -> Option<Type> {
        self.respell_ty_deep_in(cx, ty, depth, 0)
    }

    /// [`Self::respell_ty_deep`] for a type living in an application's
    /// **scratch world** (`application.rs`'s `apply_implicit`): `scratch`
    /// metavariables sit below the committed globals there, so every
    /// reference this mints is shifted past them, while the walk compares
    /// the components exactly as they are. A component that mentions a
    /// committed global compares unequal to the registry's copy in that
    /// world and simply declines — conservative, never a wrong reference.
    pub(crate) fn respell_ty_deep_in(
        &self,
        cx: &Cx,
        ty: &Type,
        depth: u32,
        scratch: u32,
    ) -> Option<Type> {
        let gdefs = self.types.gdefs();
        if !gdefs.has_ty_codes() && !gdefs.has_ty_code_fns() {
            return None;
        }
        self.respell_deep_at(cx, ty, depth, scratch)
    }

    fn respell_deep_at(&self, cx: &Cx, ty: &Type, d: u32, g: u32) -> Option<Type> {
        if let Some(r) = self.respell_ty_at(cx, ty, d, g) {
            return Some(r);
        }
        // One arm per former with type components; `or` keeps the sibling
        // untouched (sharing preserved) when only one side respells.
        let or = |orig: &Rc<Type>, new: Option<Type>| match new {
            Some(t) => Rc::new(t),
            None => Rc::clone(orig),
        };
        match ty {
            Type::Pi {
                dom_level,
                cod_level,
                dom,
                cod,
            } => {
                let ndom = self.respell_deep_at(cx, dom, d, g);
                let ncod = self.respell_deep_at(cx, cod, d + 1, g);
                if ndom.is_none() && ncod.is_none() {
                    return None;
                }
                Some(Type::Pi {
                    dom_level: dom_level.clone(),
                    cod_level: cod_level.clone(),
                    dom: or(dom, ndom),
                    cod: or(cod, ncod),
                })
            }
            Type::Sigma {
                fst_level,
                snd_level,
                fst,
                snd,
            } => {
                let nfst = self.respell_deep_at(cx, fst, d, g);
                let nsnd = self.respell_deep_at(cx, snd, d + 1, g);
                if nfst.is_none() && nsnd.is_none() {
                    return None;
                }
                Some(Type::Sigma {
                    fst_level: fst_level.clone(),
                    snd_level: snd_level.clone(),
                    fst: or(fst, nfst),
                    snd: or(snd, nsnd),
                })
            }
            Type::Sum {
                lhs_level,
                rhs_level,
                lhs,
                rhs,
            } => {
                let nl = self.respell_deep_at(cx, lhs, d, g);
                let nr = self.respell_deep_at(cx, rhs, d, g);
                if nl.is_none() && nr.is_none() {
                    return None;
                }
                Some(Type::Sum {
                    lhs_level: lhs_level.clone(),
                    rhs_level: rhs_level.clone(),
                    lhs: or(lhs, nl),
                    rhs: or(rhs, nr),
                })
            }
            Type::Vec { level, elem, len } => {
                let ne = self.respell_deep_at(cx, elem, d, g)?;
                Some(Type::Vec {
                    level: level.clone(),
                    elem: Rc::new(ne),
                    len: Rc::clone(len),
                })
            }
            Type::Wf {
                level,
                shape,
                arity,
            } => {
                // Reached only for a lowering the registry does not name
                // (parameterized, hence monomorphized — `Box<Ir>`), whose
                // *components* may still be registered lowerings.
                //
                // The arity goes with the shape, or neither goes: the arity
                // is a constant case tree whose `Case` annotations are the
                // shape's own components, and the kernel checks that tree
                // under `x : shape` at every occurrence of this `Wf` — so a
                // respelled shape over an inline arity is a *mismatch* the
                // kernel pays in the value domain, once per annotation, over
                // the whole inline component (a `List<Instruction>` value's
                // every `Wf` copy walked `⟦Instruction⟧`: 813 queries, 3.1 s
                // of the five-node FunctionIR/x86 module, measured
                // 2026-09-06; `issues/inductive-spelling-codes-nonrecursive.md`).
                // Spelled alike, the two compare syntactically. An arity of
                // any other form keeps the whole `Wf` inline, which is also
                // consistent.
                let ns = self.respell_deep_at(cx, shape, d, g)?;
                let na = self.respell_arity_at(cx, arity, d + 1, g).ok()??;
                Some(Type::Wf {
                    level: level.clone(),
                    shape: Rc::new(ns),
                    arity: Rc::new(na),
                })
            }
            Type::Id {
                level,
                ty,
                lhs,
                rhs,
            } => {
                let nt = self.respell_deep_at(cx, ty, d, g)?;
                Some(Type::Id {
                    level: level.clone(),
                    ty: Rc::new(nt),
                    lhs: Rc::clone(lhs),
                    rhs: Rc::clone(rhs),
                })
            }
            Type::SEq {
                level,
                ty,
                lhs,
                rhs,
            } => {
                let nt = self.respell_deep_at(cx, ty, d, g)?;
                Some(Type::SEq {
                    level: level.clone(),
                    ty: Rc::new(nt),
                    lhs: Rc::clone(lhs),
                    rhs: Rc::clone(rhs),
                })
            }
            _ => None,
        }
    }

    /// The arity term of a monomorphized `Wf` with the `Case` annotations of
    /// its constant case tree respelled by [`Self::respell_deep_at`] at the
    /// binder depth each sits under, so that `Wf(shape_e). arity_e` is one
    /// spelling end to end (the `Wf` arm above). `d` is the depth of the
    /// arity's own scope (the shape's binder included).
    ///
    /// `Ok(None)` when nothing respelled, `Err(())` when the term is not of
    /// the form `lower_arity` writes — a case tree over literals, `Succ`s and
    /// variables; a container's length projection is a `fst`/`snd` chain
    /// with its own Σ annotations and is declined rather than walked. Either
    /// way the caller keeps the whole `Wf` inline.
    fn respell_arity_at(&self, cx: &Cx, t: &Term, d: u32, g: u32) -> Result<Option<Term>, ()> {
        match t {
            Term::Case {
                lhs_level,
                rhs_level,
                motive_level,
                lhs,
                rhs,
                motive,
                case_l,
                case_r,
                scrut,
            } => {
                if **motive != Type::Nat {
                    return Err(());
                }
                let nl = self.respell_deep_at(cx, lhs, d, g);
                let nr = self.respell_deep_at(cx, rhs, d, g);
                let cl = self.respell_arity_at(cx, case_l, d + 1, g)?;
                let cr = self.respell_arity_at(cx, case_r, d + 1, g)?;
                if nl.is_none() && nr.is_none() && cl.is_none() && cr.is_none() {
                    return Ok(None);
                }
                Ok(Some(Term::Case {
                    lhs_level: lhs_level.clone(),
                    rhs_level: rhs_level.clone(),
                    motive_level: motive_level.clone(),
                    lhs: nl.map_or_else(|| Rc::clone(lhs), Rc::new),
                    rhs: nr.map_or_else(|| Rc::clone(rhs), Rc::new),
                    motive: Rc::clone(motive),
                    case_l: cl.map_or_else(|| Rc::clone(case_l), Rc::new),
                    case_r: cr.map_or_else(|| Rc::clone(case_r), Rc::new),
                    scrut: Rc::clone(scrut),
                }))
            }
            Term::Succ(p) => Ok(self
                .respell_arity_at(cx, p, d, g)?
                .map(|np| Term::Succ(Rc::new(np)))),
            Term::Var(_) | Term::Zero | Term::NatLit(_) => Ok(None),
            _ => Err(()),
        }
    }

    /// The inverse of [`Self::respell_arity_at`] for [`Self::unspell_ty_deep`]:
    /// every reference inside a case tree's annotations back to the registry's
    /// inline copy. `None` when nothing unspelled; a term that is not a case
    /// tree is left as it is (it carried no references in the first place).
    fn unspell_arity_deep(&self, t: &Term) -> Option<Term> {
        match t {
            Term::Case {
                lhs_level,
                rhs_level,
                motive_level,
                lhs,
                rhs,
                motive,
                case_l,
                case_r,
                scrut,
            } => {
                let nl = self.unspell_ty_deep(lhs);
                let nr = self.unspell_ty_deep(rhs);
                let cl = self.unspell_arity_deep(case_l);
                let cr = self.unspell_arity_deep(case_r);
                if nl.is_none() && nr.is_none() && cl.is_none() && cr.is_none() {
                    return None;
                }
                Some(Term::Case {
                    lhs_level: lhs_level.clone(),
                    rhs_level: rhs_level.clone(),
                    motive_level: motive_level.clone(),
                    lhs: nl.map_or_else(|| Rc::clone(lhs), Rc::new),
                    rhs: nr.map_or_else(|| Rc::clone(rhs), Rc::new),
                    motive: Rc::clone(motive),
                    case_l: cl.map_or_else(|| Rc::clone(case_l), Rc::new),
                    case_r: cr.map_or_else(|| Rc::clone(case_r), Rc::new),
                    scrut: Rc::clone(scrut),
                })
            }
            Term::Succ(p) => self
                .unspell_arity_deep(p)
                .map(|np| Term::Succ(Rc::new(np))),
            _ => None,
        }
    }
}

impl Elaborator {
    /// `El (D#tycode^δ)` or `El (app(D#tycode_fn^δ; ā))` back to the
    /// registry's inline copy, at the head only. A generated definition is
    /// referenced as a constant, so this reads the same in every world: under
    /// the goals, under a `meta fn`'s binders, and in an application's
    /// scratch world.
    ///
    /// This is the elaborator's `whnf` of a reference
    /// (`docs/inductives/wf-shape-code-design.md` §3.3): δ+decode gives a type that is
    /// *convertible* to the registry's copy but spelled `Wf(El ⌜S⌝). n`, and
    /// the inline copy is the identity every structural reader and every
    /// use-site guard is written against. Closed by construction, so nothing
    /// is shifted.
    pub(crate) fn unspell_here(&self, ty: &Type) -> Option<Type> {
        GeneratedDefs(self).unspell_ref(ty)
    }

    pub(crate) fn unspell_code_here_rc(&self, tm: &Term) -> Option<Rc<Type>> {
        GeneratedDefs(self).unspell_ref_tm_rc(tm)
    }
}

impl GeneratedDefs<'_> {
    /// [`Elaborator::unspell_here`].
    fn unspell_ref(&self, ty: &Type) -> Option<Type> {
        self.unspell_ref_rc(ty).map(|r| (*r).clone())
    }

    /// [`Self::unspell_ref`] preserving shared `Rc<Type>` identity so nested
    /// `inlined_arguments` hit `CODE_CACHE` and `Instances::by_ptr`.
    fn unspell_ref_rc(&self, ty: &Type) -> Option<Rc<Type>> {
        let Type::El { tm, .. } = ty else { return None };
        self.unspell_ref_tm_rc(tm)
    }

    fn unspell_ref_tm_rc(&self, tm: &Term) -> Option<Rc<Type>> {
        let gdefs = self.types.gdefs();
        if !gdefs.has_ty_codes() && !gdefs.has_ty_code_fns() {
            return None;
        }
        if let Term::GlobalTm { var, .. } = tm {
            return self.inline_of_code_key_rc(self.gen_def_of(*var)?);
        }
        // `El (app(D#tycode_fn^δ; ā))`, the applied spelling
        // (`docs/inductives/per-instantiation-type-codes-design.md` §4.2). Without this
        // arm a structural reader gets the kernel's lazy *decode* of the
        // instantiation instead of the registry's own copy, and every
        // use-site guard declines silently.
        let (GenDef::TyCodeFn(tag), args) = self.gen_app_of(tm)? else {
            return None;
        };
        let entry = self.ty_code_fn_entry(tag)?;
        let args = self.inlined_arguments(&entry, &args, |el| self.unspell_ref_rc(el))?;
        Some(instance_of_template_rc(&entry, &args))
    }

    /// A code function's arguments with every **type** argument replaced by a
    /// code of the registry's own inline copy, so that substituting them into
    /// the template and decoding gives the inline lowering and not a spelling
    /// with a reference still inside it (§4.2). A value argument stands as it
    /// is. `None` when the spine is not saturated — a partial application
    /// names no type and this is not its inverse.
    fn inlined_arguments(
        &self,
        entry: &TyCodeFn,
        args: &[Rc<Term>],
        mut unspell: impl FnMut(&Type) -> Option<Rc<Type>>,
    ) -> Option<Vec<Rc<Term>>> {
        if args.len() != pi_arity(&entry.stmt) {
            return None;
        }
        Some(
            args.iter()
                .enumerate()
                .map(|(i, arg)| {
                    let Some(level) = entry.param_levels.get(i) else {
                        return Rc::clone(arg);
                    };
                    let el = Type::El {
                        level: level.clone(),
                        tm: Rc::clone(arg),
                    };
                    match unspell(&el).and_then(|ty| crate::code::code_of_rc_root(&ty)) {
                        Some(code) => code,
                        None => Rc::clone(arg),
                    }
                })
                .collect(),
        )
    }

    /// The registry's inline copy behind a code key that names a type
    /// occurrence — the whole lowering, a payload, or a suffix sum. `None`
    /// for every other key.
    fn inline_of_code_key_rc(&self, key: GenDef) -> Option<Rc<Type>> {
        let gdefs = self.types.gdefs();
        match key {
            GenDef::TyCode(tag) => {
                let (inline, _) = gdefs.ty_code(&tag)?;
                Some(Rc::clone(inline))
            }
            GenDef::PayloadCode(tag, k) => self.with_spine(tag, |codes| Rc::clone(&codes.ctors[k].0)),
            GenDef::SuffixCode(tag, k) => self.with_spine(tag, |codes| Rc::clone(&codes.nodes[k + 1].0)),
            _ => None,
        }
    }

    /// [`Elaborator::unspell_here`] one level down a **sum**: the kernel's whnf of
    /// `El (D#tycode^δ)` for a flat declaration — or of any code that
    /// computes to one — stops at `Sum(El (D#payload₀^δ), El (D#suffix₀^δ))`,
    /// whose components are `El` of *neutral* codes that `decoded` rightly
    /// leaves alone, so `tag_of`/`spine` would not see the tag. Restoring the
    /// inline components at the `whnf` choke point keeps every structural
    /// reader spelling-insensitive, exactly as the top-level unspell does
    /// (docs/inductives/wf-shape-code-design.md §3.3). `None` when nothing unspelled.
    pub(crate) fn unspell_sum_components(&self, ty: &Type) -> Option<Type> {
        if !self.types.gdefs().has_spine_codes() {
            return None;
        }
        let Type::Sum {
            lhs_level,
            rhs_level,
            lhs,
            rhs,
        } = ty
        else {
            return None;
        };
        let nl = self.unspell_here(lhs);
        let nr = self.unspell_here(rhs);
        if nl.is_none() && nr.is_none() {
            return None;
        }
        Some(Type::Sum {
            lhs_level: lhs_level.clone(),
            rhs_level: rhs_level.clone(),
            lhs: nl.map_or_else(|| Rc::clone(lhs), Rc::new),
            rhs: nr.map_or_else(|| Rc::clone(rhs), Rc::new),
        })
    }

    /// [`Self::unspell_sum_components`]' counterpart for a **recursive**
    /// declaration: its whole-type code is spelled over its slot pair, so the
    /// kernel's reduct of a code that computes to it stops at
    /// `Wf(El (D#shape^δ); app(D#arity^δ; x))`. Back to the registry's inline
    /// lowering — only when *both* slots are the same declaration's
    /// references, so a hand-built look-alike (one slot swapped) is left as
    /// it is. `None` when nothing unspelled.
    pub(crate) fn unspell_wf_slots(&self, ty: &Type) -> Option<Type> {
        if !self.types.gdefs().has_wf_slots() {
            return None;
        }
        let Type::Wf { shape, arity, .. } = ty else {
            return None;
        };
        let Type::El { tm, .. } = &**shape else { return None };
        let Term::GlobalTm { var, .. } = &**tm else {
            return None;
        };
        let GenDef::ShapeCode(tag) = self.gen_def_of(*var)? else {
            return None;
        };
        let (fun, arg) = crate::spelling::app_of(arity)?;
        let (Term::GlobalTm { var: afun, .. }, Term::Var(LocalVar(0))) = (&**fun, &**arg) else {
            return None;
        };
        if self.gen_def_of(*afun) != Some(GenDef::ArityFn(tag)) {
            return None;
        }
        let (inline, _) = self.types.gdefs().ty_code(&tag)?;
        Some((**inline).clone())
    }

    /// `El (D#shape^δ)` back to the inline shape registered for a recursive
    /// declaration. This is the shape-slot counterpart of [`Elaborator::unspell_here`]
    /// and exists for display only: a `Wf` annotation may carry the generated
    /// reference even though the nominal tag and constructor spine live in the
    /// inline shape (issues/display-inductive-type-arguments.md).
    pub(crate) fn unspell_shape_here(&self, ty: &Type) -> Option<Type> {
        if !self.types.gdefs().has_wf_slots() {
            return None;
        }
        let Type::El { tm, .. } = ty else { return None };
        let Term::GlobalTm { var, .. } = &**tm else {
            return None;
        };
        let GenDef::ShapeCode(tag) = self.gen_def_of(*var)? else {
            return None;
        };
        self.types
            .gdefs()
            .wf_slots(&tag)
            .map(|slots| (*slots.shape).clone())
    }

    /// The **inverse** of [`Self::respell_ty_deep`], for the reflection
    /// boundary (`Elaborator::fn_type_code`): rebuild `ty` with every
    /// `El (D#tycode^δ)` reference replaced by the registry's inline lowering.
    /// `None` when nothing unspelled.
    ///
    /// Why it exists: a `meta` analyzer reads a fn's statement *as code*, and
    /// at layer m a global reference is syntax — `box (u^δ)` never unfolds,
    /// by design — so the reference spelling that shrinks every kernel
    /// checking of the statement makes it *opaque to analysis*. The
    /// opaque-globals round already drew the line ("unfolding-for-analysis
    /// happens at the reflection boundary"), and this is that unfolding for
    /// the generated codes: the registry's copy is exactly what δ+decode of
    /// the reference yields, so the analyzer sees the very type it saw
    /// before the respell existed. Closed types, so no depth bookkeeping.
    ///
    /// Also the spelling a structural reader that is *not* the `whnf` choke
    /// point needs: [`crate::unification::unify_ty`] is a syntactic
    /// congruence, so a reference standing where it expects a former hides
    /// the very structure an implicit is solved from
    /// (`docs/inductives/per-instantiation-type-codes-design.md` §4.2, amended
    /// 2026-09-10). One walk per unification attempt.
    pub(crate) fn unspell_ty_deep(&self, ty: &Type) -> Option<Type> {
        let gdefs = self.types.gdefs();
        if !gdefs.has_ty_codes() && !gdefs.has_ty_code_fns() {
            return None;
        }
        let mut memo: NameMap<usize, (Rc<Type>, Option<Rc<Type>>)> = NameMap::default();
        self.unspell_ty_deep_in(ty, &mut memo).map(|r| (*r).clone())
    }

    fn unspell_ty_deep_rc(
        &self,
        ty: &Rc<Type>,
        memo: &mut NameMap<usize, (Rc<Type>, Option<Rc<Type>>)>,
    ) -> Option<Rc<Type>> {
        if Rc::strong_count(ty) == 1 {
            return self.unspell_ty_deep_in(ty, memo);
        }
        let key = Rc::as_ptr(ty) as usize;
        if let Some((_, cached)) = memo.get(&key) {
            return cached.clone();
        }
        let res = self.unspell_ty_deep_in(ty, memo);
        memo.insert(key, (Rc::clone(ty), res.clone()));
        res
    }

    fn unspell_ty_deep_in(
        &self,
        ty: &Type,
        memo: &mut NameMap<usize, (Rc<Type>, Option<Rc<Type>>)>,
    ) -> Option<Rc<Type>> {
        if let Type::El { tm, .. } = ty
            && let Term::GlobalTm { var, .. } = &**tm
            && let Some(key) = self.gen_def_of(*var)
            && let Some(inline) = self.inline_of_code_key_rc(key)
        {
            return Some(inline);
        }
        // The applied spelling, at the reflection boundary (§4.2): a statement
        // carrying `El (app(D#tycode_fn^δ; ā))` hands a `meta` analyzer the
        // inline instantiation, exactly as it hands it the inline `⟦D⟧` behind
        // a closed code.
        if let Type::El { tm, .. } = ty
            && let Some((GenDef::TyCodeFn(tag), args)) = self.gen_app_of(tm)
            && let Some(entry) = self.ty_code_fn_entry(tag)
            && let Some(args) =
                self.inlined_arguments(&entry, &args, |el| self.unspell_ty_deep_in(el, memo))
        {
            let inline = instance_of_template_rc(&entry, &args);
            // An argument that is itself a type constructor — a partial
            // application `app(E#tycode_fn^δ; b̄)`, the carrier of a class over
            // a type constructor (docs/language/classes/lambda-carrier-instances-design.md
            // §7.2) — is applied inside the template, so the instance has
            // code applications the arguments' own unspelling never saw.
            let constructor_arg = args.iter().any(|a| {
                let mut h = &**a;
                while let Some((fun, _)) = crate::spelling::app_of(h) {
                    h = fun;
                }
                matches!(h, Term::GlobalTm { var, .. }
                    if matches!(self.gen_def_of(*var), Some(GenDef::TyCodeFn(_))))
            });
            if constructor_arg && let Some(deeper) = self.unspell_ty_deep_in(&inline, memo) {
                return Some(deeper);
            }
            return Some(inline);
        }
        let or = |orig: &Rc<Type>, new: Option<Rc<Type>>| new.unwrap_or_else(|| Rc::clone(orig));
        match ty {
            Type::Pi {
                dom_level,
                cod_level,
                dom,
                cod,
            } => {
                let ndom = self.unspell_ty_deep_rc(dom, memo);
                let ncod = self.unspell_ty_deep_rc(cod, memo);
                if ndom.is_none() && ncod.is_none() {
                    return None;
                }
                Some(Rc::new(Type::Pi {
                    dom_level: dom_level.clone(),
                    cod_level: cod_level.clone(),
                    dom: or(dom, ndom),
                    cod: or(cod, ncod),
                }))
            }
            Type::Sigma {
                fst_level,
                snd_level,
                fst,
                snd,
            } => {
                let nfst = self.unspell_ty_deep_rc(fst, memo);
                let nsnd = self.unspell_ty_deep_rc(snd, memo);
                if nfst.is_none() && nsnd.is_none() {
                    return None;
                }
                Some(Rc::new(Type::Sigma {
                    fst_level: fst_level.clone(),
                    snd_level: snd_level.clone(),
                    fst: or(fst, nfst),
                    snd: or(snd, nsnd),
                }))
            }
            Type::Sum {
                lhs_level,
                rhs_level,
                lhs,
                rhs,
            } => {
                let nl = self.unspell_ty_deep_rc(lhs, memo);
                let nr = self.unspell_ty_deep_rc(rhs, memo);
                if nl.is_none() && nr.is_none() {
                    return None;
                }
                Some(Rc::new(Type::Sum {
                    lhs_level: lhs_level.clone(),
                    rhs_level: rhs_level.clone(),
                    lhs: or(lhs, nl),
                    rhs: or(rhs, nr),
                }))
            }
            Type::Vec { level, elem, len } => {
                let ne = self.unspell_ty_deep_rc(elem, memo)?;
                Some(Rc::new(Type::Vec {
                    level: level.clone(),
                    elem: ne,
                    len: Rc::clone(len),
                }))
            }
            Type::Wf {
                level,
                shape,
                arity,
            } => {
                let ns = self.unspell_ty_deep_rc(shape, memo);
                let na = self.unspell_arity_deep(arity);
                if ns.is_none() && na.is_none() {
                    return None;
                }
                Some(Rc::new(Type::Wf {
                    level: level.clone(),
                    shape: or(shape, ns),
                    arity: na.map_or_else(|| Rc::clone(arity), Rc::new),
                }))
            }
            Type::Id {
                level,
                ty,
                lhs,
                rhs,
            } => {
                let nt = self.unspell_ty_deep_rc(ty, memo)?;
                Some(Rc::new(Type::Id {
                    level: level.clone(),
                    ty: nt,
                    lhs: Rc::clone(lhs),
                    rhs: Rc::clone(rhs),
                }))
            }
            Type::SEq {
                level,
                ty,
                lhs,
                rhs,
            } => {
                let nt = self.unspell_ty_deep_rc(ty, memo)?;
                Some(Rc::new(Type::SEq {
                    level: level.clone(),
                    ty: nt,
                    lhs: Rc::clone(lhs),
                    rhs: Rc::clone(rhs),
                }))
            }
            _ => None,
        }
    }
}

impl GeneratedDefsMut<'_> {
    /// `D#fam := λ(i : I). elim(…; i)`, a route-1 family function (design §6).
    /// Only an **unparameterized** declaration gets one, for
    /// [`GeneratedDefsMut::register_ty_code`]'s reason: the family's branches mention the
    /// argument types, which are monomorphized per instantiation.
    fn register_fam(&mut self, ind: &Rc<Inductive>, span: Span) {
        if !ind.params.is_empty() || !ind.valparams.is_empty() {
            return;
        }
        let key = GenDef::Fam(ind.tag);
        if self.types.gdefs().contains_key(&key) {
            return;
        }
        let Ok((ty, level, body, l, ilvl)) = GeneratedDefs(self).fam_def(ind, span) else {
            return;
        };
        if self
            .push_gen_def(key, &ind.name, ty, level, body, span)
            .is_ok()
        {
            DeltasMut(self).semantic_commit_gen_fam_levels(ind.tag, l, ilvl);
        }
    }

    /// Kernel-check and push. The gate is the same one a `fn` passes
    /// (`elab_decl_inner`): statement at layer p, body at layer c, both in the
    /// empty local context — so a definition is a checked term like any other
    /// bodied global and its transparency is the kernel's layer-indexed rule,
    /// not anything configured here.
    pub(crate) fn push_gen_def(
        &mut self,
        key: GenDef,
        owner: &str,
        ty: Type,
        level: Level,
        body: Term,
        span: Span,
    ) -> R<()> {
        let name = key.name(owner);
        self.push_generated(Some(key), name, LocalCtx::nil(), ty, level, body, span)
    }

    /// The gate-and-push half of [`Self::push_gen_def`]: an ordinary bodied
    /// Ψ binding that faces the same gate as a `fn` and takes its own cache
    /// identity (`docs/infrastructure/cache-v1-design.md` §4).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_generated(
        &mut self,
        key: Option<GenDef>,
        name: String,
        empty: LocalCtx,
        ty: Type,
        level: Level,
        body: Term,
        span: Span,
    ) -> R<()> {
        // Generated-declaration emission, as its own column: a declaration's
        // row says how much of it was spent minting the definitions it needed
        // (`docs/infrastructure/instrumentation-design.md` §5). The kernel gate below keeps
        // its own bracket, and the exclusive rule keeps the two apart.
        crate::stats::count(crate::stats::Counter::GendefsPushed);
        let _phase = crate::stats::guard(crate::stats::Timer::Gendefs);
        self.attribute_image(&name, &ty, Some(&body));
        {
            // A generated definition faces the same gate as a `fn` and the same
            // oracle (`gate.rs`): it is an ordinary bodied binding, so it gets
            // its own cache identity rather than riding its declaration
            // (docs/infrastructure/cache-v1-design.md §4).
            let item = crate::gate::GateItem {
                name: &name,
                ctx: &empty,
                ty: &ty,
                level: &level,
                body: &body,
                opaque: false,
                layer: Layer::Code,
                lands_in_psi: true,
            };
            let admitted = self
                .policy.gate
                .as_ref()
                .is_some_and(|g| g.admits(&self.psi, &item));
            drop(item);
            if !admitted {
                let recording = heather_kernel::unseal::Recording::start();
                // `stats::time_kernel`, as at the `elab_decl_inner` gate
                // (lib.rs) and the `Layer::Meta` one (quote.rs): the frontend
                // suite's `kernel` phase covers *every* finished declaration,
                // and a generated definition is one
                // (issues/gendef-gate-untimed.md).
                crate::stats::time_kernel(|| {
                    self.kernel_check_type(&self.psi, Layer::Prog, &empty, &ty, &level)
                })
                .map_err(|err| crate::ElabError::Kernel {
                    decl: name.clone(),
                    span,
                    err,
                    note: None,
                    site: crate::KernelSite::Other,
                })?;
                if self.gate_is_inline() {
                    let item = crate::gate::GateItem {
                        name: &name,
                        ctx: &empty,
                        ty: &ty,
                        level: &level,
                        body: &body,
                        opaque: false,
                        layer: Layer::Code,
                        lands_in_psi: true,
                    };
                    // The serial replay's reused verdict, if this obligation
                    // is the one a worker of the discarded pass already
                    // answered (`docs/kernel/parallel-kernel-gate-design.md` §5.2).
                    let verdict = match self.pass.kernel_replay.reuse(
                        self.psi.bindings.len(),
                        self.policy.fuel,
                        &item,
                    ) {
                        Some(verdict) => verdict,
                        None => crate::stats::time_kernel(|| {
                            self.kernel_check_term(
                                &self.psi, Layer::Code, &empty, &body, &ty, &level,
                            )
                        }),
                    };
                    verdict.map_err(|err| crate::ElabError::Kernel {
                        decl: name.clone(),
                        span,
                        err,
                        note: None,
                        site: crate::KernelSite::Other,
                    })?;
                    let unsealed = recording.finish();
                    if let Some(g) = self.policy.gate.as_ref() {
                        g.accepted(&self.psi, &item, &unsealed);
                    }
                } else {
                    // The body is committed to Ψ below and the proof is
                    // queued; the module joins before it is accepted
                    // (`docs/kernel/parallel-kernel-gate-design.md` §5).
                    self.defer_kernel_term(
                        &name, span, &empty, &ty, &level, &body, false, Layer::Code, true,
                        recording.finish(),
                    );
                }
            }
        }
        let abs = self.psi.bindings.len() as u32;
        self.psi.commit(GlobalBinding::defined_tm(
            empty,
            Layer::Code,
            Rc::new(ty),
            level,
            Rc::new(body),
        ));
        match key {
            Some(key) => DeltasMut(self).semantic_commit_gen_def(key, abs),
            // A mint has no recognizer key: nothing reads it back by identity,
            // and the binding itself travels in the module's Ψ suffix like any
            // other (`module_delta.rs`'s `extension`).
            None => {}
        }
        self.refresh_delta_psi();
        Ok(())
    }
}

impl Elaborator {
    // -- reference and read-back --------------------------------------------

    /// `u^·` for a registered definition. `None` when the definition was not
    /// registered, which is every emission site's cue to inline instead.
    ///
    /// The definition is closed, a constant's position is the same in every
    /// world and the empty tail records nothing, so the reference is the
    /// same in every context, local and global.
    pub(crate) fn gen_ref(&self, key: GenDef) -> Option<Term> {
        let abs = *self.types.gdefs().abs_for(&key)?;
        // A constant: the same reference under the goals and under a
        // `meta fn`'s Ψ-extending binders, exactly as in `resolve`.
        let var = GlobalVar::constant(abs);
        Some(Term::GlobalTm {
            var,
            subst: LocalSubst {
                tail: SubstTail::Empty,
                terms: vec![],
            },
        })
    }
}

impl GeneratedDefs<'_> {
    /// `El (code^δ)` — the **type** occurrence of a registered code
    /// definition (`docs/inductives/family-type-code-defs-design.md` §1.3): composition
    /// of the existing `Type::El` former with [`Elaborator::gen_ref`]. `level` is
    /// the coded type's own level (`El l ν` with `ν : Ty l`). `None` when the
    /// definition was not registered — every emission site's cue to inline.
    pub(crate) fn gen_type_ref(&self, key: GenDef, level: &Level) -> Option<Type> {
        self.gen_ref(key).map(|tm| Type::El {
            level: level.clone(),
            tm: Rc::new(tm),
        })
    }
}

impl Elaborator {
    /// The inverse of [`Self::gen_ref`]: which definition, if any, a
    /// `GlobalVar` occurring in a term denotes. This is the whole of the
    /// recognizers' key — a reader asks "is this global *the* `D#fam`", not
    /// "does it have its shape". A generated definition is committed, so it
    /// is referenced as a constant in every world, and a variable (a goal, a
    /// metavariable, a `meta fn` binder) names none.
    pub(crate) fn gen_def_of(&self, var: GlobalVar) -> Option<GenDef> {
        let heather_kernel::term::GlobalRef::Const(abs) = var.view() else {
            return None;
        };
        self.types.gdefs().key_for_abs(&abs).copied()
    }
}

impl GeneratedDefs<'_> {
    /// A named field read `D#projⱼ(ā, v)` (`register_rec_projs`) as the
    /// inline walk it stands for: the projections `fst(sndʲ⁺¹ v)`, outermost
    /// first with `true` for `fst` (entry 0 of the spine is the tag, as
    /// [`crate::inductive::project_field`] lays it out), and the receiver `v`.
    /// The arithmetic readers (`ring`, `omega`) read a field off a call that
    /// computes to a constructor through either spelling, so a record whose
    /// spine is dependent (`den: Pos<Nat>` and its `den_pos`) reads as one
    /// whose spine is not.
    pub(crate) fn named_field_read<'t>(&self, tm: &'t Term) -> Option<(Vec<bool>, &'t Rc<Term>)> {
        let (head, args) = crate::spelling::app_spine(tm);
        let Term::GlobalTm { var, subst } = head else {
            return None;
        };
        if !subst.terms.is_empty() {
            return None;
        }
        let Some(GenDef::RecProj(tag, field)) = self.gen_def_of(*var) else {
            return None;
        };
        let record = self.types.by_tag(tag)?;
        if args.len() != record.params.len() + record.valparams.len() + 1 {
            return None;
        }
        let mut path = vec![true];
        path.extend(std::iter::repeat_n(false, field + 1));
        Some((path, args.last()?))
    }
}

impl Elaborator {
    /// The Ψ length a term built here counts its global variables from: the
    /// signature, the goal padding and a `meta fn`'s pushed binders (as
    /// `resolve`'s `meta_off` in `lib.rs` counts them). What a variable's
    /// position is read against; a constant needs none of it.
    pub(crate) fn lowering_scope(&self) -> u32 {
        self.psi.bindings.len() as u32 + self.global_padding() + GeneratedDefs(self).meta_offset()
    }
}

impl GeneratedDefs<'_> {
    fn meta_offset(&self) -> u32 {
        self.scope.meta_pushed.borrow().len() as u32
    }

    /// Whether `t` is exactly `u^δ` for the definition `key` — the head test
    /// the recognizers use.
    #[cfg(test)]
    pub(crate) fn is_gen_ref(&self, t: &Term, key: GenDef) -> bool {
        matches!(t, Term::GlobalTm { var, .. } if self.gen_def_of(*var) == Some(key))
    }
}

impl Elaborator {
    /// The definition and arguments of an application spine `u^δ ā`, when its
    /// head is a registered definition — the application-aware sibling of
    /// [`GeneratedDefs::is_gen_ref`]/[`Self::gen_def_of`]
    /// (`docs/inductives/per-instantiation-type-codes-design.md` §4.2). `None` for
    /// anything whose head is not a registered global, the bare reference
    /// included (that is [`Self::gen_def_of`]'s business, and this returning
    /// `Some` with no arguments would make every caller check the length).
    pub(crate) fn gen_app_of(&self, t: &Term) -> Option<(GenDef, Vec<Rc<Term>>)> {
        let mut args = Vec::new();
        let mut cur = t;
        while let Some((fun, arg)) = crate::spelling::app_of(cur) {
            args.push(Rc::clone(arg));
            cur = fun;
        }
        if args.is_empty() {
            return None;
        }
        args.reverse();
        let Term::GlobalTm { var, .. } = cur else {
            return None;
        };
        Some((self.gen_def_of(*var)?, args))
    }
}

impl GeneratedDefs<'_> {
    /// A non-dependent application of a registered definition. `dom`/`cod` are
    /// the annotations the kernel's `App` carries; both are scoped where `arg`
    /// is, and `cod` is weakened under the (vacuous) binder for it.
    pub(crate) fn gen_app(
        fun: Term,
        dom_level: &Level,
        cod_level: &Level,
        dom: &Type,
        cod: &Type,
        arg: Term,
    ) -> Term {
        crate::spelling::checked_app(
            Rc::new(fun),
            dom_level.clone(),
            cod_level.clone(),
            Rc::new(dom.clone()),
            Rc::new(cod.shift_local(1)),
            Rc::new(arg),
        )
    }

    // -- the bodies ---------------------------------------------------------

    /// `D#fam = λ(i : I). elim(…; i) : Π(i : I). Ty l`, its statement, its
    /// level, and the two levels an occurrence needs (design §6).
    ///
    /// The two passes are [`IndexedFamilies::lower_indexed_instance`]'s: the family
    /// is built once at a placeholder level to *read* `l` off its branches,
    /// then rebuilt at `l`. Both passes run at a closed placeholder index,
    /// because the λ's binder replaces the scrutinee afterwards.
    fn fam_def(&self, ind: &Inductive, span: Span) -> R<(Type, Level, Term, Level, Level)> {
        let cx = Cx::empty();
        let (ity, ilvl) = IndexedFamilies(self).index_type_of(&cx, ind, span)?;
        let (_, l) = IndexedFamilies(self).build_family(&cx, ind, &[], &Level::Zero, Term::Zero, span)?;
        let (fam, _) = IndexedFamilies(self).build_family(&cx, ind, &[], &l, Term::Zero, span)?;
        let cod_level = Level::succ(l.clone());
        let body = Term::Lam {
            dom_level: ilvl.clone(),
            cod_level: cod_level.clone(),
            dom: Rc::new(ity.clone()),
            body: Rc::new(
                crate::indexed::set_scrut(&fam.shift_local(1), Rc::new(Term::Var(LocalVar(0))))
                    .ok_or_else(|| crate::ElabError::Elab {
                        msg: "internal: a family node has a scrutinee slot".into(),
                        span,
                    })?,
            ),
        };
        // `Ty l` binds nothing, so the codomain needs no shift under the Π.
        let ty = Type::Pi {
            dom_level: ilvl.clone(),
            cod_level: cod_level.clone(),
            dom: Rc::new(ity),
            cod: Rc::new(Type::Ty(l.clone())),
        };
        let level = Level::max(ilvl.clone(), cod_level);
        Ok((ty, level, body, l, ilvl))
    }

    /// `El l (D#fam^δ i)` — a route-1 family occurrence at `idx`, with the
    /// declaration's own level (design §6). `None` when no definition was
    /// registered, which is the emission site's cue to inline.
    pub(crate) fn fam_occurrence(
        &self,
        cx: &Cx,
        ind: &Inductive,
        idx: &Term,
        span: Span,
    ) -> Option<(Type, Level)> {
        let (l, ilvl) = self.types.gdefs().fam_levels(&ind.tag)?.clone();
        let fun = self.gen_ref(GenDef::Fam(ind.tag))?;
        // The Π's domain is an annotation like any other, so it takes the
        // index type's own code reference where one exists (design §1.4).
        let dom = match ind.index_ty.as_ref() {
            Some(IdxTy::Decl(iind)) => self
                .gen_type_ref(GenDef::IdxCode(iind.tag), &ilvl)
                .or_else(|| IndexedFamilies(self).index_type_of(cx, ind, span).ok().map(|(t, _)| t))?,
            _ => Type::Nat,
        };
        let tm = Self::gen_app(
            fun,
            &ilvl,
            &Level::succ(l.clone()),
            &dom,
            &Type::Ty(l.clone()),
            idx.clone(),
        );
        Some((
            Type::El {
                level: l.clone(),
                tm: Rc::new(tm),
            },
            l,
        ))
    }
}

// -- scope moves for the record projections ---------------------------------
//
// A projection definition is closed and its codomain is scoped in the
// one-entry context `·, v : ⟦D⟧`, while a use site lives in some `Γ`. The
// moves below are each one `LocalSubst` into that context. (A type scoped in
// `·` needs none: it is the same syntax in every `Γ`.)

/// `El (D#famⱼ^δ v x)` with `x` instantiated at `arg` — the tail family's
/// annotation applied, which is the type of the `snd` node at that entry.
/// Both are scoped in `Γ = ·, v`.
fn instantiate_fam(fam: &Rc<Type>, arg: &Rc<Term>, gamma: &LocalCtx) -> Type {
    fam.apply_local(&LocalSubst::id(gamma).extended(Rc::clone(arg)))
}

/// `head` applied to `args`, with every `App`'s annotations read off `stmt` —
/// the head's own **closed** `Π` — as the walk instantiates it. That is where
/// a dependent telescope's later domains come from, and it is the one place
/// the shape of a definition's statement is turned into a spine
/// (`docs/inductives/per-instantiation-type-codes-design.md` §13).
///
/// `None` unless the statement has a `Π` for **every** argument: a spine
/// short of the definition's own binders would come back as a partial
/// application, and every caller here means to hand its own caller a value.
///
/// The check is `<`, not `!=`, and the difference is a defect the fix pass
/// paid for: what a caller saturates is the definition's *telescope*, whose
/// length it knows, while `pi_arity` counts every `Π` in the statement —
/// including the ones a **function-typed field** contributes to a
/// `D#projⱼ : Π Θ. Π(v : R). Fⱼ` whose `Fⱼ` is itself an arrow. With `!=`
/// every such field declined at registration, which sent a record whose
/// fields are laws (`repr`'s `abs`, `Monoid`'s `op`) back to
/// `project_field`'s exponential walk and aborted two test binaries on the
/// allocator. The loop below already refuses a spine the statement cannot
/// take, which is the guard that was meant.
fn saturate(
    gamma: &LocalCtx,
    head: Term,
    stmt: &Type,
    args: &[Rc<Term>],
) -> Option<(Term, Type, Level)> {
    if pi_arity(stmt) < args.len() {
        return None;
    }
    let mut cur = stmt.clone();
    let mut head = head;
    let mut level = None;
    for arg in args {
        let Type::Pi {
            dom_level,
            cod_level,
            dom,
            cod,
        } = cur
        else {
            return None;
        };
        head = crate::spelling::checked_app(
            Rc::new(head),
            dom_level,
            cod_level.clone(),
            dom,
            Rc::clone(&cod),
            Rc::clone(arg),
        );
        cur = cod.apply_local(&LocalSubst::id(gamma).extended(Rc::clone(arg)));
        level = Some(cod_level);
    }
    Some((head, cur, level?))
}

/// A definition's statement wrapped in the declaration's telescope:
/// `Π(θ₀)…(θ_{t−1}). inner`, each binder scoped under the ones before it, and
/// the whole `Π`'s level with it (§13).
fn wrap_tel(tel: &[(Type, Level)], inner: Type, inner_level: Level) -> (Type, Level) {
    let mut ty = inner;
    let mut level = inner_level;
    for (dom, dom_level) in tel.iter().rev() {
        ty = Type::Pi {
            dom_level: dom_level.clone(),
            cod_level: level.clone(),
            dom: Rc::new(dom.clone()),
            cod: Rc::new(ty),
        };
        level = Level::max(dom_level.clone(), level);
    }
    (ty, level)
}

/// [`wrap_tel`] for the body: `λ(θ₀)…(θ_{t−1}). inner`, with the codomain
/// levels the `Π` it inhabits carries.
fn wrap_tel_lam(tel: &[(Type, Level)], inner: Term, inner_level: Level) -> Term {
    let mut body = inner;
    let mut level = inner_level;
    for (dom, dom_level) in tel.iter().rev() {
        body = Term::Lam {
            dom_level: dom_level.clone(),
            cod_level: level.clone(),
            dom: Rc::new(dom.clone()),
            body: Rc::new(body),
        };
        level = Level::max(dom_level.clone(), level);
    }
    body
}

/// The telescope's own binders, as the arguments a definition registered over
/// it is applied to from **inside** its own scope: in `·, θ̄, x₁…x_k` the
/// telescope entry `i` is `Var(t − 1 − i + k)` (§13).
fn tel_self_args(t: usize, extra: usize) -> Vec<Rc<Term>> {
    (0..t + extra)
        .rev()
        .map(|i| Rc::new(Term::Var(LocalVar(i as u32))))
        .collect()
}


/// `λ (x: Ty l_s). app(head↑; a₀↑ … a_{s−1}↑, x, a_{s+1}↑ … a_{n−1}↑)`: the type
/// constructor that abstracts argument `s` of a code-function spine and fixes
/// the others (docs/language/classes/lambda-carrier-instances-design.md §7.2). `args[s]` is
/// ignored. `level` is the level of the types the constructor builds.
pub(crate) fn slot_lambda(head: &Term, args: &[Rc<Term>], s: usize, l_s: Level, level: Level) -> Term {
    let mut body = head.shift_local(1);
    for (i, arg) in args.iter().enumerate() {
        let a = if i == s { Term::Var(LocalVar(0)) } else { arg.shift_local(1) };
        body = Term::AppAt { fun: Rc::new(body), arg: Rc::new(a) };
    }
    Term::Lam {
        dom_level: Level::succ(l_s.clone()),
        cod_level: Level::succ(level),
        dom: Rc::new(Type::Ty(l_s)),
        body: Rc::new(body),
    }
}

/// The one position of a written type-argument list that is exactly the bare
/// name `x`, when `x` occurs nowhere else in it — a λ body `D<…, x, …>` that
/// abstracts one argument and fixes the others.
pub(crate) fn slot_of_lambda(x: &str, targs: &[heather_syntax::Ty]) -> Option<usize> {
    let mut found = None;
    for (i, t) in targs.iter().enumerate() {
        match &t.kind {
            heather_syntax::TyKind::Named { name, args } if name == x && args.is_empty() => {
                if found.is_some() {
                    return None;
                }
                found = Some(i);
            }
            _ if crate::traits::ty_var_count(t, x) != 0 => return None,
            _ => {}
        }
    }
    found
}

#[cfg(test)]
mod instance_tests {
    use super::*;
    use heather_kernel::term::{LocalVar, Numeral};

    /// `Vec(El x₁; x₀)`: a type parameter and a value parameter.
    fn template() -> Rc<Type> {
        Rc::new(Type::Vec {
            level: Level::Zero,
            elem: Rc::new(Type::El { level: Level::Zero, tm: Rc::new(Term::Var(LocalVar(1))) }),
            len: Rc::new(Term::Var(LocalVar(0))),
        })
    }

    fn entry(template: &Rc<Type>) -> TyCodeFn {
        TyCodeFn {
            template: Rc::clone(template),
            stmt: Rc::new(Type::Nat),
            param_levels: vec![Level::Zero],
            level: Level::Zero,
        }
    }

    fn lit(n: u64) -> Rc<Term> {
        Rc::new(Term::NatLit(Numeral::from(n)))
    }

    fn succs(n: u32, of: Term) -> Rc<Term> {
        (0..n).fold(Rc::new(of), |t, _| Rc::new(Term::Succ(t)))
    }

    fn held() -> usize {
        INSTANCES.with(|kept| kept.borrow().held)
    }

    /// Equal arguments on other nodes get the instance already built, node
    /// for node; other arguments get their own, whether or not the shape
    /// tells them apart; and a template held by nothing else is not kept.
    #[test]
    fn an_instance_is_built_once_per_template_and_arguments() {
        let registered = template();
        let e = entry(&registered);
        let before = held();
        let first = instance_of_template(&e, &[Rc::new(Term::TmNat), lit(64)]);
        let again = instance_of_template(&e, &[Rc::new(Term::TmNat), lit(64)]);
        assert_eq!(held(), before + 1);
        let (Type::Vec { elem: a, len: la, .. }, Type::Vec { elem: b, len: lb, .. }) = (&first, &again) else {
            panic!("the instance is a vector type");
        };
        assert!(matches!(**a, Type::Nat), "the code argument is decoded");
        assert!(Rc::ptr_eq(a, b) && Rc::ptr_eq(la, lb), "the second asking is the first one's nodes");

        let other = instance_of_template(&e, &[Rc::new(Term::TmNat), lit(8)]);
        assert!(other != first);
        assert!(other == instance_of_template_built(&e, &[Rc::new(Term::TmNat), lit(8)]));

        // Two lengths that differ far down are told apart by the hash, and
        // two that differ only where it does not look share a bucket and
        // still get their own instances.
        let deep = |end: Term| [Rc::new(Term::TmNat), succs(200, end)];
        assert_ne!(args_shape(&deep(Term::Zero)), args_shape(&deep(Term::TmNat)));
        let unread = |n: u64| [Rc::new(Term::TmNat), Rc::new(Term::Succ(Rc::new(Term::TmUnit { level: Level::constant(n) })))];
        assert_eq!(args_shape(&unread(1)), args_shape(&unread(2)));
        let one = instance_of_template(&e, &unread(1));
        let two = instance_of_template(&e, &unread(2));
        assert!(one != two);
        assert!(two == instance_of_template_built(&e, &unread(2)));
        let zero = instance_of_template(&e, &deep(Term::Zero));
        let nat = instance_of_template(&e, &deep(Term::TmNat));
        assert!(zero != nat);
        assert!(nat == instance_of_template_built(&e, &deep(Term::TmNat)));

        let now = held();
        let once = entry(&template());
        drop(instance_of_template(&once, &[Rc::new(Term::TmNat), lit(64)]));
        assert_eq!(held(), now);
    }
}
