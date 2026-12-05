//! Implicit-application scratch state and state-free structural unification.

use std::cell::{Cell, RefCell};
use heather_kernel::rc::Rc;

use crate::layered::NameMap;

use heather_kernel::level::Level;
use heather_kernel::subst::{GlobalEntry, GlobalSubst};
use heather_kernel::term::{CtxBase, LocalCtx, LocalSubst, LocalVar, SubstTail, Term, Type};
use heather_syntax::Expr;

use crate::{code, inductive, spelling};

/// A deferred explicit argument (docs/elaborator/unifier-completeness-design.md §3.1):
/// **not** a first-class constraint in a queue on the [`crate::Elaborator`],
/// but a record local to one [`crate::application::apply_implicit`] activation.
/// The scratch world is the constraint store — the domain's meta occurrences
/// *are* the "blocked on" set, and [`zonked`] decides readiness exactly.
/// Cross-call postponement is deliberately not built: a nested call elaborates
/// to completion (or errors) inside its own world before the outer loop
/// continues, so there is nothing an inner call could leave pending that the
/// outer call could later unblock.
pub(crate) struct ResolveOb {
    /// The scratch slot standing for the argument.
    pub(crate) slot: usize,
    /// The parameter's declared domain, scratch world — the goal, once every
    /// meta it mentions is solved (docs/language/classes/traits-layer2-design.md §4).
    pub(crate) dom: Type,
    pub(crate) dom_level: Level,
    /// Parameter index, for the hint and the message.
    pub(crate) param: usize,
    /// The application as built up to this parameter, scratch world: its
    /// leading arguments are the callee's type arguments, which is where a
    /// solver parameter's carrier lives once its type parameter is solved
    /// ([`Classes::solver_carrier_head`](crate::traits::Classes::solver_carrier_head)). `None` where no application
    /// was being built.
    pub(crate) applied: Option<Term>,
}

pub(crate) struct DeferredArg<'a> {
    /// The withheld slot: the stand-in meta holding the argument's spine
    /// position.
    pub(crate) slot: usize,
    /// The unelaborated surface argument.
    pub(crate) expr: &'a Expr,
    /// Its declared domain, scratch world.
    pub(crate) dom: Type,
    pub(crate) dom_level: Level,
    /// Parameter index, for the goal-name hint and the §7.2 message.
    pub(crate) param: usize,
    /// This argument prefers checking but has a compatibility inference
    /// route: a result-only implicit call or a fully annotated lambda.
    /// If its domain never becomes ready, inference may supply the missing
    /// type information (or the original inference error). An annotated
    /// lambda's body can still be checking-only, so expected-type solving
    /// and ready obligations run before this fallback.
    pub(crate) fallback_infer: bool,
    /// Deferred only because its inference failed while this domain waited
    /// on the call's implicits ([`crate::application::apply_implicit`]'s
    /// re-plan). If the domain never resolves, the fallback's error is about
    /// the implicit nothing pinned, not the argument.
    pub(crate) replanned: bool,
    /// For an omitted default's marker, the call's arguments before it, in
    /// the scratch world: a default that mentions an earlier parameter waits
    /// for that argument as well as for its domain. Empty for every other
    /// argument.
    pub(crate) earlier: Vec<EarlierArg>,
}

/// One argument a call gave before a defaulted parameter, for a default that
/// mentions its parameter (`k: Nat := n`; docs/language/named-arguments-design.md
/// §9.6): the parameter's index in the callee's table, the argument, and its
/// type, which is the parameter's domain as this call instantiated it.
#[derive(Clone)]
pub(crate) struct EarlierArg {
    pub(crate) param: usize,
    pub(crate) term: Rc<Term>,
    pub(crate) ty: Type,
    pub(crate) level: Level,
}

/// Per-slot state of one [`crate::application::apply_implicit`] scratch world
/// (docs/elaborator/unifier-completeness-design.md §3). Three states, because two
/// different "unsolved" populations exist and must not be conflated:
///
/// - `Unsolved` — nothing known yet; `unify_ty`/`unify_tm` may record a
///   solution here (and only here).
/// - `Withheld` — unsolved *and untouchable*: a deferred argument's stand-in
///   meta, or a flex-applied meta during the LGG's harvest. [`zonked`] treats
///   it as unsolved (its occurrences must keep blocking dependent domains),
///   while the unifiers refuse to write into it. This replaces the old
///   plant-a-`Term::Zero` placeholder, which made a withheld slot *look*
///   solved to `zonked` — a lie once deferred arguments joined the world.
/// - `Solved(t)` — `t` is a committed-world payload, the convention the
///   unifiers' strengthened subjects already follow.
///
/// Discharge requires `Solved` everywhere; anything else is a per-slot
/// diagnostic (design §7).
#[derive(Clone)]
pub(crate) enum Sol {
    Unsolved,
    Withheld,
    Solved(Rc<Term>),
}

impl Sol {
    pub(crate) fn solved(&self) -> Option<&Rc<Term>> {
        match self {
            Sol::Solved(t) => Some(t),
            _ => None,
        }
    }
}

/// Best-effort structural unification driving implicit-argument solutions
/// (issues/elab-stage2-metas.md). `pat` is a parameter domain in the scratch
/// world (metavariables at Ψ-indices `< n`); `subj` is an argument's inferred
/// type. Solving is deliberately incomplete: this mirrors the fragment of
/// `conv.rs` the Nat suite exercises (`Id`/`Nat` congruence), records a
/// solution whenever a meta meets a rigid subterm, and otherwise makes no
/// claim — an unsolved meta is reported by the caller, a *wrong* solution is
/// caught by the kernel's re-check. It never fails: it only ever *learns*.
/// Congruence through every type former the lowerings build, plus the one
/// rule that makes polymorphism inferable:
///
/// > `El ?A ≟ T` solves `?A := ⌜T⌝` (docs/language/surface-polymorphism.md §4).
///
/// `d` counts the binders crossed since `gamma` — a `Σ`'s second component, a
/// `Π`'s codomain, a `Wf`'s arity. A meta's solution is scoped in `gamma`, so
/// a candidate found under `d` binders is accepted only if it survives
/// [`strengthen_ty`]. Without that check `f(g)` at `g : (x : Nat) -> Vec(A;
/// x)` would happily solve a meta to a term mentioning `x`, which is
/// ill-scoped where it lands (the kernel would reject it, but a rejection is
/// a worse message than a refusal to guess).
/// What the syntactic congruence is run against: the scope a solution lands
/// in, and the one question it cannot answer from syntax alone.
///
/// `type_args` answers, for a rigid application spine in the subject under
/// `d` binders, which of its arguments sit at a `Ty` domain — the spine's
/// parameter telescope read off its **head's** type. An `app(…)` node
/// states its domain, but `app@(f; a)` (`docs/elaborator/app-by-head-type-design.md`
/// §6.2) does not, so [`matching_value_spine`] asks here for those. `None`
/// is "cannot read it", and the spine is then not a matching value spine,
/// which is the refusal the rule already gave a head it could not read.
///
/// `canonical_head` is the one reduction the unifier may ask for: the weak
/// head of a rigid subject term, `d` binders past `gamma`, returned only when
/// it is a canonical form — a successor or numeral, a `sup`/`supf`, a pair or
/// an injection. `Succ(?n)` against `m + Succ(k)` has nothing to align until
/// `Nat::add` takes its step (issues/unify-succ-under-addition.md), and
/// `Cons(?r, ?rt)` against `rr_bytes(…)` nothing until the definition unfolds
/// (issues/unify-through-constructor-values.md). Asked only where such a
/// pattern meets a subject headed by a global, the one kind δ can unfold,
/// so every pairing that learned before learns the same without it.
pub(super) struct U<'a> {
    pub(super) gamma: &'a LocalCtx,
    /// A partially known subject from an enclosing application. Congruence
    /// may read its shape, but solutions and semantic queries must first
    /// discharge this separate scratch world. No cross-call meta escapes.
    pub(super) subject_metas: Option<(u32, &'a [Sol])>,
    pub(super) type_args: &'a dyn Fn(&Term, u32) -> Option<Vec<bool>>,
    pub(super) canonical_head: &'a dyn Fn(&Term, u32) -> Option<Term>,
    /// A rigid subject type re-spelled as a registered declaration's
    /// reference (`El(app(D#tycode_fn; …))`), for a pattern written through
    /// that reference while the subject arrived as the inline lowering — an
    /// equation's endpoint type inferred from a constructor value is the
    /// usual one (issues/instance-binder-occurrence-through-binder-types.md,
    /// issues/elaborator-canonical-type-spelling.md). `None` declines.
    pub(super) respell: &'a dyn Fn(&Type) -> Option<Type>,
    /// A rigid subject type of a generic declaration that registered no code
    /// function, spelled as its **constructor** applied to its type arguments
    /// (`El(app(λ A. ⌜Tac<El A>⌝; ⌜Nat⌝))`,
    /// [`GeneratedDefs::constructor_spelling`](crate::gendefs::GeneratedDefs::constructor_spelling)): what [`Self::respell`]
    /// cannot give, asked only by an applied meta's pattern
    /// (issues/higher-kinded-classes.md). `None` declines.
    pub(super) constructor: &'a dyn Fn(&Type) -> Option<Type>,
    /// A re-spelled subject `El(app(D#tycode_fn^δ; ā))` read as the type
    /// constructor at `D`'s declared slot and the argument there
    /// ([`GeneratedDefs::slot_view`](crate::gendefs::GeneratedDefs::slot_view),
    /// docs/language/classes/lambda-carrier-instances-design.md §7.3 reader 2), asked only by
    /// an applied meta of one argument. `None` declines, and the aligned
    /// spine's head-plus-leading-arguments rule applies.
    pub(super) slot_view: &'a dyn Fn(&Term) -> Option<(Term, Term)>,
    /// A slot's declared type with every earlier slot it mentions solved,
    /// scoped in `gamma` and the committed Ψ: what a Miller solution's
    /// binders are annotated with ([`miller`]). `None` when it still
    /// mentions an open slot, or the caller has no declared types.
    pub(super) slot_type: &'a dyn Fn(usize, &[Sol]) -> Option<Type>,
    /// Every write goes through [`assign`], and this is its one check
    /// (docs/elaborator/elaborator-principles-survey.md P1,
    /// issues/unifier-checked-assignment.md): may `slot` take the solution,
    /// given what the others hold now? The elaborator's answer holds it to
    /// the slot's declared type ([`crate::Elaborator::solution_fits`]);
    /// `false` leaves the slot open, which learn-only always permits.
    pub(super) admit: &'a dyn Fn(usize, &Term, &[Sol]) -> bool,
    /// Told when a slot already solved meets a subject that is not its
    /// solution, syntactically: the first write won, and this is the later
    /// one it was never compared with. Only told, never acted on: the two
    /// may still convert, and the caller decides whether a refusal it is
    /// about to report is this disagreement's downstream. `None` skips the
    /// comparison (and the strengthening it needs).
    pub(super) disagree: Option<&'a dyn Fn(usize, &Term)>,
    /// A rigid subject term in `gamma` unfolded to its **next head**: the
    /// first transparent reduct whose spine is headed by another global or
    /// local, or is no application at all. What the δ-lazy order compares
    /// next at a rigid head mismatch (docs/elaborator/elaborator-principles-survey.md
    /// P3, issues/unifier-lazy-delta.md). `None` when the subject does not
    /// unfold, or not within the walk's budget.
    pub(super) next_head: &'a dyn Fn(&Term) -> Option<Term>,
    /// A constant of Σ, closed, unfolded to its definition: the one δ step
    /// the unifier takes on the **pattern** side ([`pattern_unfolded`]).
    /// A constant is spelled the same in the pattern's scratch world and the
    /// committed one, so its body needs no rescoping. `None` when it does
    /// not unfold (an axiom, a withheld definition).
    pub(super) unfold_constant: &'a dyn Fn(&Term) -> Option<Term>,
    /// A pattern `a + k`, `k` a positive numeral, one successor down:
    /// `a + (k - 1)`, or `a` itself at `k = 1`. `Nat::add` recurses on its
    /// second argument, so `a + k` *is* `Succ(a + (k - 1))` after one δι
    /// step, and `?n + 1` against `Succ(m)` learns `?n := m` — the converse
    /// of [`Self::canonical_head`]'s `Succ(?n)` against `m + 1`, where the
    /// pattern is the side that has to step (issues/unify-plus-one-pattern.md).
    /// `None` for anything else.
    pub(super) succ_pred: &'a dyn Fn(&Term) -> Option<Term>,
    /// Whether the approximate rules may write now ([`Guesses`]).
    pub(super) guesses: Guesses<'a>,
    /// Told when the two sides are **decidedly different** ([`Clash`]).
    /// `None` keeps the unifier silent about it, as every learning caller
    /// does.
    pub(super) clash: Option<&'a Clash>,
}

/// The unifier's one negative answer: the pattern and the subject meet,
/// along a path of **injective** formers from the root, at two canonical
/// forms that differ — two type formers (`Σ` against `Id`), two code formers,
/// two numerals, `Zero` against `Succ`, `inl` against `inr`. No solution of
/// the pattern's slots makes those equal, so no solution makes the roots
/// equal: instance search drops a candidate whose conclusion clashes with
/// the goal before building it (issues/instance-conclusion-matched-first.md).
///
/// Below an application's arguments, a projection's receiver or an
/// eliminator, a difference decides nothing — `f(0)` and `f(1)` may well be
/// equal — so a descent through one of those is counted in `opaque`, and a
/// clash is recorded only at depth zero. A subject's reduct (the δ-lazy step,
/// a canonical head) stands for the subject itself, so those steps are not
/// opaque. A distinct-heads mismatch that does not unfold is not a clash
/// either: the pattern's own head may unfold, and only the subject is ever
/// unfolded here.
#[derive(Default)]
pub(crate) struct Clash {
    seen: Cell<bool>,
    opaque: Cell<u32>,
}

impl Clash {
    /// Did the two sides clash?
    pub(crate) fn seen(&self) -> bool {
        self.seen.get()
    }

    #[inline]
    fn is_opaque(&self) -> bool {
        self.opaque.get() > 0
    }
}

/// Per-`unify_ty_root` DAG memoization and completion state.
///
/// Retains `Rc` clones for every visited pair so heap addresses cannot be
/// reused mid-unification (even for temporaries created by `beta_head` or
/// `decoded`). Cleared whenever a slot transitions `Unsolved -> Solved` so
/// rules that branch on whether a meta is solved (flex-head guards,
/// `zonked_tm`) re-evaluate with the new solution.
struct UnifyMemo {
    ty_seen: NameMap<(usize, usize, u32, bool), (Rc<Type>, Rc<Type>)>,
    tm_seen: NameMap<(usize, usize, u32, bool), (Rc<Term>, Rc<Term>)>,
    unsolved: usize,
    skipped_flex: bool,
}

impl UnifyMemo {
    #[inline]
    fn new(sols: &[Sol]) -> Self {
        let unsolved = sols.iter().filter(|s| matches!(s, Sol::Unsolved)).count();
        Self {
            ty_seen: NameMap::default(),
            tm_seen: NameMap::default(),
            unsolved,
            skipped_flex: false,
        }
    }

    #[inline]
    fn done(&self, u: &U<'_>) -> bool {
        self.unsolved == 0 && u.disagree.is_none() && u.clash.is_none()
    }

    #[inline]
    fn note_solved(&mut self) {
        self.unsolved = self.unsolved.saturating_sub(1);
        if self.skipped_flex {
            self.ty_seen.clear();
            self.tm_seen.clear();
            self.skipped_flex = false;
        }
    }

    #[inline]
    fn visit_ty(&mut self, pat: &Rc<Type>, subj: &Rc<Type>, d: u32, opaque: bool) -> bool {
        let key = (Rc::as_ptr(pat) as usize, Rc::as_ptr(subj) as usize, d, opaque);
        if self.ty_seen.contains_key(&key) {
            return false;
        }
        self.ty_seen.insert(key, (Rc::clone(pat), Rc::clone(subj)));
        true
    }

    #[inline]
    fn visit_tm(&mut self, pat: &Rc<Term>, subj: &Rc<Term>, d: u32, opaque: bool) -> bool {
        let key = (Rc::as_ptr(pat) as usize, Rc::as_ptr(subj) as usize, d, opaque);
        if self.tm_seen.contains_key(&key) {
            return false;
        }
        self.tm_seen.insert(key, (Rc::clone(pat), Rc::clone(subj)));
        true
    }
}

/// Note a clash at the current position, if the path to it is injective.
fn clash(u: &U<'_>) {
    if let Some(c) = u.clash
        && c.opaque.get() == 0
    {
        c.seen.set(true);
    }
}

/// Run `f` below a non-injective position ([`Clash`]).
fn opaquely<R>(u: &U<'_>, f: impl FnOnce() -> R) -> R {
    if let Some(c) = u.clash {
        c.opaque.set(c.opaque.get() + 1);
        let r = f();
        c.opaque.set(c.opaque.get() - 1);
        r
    } else {
        f()
    }
}

/// A type former that is its own normal form, by kind: two of different
/// kinds are different types whatever their components. `El` (it decodes a
/// code that may compute) and the global and modal formers are not.
fn former_kind(t: &Type) -> Option<u8> {
    Some(match t {
        Type::Nat => 0,
        Type::Pi { .. } => 1,
        Type::Ty(_) => 2,
        Type::Id { .. } => 3,
        Type::SEq { .. } => 4,
        Type::SEmpty { .. } => 5,
        Type::Squash { .. } => 6,
        Type::Sigma { .. } => 7,
        Type::Unit { .. } => 8,
        Type::Empty { .. } => 9,
        Type::Sum { .. } => 10,
        Type::Vec { .. } => 11,
        Type::Fin { .. } => 12,
        Type::Wf { .. } => 13,
        Type::DVec { .. } => 14,
        Type::IWf { .. } => 15,
        Type::W { .. } => 16,
        _ => return None,
    })
}

/// A canonical term's constructor, by kind: a code former, or a natural
/// number's `Zero`/`Succ` (a numeral is either, by its value). Two different
/// kinds never convert.
fn canonical_kind(t: &Term) -> Option<u8> {
    Some(match t {
        Term::Zero => 0,
        Term::NatLit(k) if k.is_zero() => 0,
        Term::Succ(_) | Term::NatLit(_) => 1,
        Term::TmNat => 2,
        Term::TmPi { .. } => 3,
        Term::TmTy { .. } => 4,
        Term::TmId { .. } => 5,
        Term::TmSEq { .. } => 6,
        Term::TmSEmpty { .. } => 7,
        Term::TmSquash { .. } => 8,
        Term::TmSigma { .. } => 9,
        Term::TmUnit { .. } => 10,
        Term::TmEmpty { .. } => 11,
        Term::TmSum { .. } => 12,
        Term::TmW { .. } => 13,
        Term::TmVec { .. } => 14,
        Term::TmFin { .. } => 15,
        Term::TmWf { .. } => 16,
        Term::TmDVec { .. } => 17,
        Term::TmIWf { .. } => 18,
        Term::TmM { .. } => 19,
        _ => return None,
    })
}

/// What the unifier does at one of its **guesses**: a rule that picks one
/// solution among several the equation allows, rather than the one it
/// forces (docs/elaborator/elaborator-principles-survey.md P2,
/// issues/unifier-guesses-postponed.md). There are two, both at an unsolved
/// applied meta whose rigid subject spine is **longer** than the pattern's:
/// `?M(Nat) ≟ Pair2<Nat, Bool>` learns `?M := Pair2<Nat>` (the head with its
/// leading arguments, the last argument abstracted), though `λ A ⇒
/// Pair2<A, Bool>` and `λ _ ⇒ Pair2<Nat, Bool>` solve it as well; and
/// `?op(x, y) ≟ append<A>(x, y)` learns the type prefix the same way. The
/// equal-length alignment, a meta at a declared slot ([`slot_pair`]) and
/// every first-order rule are decided, and run in every mode.
#[derive(Clone, Copy)]
pub(crate) enum Guesses<'a> {
    /// Guess where the rule applies, as every caller but an application's
    /// own reads did before guesses were ordered.
    Take,
    /// Do not guess: leave the slot open and set the flag, so the caller can
    /// take the guess **last**, once every forced solution the call has
    /// (its other arguments, the expected type) is in.
    Postpone(&'a Cell<bool>),
    /// Guess, and record the slot guessed, so that a refusal downstream can
    /// name the guess rather than only its consequence.
    Record(&'a RefCell<Vec<usize>>),
}

impl Guesses<'_> {
    /// May the guess at `slot` be taken now?
    fn take(self, slot: usize) -> bool {
        match self {
            Guesses::Take => true,
            Guesses::Postpone(postponed) => {
                postponed.set(true);
                false
            }
            Guesses::Record(guessed) => {
                let mut guessed = guessed.borrow_mut();
                if !guessed.contains(&slot) {
                    guessed.push(slot);
                }
                true
            }
        }
    }
}

/// Is `?M(p̄) ≟ C(ā)`, with `?M` the open slot `slot`, a guess: a subject
/// spine longer than the pattern's, so that `?M` would take `C` with leading
/// arguments the equation does not force ([`Guesses`])?
fn guess_at(head: &Term, n: u32, pat: &Term, subj: &Term, sols: &[Sol]) -> Option<usize> {
    let Term::GlobalTm { var, .. } = head else { return None };
    let slot = var.innermost(n)? as usize;
    (matches!(sols[slot], Sol::Unsolved) && spine_len(subj) > spine_len(pat)).then_some(slot)
}

/// The subject `s`, `d` binders past `gamma`, unfolded to its next head
/// ([`U::next_head`]) and weakened back: the δ-lazy order's one step at a
/// rigid head mismatch. Only the subject unfolds. It is committed-world and
/// closed under `gamma` once strengthened; the pattern mentions this call's
/// metas, which no world here declares. Learning from a reduct of the
/// subject learns what conversion with the subject would: they convert.
fn subject_unfolded(u: &U<'_>, s: &Term, d: u32) -> Option<Term> {
    let s0 = u.subject_tm(s, d)?;
    let w = (u.next_head)(&s0)?;
    let w = match u.subject_metas {
        Some((m, _)) => w.shift_global(m),
        None => w,
    };
    Some(w.apply_local(&embed(u.gamma, d)))
}

/// The unifier's one write. An open slot takes `s` if [`U::admit`] lets
/// it; a solved one is compared with `s` when a caller listens
/// ([`U::disagree`]); a withheld one is never touched.
fn assign(u: &U<'_>, slot: usize, s: Term, sols: &mut [Sol], memo: &mut UnifyMemo) {
    match &sols[slot] {
        Sol::Unsolved => {
            if (u.admit)(slot, &s, sols) {
                sols[slot] = Sol::Solved(Rc::new(s));
                memo.note_solved();
            }
        }
        Sol::Solved(t) => {
            if let Some(disagree) = u.disagree
                && **t != s
            {
                disagree(slot, &s);
            }
        }
        Sol::Withheld => {}
    }
}

/// Is a write to `slot` worth reading the subject for: open, or solved
/// and compared.
fn writable(u: &U<'_>, slot: usize, sols: &[Sol]) -> bool {
    match &sols[slot] {
        Sol::Unsolved => true,
        Sol::Solved(_) => u.disagree.is_some(),
        Sol::Withheld => false,
    }
}

impl<'a> U<'a> {
    fn subject_ty(&self, t: &Type, d: u32) -> Option<Type> {
        let t = strengthen_ty(self.gamma, t, d)?;
        match self.subject_metas {
            Some((n, sols)) => zonked(&t, n, sols),
            None => Some(t),
        }
    }

    fn subject_tm(&self, t: &Term, d: u32) -> Option<Term> {
        let t = strengthen_tm(self.gamma, t, d)?;
        match self.subject_metas {
            Some((n, sols)) => zonked_tm(&t, n, sols),
            None => Some(t),
        }
    }

    /// Are a pattern spine's head and a subject spine's head two **different
    /// atoms** — distinct locals, distinct committed globals, or one of each?
    /// Neither kind is a meta, so no solution makes them one: the spines are
    /// different applications, and their arguments have nothing to pair. A
    /// pattern's committed global sits `n` above its committed index, and a
    /// partially known subject's `m` above its own; one of the subject's
    /// metas (below `m`) is not an atom. Locals compare at the same depth on
    /// both sides. Anything else (a projection, a λ, a meta) is not decided
    /// here.
    fn distinct_heads(&self, pat: &Term, subj: &Term, n: u32) -> bool {
        let m = self.subject_metas.map_or(0, |(m, _)| m);
        match (pat, subj) {
            (Term::Var(a), Term::Var(b)) => a != b,
            (Term::GlobalTm { var: a, .. }, Term::GlobalTm { var: b, .. }) => {
                // Each read below its own side's metas: two committed
                // bindings, and not the same one.
                matches!((a.below(n), b.below(m)), (Some(a), Some(b)) if a != b)
            }
            (Term::Var(_), Term::GlobalTm { var, .. }) => var.innermost(m).is_none(),
            (Term::GlobalTm { var, .. }, Term::Var(_)) => var.innermost(n).is_none(),
            _ => false,
        }
    }

    /// No head can be read: every `app@` spine is refused by
    /// [`matching_value_spine`], and nothing else changes.
    #[cfg(test)]
    pub(super) fn syntactic(gamma: &'a LocalCtx) -> Self {
        U {
            gamma,
            subject_metas: None,
            type_args: &|_, _| None,
            canonical_head: &|_, _| None,
            respell: &|_| None,
            constructor: &|_| None,
            slot_view: &|_| None,
            slot_type: &|_, _| None,
            admit: &|_, _, _| true,
            disagree: None,
            next_head: &|_| None,
            unfold_constant: &|_| None,
            succ_pred: &|_| None,
            guesses: Guesses::Take,
            clash: None,
        }
    }
}

/// [`unify_ty`] as the elaborator enters it: one bracket per *root* attempt,
/// so the timer measures unification and the recursive congruence below it
/// carries no clock at all (`docs/infrastructure/instrumentation-design.md` §5).
pub(super) fn unify_ty_root(
    u: &U<'_>,
    pat: &Type,
    subj: &Type,
    n: u32,
    d: u32,
    sols: &mut [Sol],
) {
    crate::stats::count(crate::stats::Counter::UnifyCalls);
    crate::stats::timed(crate::stats::Timer::Unify, || unify_ty(u, pat, subj, n, d, sols));
}

thread_local! {
    /// Each type meta the `El` rule declined to solve because the subject sat
    /// at another level: `(meta, its level, the subject's)`. Read by the
    /// unsolved-argument message, which otherwise says no argument mentions
    /// the parameter (issues/implicit-type-argument-above-its-level.md).
    static LEVEL_DECLINED: RefCell<Vec<(u32, Level, Level)>> = const { RefCell::new(Vec::new()) };
}

/// Forget the level declines recorded so far (a new call's metas).
pub(crate) fn clear_level_declines() {
    LEVEL_DECLINED.with(|c| c.borrow_mut().clear());
}

/// The level decline recorded for meta `slot`, if any: `(its level, the
/// level of the type offered for it)`.
pub(crate) fn level_decline(slot: u32) -> Option<(Level, Level)> {
    LEVEL_DECLINED.with(|c| c.borrow().iter().rev().find(|(m, _, _)| *m == slot).map(|(_, a, b)| (a.clone(), b.clone())))
}

/// A type's level where its head states it, `None` where reading it would
/// mean typing a code.
fn apparent_level(t: &Type) -> Option<Level> {
    match t {
        Type::El { level, .. } => Some(level.clone()),
        Type::Nat => Some(Level::Zero),
        Type::Ty(l) => Some(l.plus(1)),
        Type::Pi { dom_level, cod_level, .. } => Some(Level::max(dom_level.clone(), cod_level.clone())),
        Type::Sigma { fst_level, snd_level, .. } => Some(Level::max(fst_level.clone(), snd_level.clone())),
        _ => None,
    }
}

pub(super) fn unify_ty(
    u: &U<'_>,
    pat: &Type,
    subj: &Type,
    n: u32,
    d: u32,
    sols: &mut [Sol],
) {
    let mut memo = UnifyMemo::new(sols);
    if memo.done(u) {
        return;
    }
    unify_ty_in(u, pat, subj, n, d, sols, &mut memo);
}

#[inline]
fn unify_ty_rc(
    u: &U<'_>,
    pat: &Rc<Type>,
    subj: &Rc<Type>,
    n: u32,
    d: u32,
    sols: &mut [Sol],
    memo: &mut UnifyMemo,
) {
    if memo.done(u) {
        return;
    }
    if u.clash.is_none()
        && matches!(&**pat, Type::Nat | Type::Ty(_) | Type::Unit { .. } | Type::Empty { .. } | Type::SEmpty { .. })
    {
        return;
    }
    if (Rc::strong_count(pat) == 1 && Rc::strong_count(subj) == 1)
        || matches!(&**pat, Type::El { tm, .. } if matches!(&**tm, Term::GlobalTm { var, .. } if var.innermost(n).is_some()))
    {
        unify_ty_in(u, pat, subj, n, d, sols, memo);
        return;
    }
    let opaque = u.clash.is_some_and(Clash::is_opaque);
    if !memo.visit_ty(pat, subj, d, opaque) {
        return;
    }
    unify_ty_in(u, pat, subj, n, d, sols, memo);
}

fn unify_ty_in(
    u: &U<'_>,
    pat: &Type,
    subj: &Type,
    n: u32,
    d: u32,
    sols: &mut [Sol],
    memo: &mut UnifyMemo,
) {
    if memo.done(u) {
        return;
    }
    // The `El` rule. Checked before the congruence so that `El ?A` meeting a
    // *decoded* `El t` still solves rather than descending into the code.
    if let Type::El { tm, level } = pat
        && let Term::GlobalTm { var, subst } = &**tm
        && let Some(slot) = var.innermost(n)
    {
        // Universes do not cumulate: a meta standing for a type at one level
        // is never solved by a type at another
        // (issues/implicit-type-argument-above-its-level.md). Declined, so
        // the call reports the parameter it could not fill.
        if let Some(l) = apparent_level(subj).filter(|l| !l.equiv(level)) {
            LEVEL_DECLINED.with(|c| c.borrow_mut().push((slot, level.clone(), l)));
            return;
        }
        // The Miller-pattern guard (docs/elaborator/unifier-completeness-design.md §6):
        // the delayed substitution must be exactly the weakened identity
        // `embed(Γ, d)` — the one condition under which taking the
        // strengthened subject verbatim *is* the pattern inversion. Every
        // reachable renaming today is of this class (established structurally
        // and by an instrumented full run, design §6.1); anything else — a
        // non-variable payload, and the today-unreachable permuted or
        // dropping renamings — is declined, which learn-only always permits.
        if writable(u, slot as usize, sols)
            && is_embed(subst, u.gamma, d)
            && let Some(s) = u.subject_ty(subj, d)
            && let Some(c) = code::code_of(&s)
        {
            assign(u, slot as usize, c, sols, memo);
        }
        return;
    }
    // A subject whose code is a β-redex — the type of an `∃`'s proof read
    // off a call, `El(app(λk. P; witness))` — is read as its contractum,
    // which may itself be a former a pattern `Id`/`Π`/… meets
    // (issues/exists-proof-projection-type-not-reduced.md). Against an `El`
    // pattern the codes meet in `unify_tm`, which contracts both sides.
    let contracted;
    let subj = match subj {
        Type::El { level, tm } if !matches!(pat, Type::El { .. }) => match spelling::beta_head(tm) {
            Some(r) => {
                contracted = Type::El { level: level.clone(), tm: Rc::new(r) };
                &contracted
            }
            None => subj,
        },
        _ => subj,
    };
    // The subject may be `El` of a canonical code rather than the former
    // itself — a record field read off a type that arrived through a
    // `Val -> Type` *value* is exactly that (docs/language/record-type-values.md §4).
    // `decoded` is the same context-free strip the structural readers of
    // `inductive.rs` use: canonical codes only, never a neutral, so this walk
    // still does no δ. Below the pattern's own `El` rule, which must keep
    // seeing an undecoded subject so `El ?A` solves whole.
    let subj = &*inductive::decoded(subj);
    match (pat, subj) {
        (
            Type::Id {
                ty: t1,
                lhs: a1,
                rhs: b1,
                ..
            },
            Type::Id {
                ty: t2,
                lhs: a2,
                rhs: b2,
                ..
            },
        ) => {
            unify_ty_rc(u, t1, t2, n, d, sols, memo);
            unify_tm_rc(u, a1, a2, n, d, sols, memo);
            unify_tm_rc(u, b1, b2, n, d, sols, memo);
        }
        // `Π`/`Σ`/`W` bind in their second component; `+` does not.
        (
            Type::Pi {
                dom: a1, cod: b1, ..
            },
            Type::Pi {
                dom: a2, cod: b2, ..
            },
        )
        | (
            Type::Sigma {
                fst: a1, snd: b1, ..
            },
            Type::Sigma {
                fst: a2, snd: b2, ..
            },
        )
        | (
            Type::W {
                shape: a1, pos: b1, ..
            },
            Type::W {
                shape: a2, pos: b2, ..
            },
        ) => {
            unify_ty_rc(u, a1, a2, n, d, sols, memo);
            unify_ty_rc(u, b1, b2, n, d + 1, sols, memo);
        }
        (
            Type::Sum {
                lhs: a1, rhs: b1, ..
            },
            Type::Sum {
                lhs: a2, rhs: b2, ..
            },
        ) => {
            unify_ty_rc(u, a1, a2, n, d, sols, memo);
            unify_ty_rc(u, b1, b2, n, d, sols, memo);
        }
        (
            Type::Vec {
                elem: e1, len: k1, ..
            },
            Type::Vec {
                elem: e2, len: k2, ..
            },
        ) => {
            unify_ty_rc(u, e1, e2, n, d, sols, memo);
            unify_tm_rc(u, k1, k2, n, d, sols, memo);
        }
        // A `Wf`'s arity is scoped under its shape binder — the same +1 a `Σ`
        // tail gets, and the reason this is not a flat structural walk.
        (
            Type::Wf {
                shape: s1,
                arity: a1,
                ..
            },
            Type::Wf {
                shape: s2,
                arity: a2,
                ..
            },
        ) => {
            unify_ty_rc(u, s1, s2, n, d, sols, memo);
            unify_tm_rc(u, a1, a2, n, d + 1, sols, memo);
        }
        (Type::Fin { len: k1 }, Type::Fin { len: k2 }) => {
            unify_tm_rc(u, k1, k2, n, d, sols, memo);
        }
        // `∥A∥`: the payload type is learned from (`Decide<∥P∥>`'s `P`).
        (Type::Squash { ty: a1, .. }, Type::Squash { ty: a2, .. }) => {
            unify_ty_rc(u, a1, a2, n, d, sols, memo);
        }
        // A codata instance `M(I; S; P; next)(j)`: the shape binds the index,
        // the positions index and shape, `next` all three
        // (docs/inductives/codata-elaborator-design.md §2) — so a type argument read off
        // a constructor's field is learned under those binders.
        (Type::M { sig: g1, index: j1 }, Type::M { sig: g2, index: j2 }) => {
            if !Rc::ptr_eq(g1, g2) {
                unify_ty_rc(u, &g1.idx, &g2.idx, n, d, sols, memo);
                unify_ty_rc(u, &g1.shape, &g2.shape, n, d + 1, sols, memo);
                unify_ty_rc(u, &g1.pos, &g2.pos, n, d + 2, sols, memo);
                unify_tm_rc(u, &g1.next, &g2.next, n, d + 3, sols, memo);
            }
            unify_tm_rc(u, j1, j2, n, d, sols, memo);
        }
        // An `IWf`-route family instance (docs/kernel/iwf-former-design.md §8): the
        // arity and output index are scoped under the shape binder, the child
        // index under it and the position. A type argument is learned from
        // the shape, where its stored fields mention it.
        (Type::IWf { sig: g1, index: j1 }, Type::IWf { sig: g2, index: j2 }) => {
            if !Rc::ptr_eq(g1, g2) {
                unify_ty_rc(u, &g1.idx, &g2.idx, n, d, sols, memo);
                unify_ty_rc(u, &g1.shape, &g2.shape, n, d, sols, memo);
                unify_tm_rc(u, &g1.arity, &g2.arity, n, d + 1, sols, memo);
                unify_tm_rc(u, &g1.out, &g2.out, n, d + 1, sols, memo);
                unify_tm_rc(u, &g1.child, &g2.child, n, d + 2, sols, memo);
            }
            unify_tm_rc(u, j1, j2, n, d, sols, memo);
        }
        (
            Type::DVec {
                len: k1, fam: f1, ..
            },
            Type::DVec {
                len: k2, fam: f2, ..
            },
        ) => {
            unify_tm_rc(u, k1, k2, n, d, sols, memo);
            unify_ty_rc(u, f1, f2, n, d + 1, sols, memo);
        }
        (Type::El { tm: t1, .. }, Type::El { tm: t2, .. }) => {
            unify_tm_rc(u, t1, t2, n, d, sols, memo);
        }
        // `El(?C(x̄))`, a Miller pattern, against a type former: the family's
        // value is the former's code abstracted over the arguments
        // ([`miller`]) — `λ a => Bool` read through a record field's `C(a)`
        // (issues/implicit-constant-family-record-parameter.md). Before the
        // re-spelling below, which could only meet a former that mentions
        // none of the walk's binders, and whose first-order alignment would
        // then pair the arguments with whatever the re-spelled code applies:
        // `?C := List` from `List(Nat)`, refused by the kernel later.
        (Type::El { tm, .. }, s) if !matches!(s, Type::El { .. }) && miller_spine(u, tm, n, d, sols).is_some() => {
            if let Some(c) = code::code_of(s) {
                unify_tm_in(u, tm, &c, n, d, sols, memo);
            }
        }
        // A pattern spelled through a declaration's code, `El(app(D#code;
        // ?A))`, against the inline lowering of the same declaration: the
        // two spellings share nothing structural to align. Re-spell the
        // subject as the reference the pattern uses and align those. Only
        // while the pattern still has something to learn — its code mentions
        // an unsolved meta — and only for a committed code at the head, never
        // a flex one. Scoped like the term reduction: strengthened to
        // `gamma`, re-spelled there, weakened back.
        (Type::El { tm, .. }, s)
            if !matches!(s, Type::El { .. })
                && (committed_head(tm, n) || flex_applied_head(tm, n))
                && has_unsolved_tm(tm, n, sols) =>
        {
            let flex = !committed_head(tm, n);
            let Some(s0) = u.subject_ty(s, d) else { return };
            let respelled = (u.respell)(&s0);
            if respelled.is_none()
                && flex
                && let Some(Type::El { tm: c, .. }) = (u.constructor)(&s0)
            {
                let c = match u.subject_metas {
                    Some((m, _)) => c.shift_global(m),
                    None => (*c).clone(),
                };
                opaquely(u, || flex_spine(u, tm, &c.apply_local(&embed(u.gamma, d)), n, d, sols, memo));
                return;
            }
            // `?M(p)` against a declaration with a declared slot: `?M` is the
            // constructor at that slot and `p` its argument there, rather than
            // the head with the leading arguments.
            if flex
                && let Some(Type::El { tm: r, .. }) = &respelled
                && opaquely(u, || slot_pair(u, tm, r, n, d, sols, memo))
            {
                return;
            }
            if let Some(r @ Type::El { .. }) = respelled {
                let r = match u.subject_metas {
                    Some((m, _)) => r.shift_global(m),
                    None => r,
                };
                unify_ty_in(u, pat, &r.apply_local(&embed(u.gamma, d)), n, d, sols, memo);
            }
        }
        // A former against `El` of a code a definition computes: the
        // δ-lazy order's step at the type level. The subject's code unfolds
        // to its next head, and the decoded result meets the pattern again
        // (issues/unifier-lazy-delta.md) — a hypothesis `Lt(x, y)` against a
        // domain spelled as the `Id` or `Π` its definition is.
        (p, Type::El { level, tm })
            if !matches!(p, Type::El { .. } | Type::Ty(_)) && reducible(tm) && has_unsolved_ty(pat, n, sols) =>
        {
            if let Some(r) = subject_unfolded(u, tm, d) {
                let unfolded = Type::El { level: level.clone(), tm: Rc::new(r) };
                unify_ty_in(u, pat, &unfolded, n, d, sols, memo);
            }
        }
        // `Nat`/`Unit`/`Empty`/`Ty` and every mismatched pairing: nothing to
        // learn. A mismatch is not an error here — this function only ever
        // learns, and the kernel is what decides whether the call typechecks.
        // Two formers of different kinds are told, though ([`Clash`]).
        (p, s) => {
            if let (Some(a), Some(b)) = (former_kind(p), former_kind(s))
                && a != b
            {
                clash(u);
            }
        }
    }
}

/// Term-level companion of [`unify_ty`]. When `pat` is an unsolved
/// metavariable under the weakened identity renaming `embed(Γ, d)` (the
/// Miller pattern condition, in the one class reachable today — design §6),
/// record the strengthened subject; otherwise recurse through matching heads
/// toward nested metas. For an occurrence `?m^{embed(Γ,d)}` and a subject `s`
/// with `strengthen_tm(Γ, s, d) = Some(s₀)`, the recorded `?m := s₀`
/// satisfies `s₀[embed(Γ,d)] = s₀.shift(d) = s` — the verbatim take plus the
/// strengthening that already runs *is* the inversion for this class.
/// How many arguments a spine applies. Used by the value-spine rule.
fn spine_len(mut t: &Term) -> usize {
    let mut k = 0;
    while let Some((fun, _)) = spelling::app_of(t) {
        k += 1;
        t = fun;
    }
    k
}

/// The subject is in the committed world, so even global index zero is
/// rigid: only the pattern uses indices below `n` as scratch metas. A field
/// read off a rigid receiver is as rigid as the receiver: a class
/// dictionary's `K.inv(x)` is `fst@(snd@(…(d)))(x)`, which a morphism's
/// `?neg_b(map(x))` learns `?neg_b := K.inv` from
/// (issues/cast-reading-through-local-morphism.md).
fn rigid_head(mut t: &Term) -> bool {
    while let Some((fun, _)) = spelling::app_of(t) {
        t = fun;
    }
    while let Some((_, receiver)) = projection_of(t) {
        t = receiver;
    }
    matches!(t, Term::Var(_) | Term::GlobalTm { .. })
}

/// A pattern spine head that cannot be solved: a local, or a committed
/// global (index `n` or above in the scratch world).
fn rigid_atom(head: &Term, n: u32) -> bool {
    match head {
        Term::Var(_) => true,
        Term::GlobalTm { var, .. } => var.innermost(n).is_none(),
        _ => false,
    }
}

/// Align value arguments, allowing only a leading type-argument prefix on
/// the rigid side: `?op(x, y)` can learn `append<A>`, but `?f(x)` must not
/// learn `add(a)` from `add(a, x)`.
fn matching_value_spine(u: &U<'_>, pat: &Term, subj: &Term, d: u32) -> bool {
    let committed;
    let mut subj = if let Some((n, sols)) = u.subject_metas {
        let Some(t) = zonked_tm(subj, n, sols) else { return false; };
        committed = t;
        &committed
    } else { subj };
    if !rigid_head(subj) {
        return false;
    }
    for _ in 0..spine_len(pat) {
        let Some((fun, _)) = spelling::app_of(subj) else {
            return false;
        };
        subj = fun;
    }
    // The remaining prefix must be type arguments. An `app` node states its
    // domain; an `app@` node's is its head's, read once for the whole
    // prefix only when one is present.
    let mut heads: Option<Vec<bool>> = None;
    let mut k = spine_len(subj);
    while let Some((fun, _)) = spelling::app_of(subj) {
        k -= 1;
        let is_ty = match subj {
            Term::App { dom, .. } => matches!(&**dom, Type::Ty(_)),
            _ => {
                if heads.is_none() {
                    heads = (u.type_args)(subj, d);
                }
                match heads.as_ref().and_then(|h| h.get(k)) {
                    Some(t) => *t,
                    None => return false,
                }
            }
        };
        if !is_ty {
            return false;
        }
        subj = fun;
    }
    true
}

#[cfg(test)]
fn unify_tm(u: &U<'_>, pat: &Term, subj: &Term, n: u32, d: u32, sols: &mut [Sol]) {
    let mut memo = UnifyMemo::new(sols);
    if memo.done(u) {
        return;
    }
    unify_tm_in(u, pat, subj, n, d, sols, &mut memo);
}

#[inline]
fn unify_tm_rc(
    u: &U<'_>,
    pat: &Rc<Term>,
    subj: &Rc<Term>,
    n: u32,
    d: u32,
    sols: &mut [Sol],
    memo: &mut UnifyMemo,
) {
    if memo.done(u) {
        return;
    }
    if let Term::GlobalTm { var, subst } = &**pat {
        if var.innermost(n).is_some() {
            unify_tm_in(u, pat, subj, n, d, sols, memo);
            return;
        }
        if subst.terms.is_empty() && u.clash.is_none() {
            return;
        }
    }
    if u.clash.is_none()
        && matches!(
            &**pat,
            Term::Var(_)
                | Term::TmNat
                | Term::TmTy(_)
                | Term::TmUnit { .. }
                | Term::TmEmpty { .. }
                | Term::TmSEmpty { .. }
                | Term::Zero
                | Term::NatLit(_)
                | Term::Triv { .. }
        )
    {
        return;
    }
    if Rc::strong_count(pat) == 1 && Rc::strong_count(subj) == 1 {
        unify_tm_in(u, pat, subj, n, d, sols, memo);
        return;
    }
    let opaque = u.clash.is_some_and(Clash::is_opaque);
    if !memo.visit_tm(pat, subj, d, opaque) {
        return;
    }
    unify_tm_in(u, pat, subj, n, d, sols, memo);
}

fn unify_tm_in(u: &U<'_>, pat: &Term, subj: &Term, n: u32, d: u32, sols: &mut [Sol], memo: &mut UnifyMemo) {
    if memo.done(u) {
        return;
    }
    if let Term::GlobalTm { var, subst } = pat
        && let Some(slot) = var.innermost(n)
    {
        if writable(u, slot as usize, sols)
            && is_embed(subst, u.gamma, d)
            && let Some(s) = u.subject_tm(subj, d)
        {
            assign(u, slot as usize, s, sols, memo);
        }
        return;
    }
    // A side headed by a β-redex has nothing to align until it contracts:
    // the application congruence would pair the other side's spine against
    // the λ and its argument, and teach the pattern's last argument the
    // redex's (issues/exists-proof-projection-type-not-reduced.md). Both
    // sides contract, since a pattern carries redexes too — a record field
    // `protected(register)` instantiated at `λ r => Kept(?scratch, r)` — and
    // one contracted against one not would stop meeting. Contracting head
    // λs is syntactic and needs no context, so it runs before any other
    // rule, on every pairing; a well-typed term's head redexes run out.
    let (p, s) = (spelling::beta_head(pat), spelling::beta_head(subj));
    if p.is_some() || s.is_some() {
        let pat = p.as_ref().unwrap_or(pat);
        let subj = s.as_ref().unwrap_or(subj);
        return unify_tm_in(u, pat, subj, n, d, sols, memo);
    }
    // A Miller pattern `?C(x̄)`, its arguments distinct binders the walk
    // entered, against a subject the congruence below would not align with
    // it: one that is no application, one that mentions none of the walk's
    // binders (a constant family's value, `λ a => Bool` read through
    // `C(a)`, where the alignment would pair `a` with an argument of the
    // value), a spine the flex-head guard refuses (`?in(a)` against
    // `x.In(a)`: the leading `x` is a value), or a spine whose trailing
    // arguments are not literally `x̄` (`?P(n)` against `Not(Q(n))`: first-
    // order alignment would try to equate `n` with `Q(n)` and assign
    // `?P := Not`, whereas Miller abstraction `?P := λ n => Not(Q(n))` is
    // exact; issues/predicate-lambda-unification.md). A spine the congruence
    // does align keeps its first-order solution (`?C := Big` from `Big(a)`),
    // which callers have always been given.
    if let Some((slot, args)) = miller_spine(u, pat, n, d, sols)
        && (!spelling::is_app(subj)
            || u.subject_tm(subj, d).is_some()
            || !matching_value_spine(u, pat, subj, d)
            || !eta_spine_args(subj, &args))
        && miller(u, slot, &args, subj, d, sols, memo)
    {
        return;
    }
    match (pat, subj) {
        (Term::Succ(a), Term::Succ(b)) => unify_tm_rc(u, a, b, n, d, sols, memo),
        // A numeral is `Succ^k(Zero)` (kernel `NatLit`), so `Succ(?n) ≟ 8`
        // learns `?n := 7` — the width a method on `BitVec(Succ(n))` needs
        // at a literal-width receiver. Learn-only, like every case here.
        (Term::Succ(a), Term::NatLit(k)) if !k.is_zero() => {
            unify_tm_in(u, a, &heather_kernel::term::nat_lit_pred(k), n, d, sols, memo)
        }
        (Term::NatLit(k), Term::Succ(b)) if !k.is_zero() => {
            unify_tm_in(u, &heather_kernel::term::nat_lit_pred(k), b, n, d, sols, memo)
        }
        // `?n + 1` against `Succ(m)` or a positive numeral: the pattern
        // steps once, as `Nat::add` does on its second argument, and its
        // predecessor meets the subject's. Learn-only; the kernel judges.
        (p, Term::Succ(b)) if spelling::is_app(p) && let Some(q) = (u.succ_pred)(p) => {
            unify_tm_in(u, &q, b, n, d, sols, memo)
        }
        (p, Term::NatLit(k)) if !k.is_zero() && spelling::is_app(p) && let Some(q) = (u.succ_pred)(p) => {
            unify_tm_in(u, &q, &heather_kernel::term::nat_lit_pred(k), n, d, sols, memo)
        }
        // Both sides `_ + k`: `?m + 1` against `m + Succ(j)` is
        // `Succ(?m)` against `Succ(m + j)`, so the predecessors meet.
        (p, s) if spelling::is_app(p)
            && spelling::is_app(s)
            && let Some(q) = (u.succ_pred)(p)
            && let Some(r) = (u.succ_pred)(s) =>
        {
            unify_tm_in(u, &q, &r, n, d, sols, memo)
        }
        // `?n + 1` against a call that computes to a successor: the subject
        // takes its weak head, as for a canonical pattern below.
        (p, s) if spelling::is_app(p)
            && !canonical(s)
            && global_head(s)
            && let Some(q) = (u.succ_pred)(p)
            && let Some(s0) = u.subject_tm(s, d)
            && let Some(w) = (u.canonical_head)(&s0, 0)
            && matches!(w, Term::Succ(_) | Term::NatLit(_)) =>
        {
            let w = match u.subject_metas {
                Some((m, _)) => w.shift_global(m),
                None => w,
            };
            let w = w.apply_local(&embed(u.gamma, d));
            let below = match &w {
                Term::Succ(b) => (**b).clone(),
                Term::NatLit(k) => heather_kernel::term::nat_lit_pred(k),
                _ => unreachable!("matched a successor or numeral"),
            };
            unify_tm_in(u, &q, &below, n, d, sols, memo)
        }
        // Either spelling on either side: `app` and `app@` are one former
        // (`docs/elaborator/app-by-head-type-design.md` §6.2), and this congruence
        // never read the annotations.
        (p, s) if spelling::is_app(p) && spelling::is_app(s) => {
            let (f1, a1) = spelling::app_of(p).expect("an application");
            let (f2, a2) = spelling::app_of(s).expect("an application");
            // The flex-head guard (design §5.4): a pattern application whose
            // spine head is one of this call's not-yet-solved metas learns
            // nothing here. The `App` congruence would otherwise "solve"
            // `?f(?a) ≟ add(a, a)` by peeling one argument — `?f := add(a)` —
            // satisfying this occurrence and contradicting the next. Flex
            // heads applied to arbitrary terms are outside the Miller
            // fragment. Except for the aligned rigid spine below, they are
            // left to the LGG hook ([`Elaborator::solve_from_expected`]);
            // this guard keeps partial-value guessing out. In the pattern,
            // committed globals are not among the innermost `n`, so `D#fam` family spines
            // (the type-arg-inference-through-index walker) are untouched.
            let mut head = pat;
            while let Some((fun, _)) = spelling::app_of(head) {
                head = fun;
            }
            // A head meta already solved to a λ — a constructor at a
            // declared slot, `λ A. Result<A, E>` — is substituted and the
            // redex contracted first: paired positionally, `?M(?B) ≟
            // Result<Nat, Bool>` would teach `?B := Bool`, the argument the
            // λ fixes (docs/language/classes/lambda-carrier-instances-design.md §7.3).
            if let Term::GlobalTm { var, .. } = head
                && let Some(slot) = var.innermost(n)
                && sols[slot as usize].solved().is_some_and(|t| matches!(&**t, Term::Lam { .. }))
            {
                let p2 = partially_zonked_tm(pat, n, sols, u.gamma);
                if let Some(r) = spelling::beta_head(&p2) {
                    return unify_tm_in(u, &r, subj, n, d, sols, memo);
                }
            }
            // `?M(p)` against a declaration's code spine with a declared
            // slot: the constructor at that slot, not the aligned spine's
            // head plus leading arguments
            // (docs/language/classes/lambda-carrier-instances-design.md §7.3 reader 2).
            if let Term::GlobalTm { var, .. } = head
                && let Some(slot) = var.innermost(n)
                && sols[slot as usize].solved().is_none()
                && spine_len(pat) == 1
                && matches!(spine_head(s), Term::GlobalTm { .. })
                && let Some(s0) = u.subject_tm(s, d)
                && opaquely(u, || slot_pair(u, pat, &s0, n, d, sols, memo))
            {
                return;
            }
            //
            // Align the value spine against a rigid global or local head.
            // A leading type-only prefix may specialize a polymorphic
            // declaration: `?op(x, y)` learns `append<A>`. Extra value
            // arguments remain refused (`?f(x)` cannot learn `add(a)`).
            // This is structural, learn-only inference, not higher-order
            // search; the completed application still passes the kernel.
            if let Term::GlobalTm { var, .. } = head
                && let Some(slot) = var.innermost(n)
                && sols[slot as usize].solved().is_none()
                && !matching_value_spine(u, pat, subj, d)
            {
                memo.skipped_flex = true;
                return;
            }
            // The aligned spine is a guess when the subject's is longer: the
            // leading arguments `?M` takes are one choice among several
            // ([`Guesses`]), so it waits while the caller postpones guesses.
            if let Some(slot) = guess_at(head, n, pat, subj, sols)
                && !u.guesses.take(slot)
            {
                memo.skipped_flex = true;
                return;
            }
            // Two rigid spines of different lengths are never the same
            // application, so their arguments have nothing to pair: aligned
            // from the right, they pair a predicate's class indices with
            // whatever sits at the other's positions — `AbsLt(?A, ?≈, ?<,
            // ?≤, ?+, ?d, x, e)` against `-e < x ∧ x < e` taught `?+ :=
            // Rat::Lt`, and against `Close(x, y, e)`, every index one place
            // over (issues/constrained-predicate-expected-type.md). Nor are
            // two rigid spines with different heads, at any length:
            // `Has2(B(lo, hi), ?x)` against `And<Nat, Nat>` paired the
            // predicate's argument with the conjunction's second type and
            // taught `?x := ⌜Nat⌝`, which the expected type would have
            // solved as `x`
            // (issues/and-at-match-predicate-implicit-level-mismatch.md).
            //
            // Either side may still unfold to the other, and that is the
            // δ-lazy order's step, as in the kernel's conversion: a subject
            // headed by a global unfolds to its next head and is compared
            // again (issues/unifier-lazy-delta.md). `Bool::and(?a, ?b)`
            // against `g(n, m)`, where `g`'s body is `n.leb(m) && !m.leb(n)`,
            // learns `?a := n.leb(m)` rather than nothing
            // (issues/unifier-spine-across-distinct-heads.md).
            // A case analysis applied to its convoy's `refl` (`match h:`)
            // against a call: the call has to unfold before the arms have
            // anything to meet, and paired positionally the `case` would
            // meet the callee and learn nothing
            // (issues/unify-through-match-arms.md).
            let case_against_call = matches!(head, Term::Case { .. }) && !matches!(spine_head(s), Term::Case { .. });
            let mismatch = (rigid_atom(head, n) && rigid_head(s) && spine_len(p) != spine_len(s))
                || u.distinct_heads(head, spine_head(s), n)
                || case_against_call;
            if mismatch {
                unify_unfolded(u, pat, s, n, d, sols, memo);
                return;
            }
            opaquely(u, || {
                unify_tm_rc(u, f1, f2, n, d, sols, memo);
                unify_tm_rc(u, a1, a2, n, d, sols, memo);
            });
        }
        // Constructor values (issues/unify-through-constructor-values.md). An
        // inductive's constructor is a `supf`/`sup` node whose label is an
        // injection chain into a pair tower of its fields, with its children
        // a pair tower (Wf) or a λ over positions (W). A congruence lemma's
        // implicits sit inside those — `Cons(?l, ?lt)` — so without these
        // cases the goal that states them teaches nothing. Pairs and
        // injections come in two spellings (`pair` and the checked `pair@`,
        // docs/elaborator/intro-by-type-design.md), either on either side, and like
        // `app`/`app@` above the congruence never reads their annotations.
        (
            Term::Supf { label: l1, children: c1, .. },
            Term::Supf { label: l2, children: c2, .. },
        )
        | (
            Term::Sup { label: l1, children: c1, .. },
            Term::Sup { label: l2, children: c2, .. },
        ) => {
            unify_tm_rc(u, l1, l2, n, d, sols, memo);
            unify_tm_rc(u, c1, c2, n, d, sols, memo);
        }
        (p, s) if pair_of_rc(p).is_some() && pair_of_rc(s).is_some() => {
            let (a1, b1) = pair_of_rc(p).expect("a pair");
            let (a2, b2) = pair_of_rc(s).expect("a pair");
            unify_tm_rc(u, a1, a2, n, d, sols, memo);
            unify_tm_rc(u, b1, b2, n, d, sols, memo);
        }
        // A pair against a local, or a projection of one, that stands for a
        // pair: Σ's η, `x ≡ (fst@(x), snd@(x))`. A case split hands a
        // constructor's payload over as one Σ-typed binder, so `Some(?w)`,
        // `inr(pair(srefl, pair(?w, ⟨⟩)))`, meets `Some(v)` as `inr(x)`;
        // the components meet `x`'s projections, `?w := fst@(snd@(x))`.
        // Learn-only, like every case here; the conversion judges the rest.
        (p, s) if pair_of(p).is_some() && local_path(s) => {
            let (a1, b1) = pair_of(p).expect("a pair");
            let s = Rc::new(s.clone());
            unify_tm_in(u, a1, &Term::FstAt { pair: Rc::clone(&s) }, n, d, sols, memo);
            unify_tm_in(u, b1, &Term::SndAt { pair: s }, n, d, sols, memo);
        }
        (p, s) if injection_of_rc(p).is_some() && injection_of_rc(s).is_some() => {
            let (left1, v1) = injection_of_rc(p).expect("an injection");
            let (left2, v2) = injection_of_rc(s).expect("an injection");
            if left1 == left2 {
                unify_tm_rc(u, v1, v2, n, d, sols, memo);
            } else {
                clash(u);
            }
        }
        // Projections, in either spelling on either side. A record type
        // lowers inline to its fields' Σ tower, so a parameter the fields
        // read through a projection reaches the unifier as `fst@(snd@(?x))`
        // against `fst@(snd@(x))` — `U(x)` with `ok: x.k = v`
        // (issues/implicit-from-record-parameter-type.md). Same component on
        // both sides pairs the receivers. A projection is not injective, so
        // `?x := x` is one solution, not the only one: learn-only, like the
        // application congruence above, and the kernel judges the call.
        (p, s) if projection_of_rc(p).is_some() && projection_of_rc(s).is_some() => {
            let (first1, r1) = projection_of_rc(p).expect("a projection");
            let (first2, r2) = projection_of_rc(s).expect("a projection");
            if first1 == first2 {
                opaquely(u, || unify_tm_rc(u, r1, r2, n, d, sols, memo));
            }
        }
        (Term::Lam { body: b1, .. }, Term::Lam { body: b2, .. }) => {
            unify_tm_rc(u, b1, b2, n, d + 1, sols, memo);
        }
        // A call against a projection: a record field read through its
        // accessor in the pattern, `Opens::has<?P>(?ax(a, k))`, where the
        // subject arrived with the accessor already unfolded,
        // `fst@(RealAxiom::open(a, k))`. The δ-lazy order steps the subject
        // only; here the pattern is the side that has to step, so its head
        // constant unfolds and the β-redex it leaves is met again
        // (issues/implicit-constant-family-record-parameter.md).
        (p, s) if spelling::is_app(p) && projection_of(s).is_some() && has_unsolved_tm(p, n, sols) => {
            if let Some(r) = pattern_unfolded(u, p) {
                unify_tm_in(u, &r, s, n, d, sols, memo);
            }
        }
        // A canonical pattern against a subject that has to compute before
        // it is one: `BitVec(Succ(?n))` at `x: BitVec(m + Succ(k))`, or
        // `Cons(?r, ?rt)` at `rr_bytes(…)`. The subject is committed-world
        // and rigid, so its reduct is the same term; learn from that, and
        // from nothing else. A record's field sits under its lowering's Σ
        // binders, so the subject is strengthened to `gamma` (a solution has
        // to be anyway), reduced there, and weakened back — `embed(Γ, d)` is
        // that weakening. Only a global head can unfold; a variable's never
        // does, so it is not asked.
        (p, s) if canonical_pattern(p) && !canonical(s) && global_head(s) => {
            if let Some(s0) = u.subject_tm(s, d)
                && let Some(w) = (u.canonical_head)(&s0, 0)
            {
                let w = match u.subject_metas {
                    Some((m, _)) => w.shift_global(m),
                    None => w,
                };
                unify_tm_in(u, pat, &w.apply_local(&embed(u.gamma, d)), n, d, sols, memo);
            }
        }
        // A declared-index family's type is `El` of an **index recursion
        // choosing among quoted codes** — `elimN(M; z «Σ…+…»; s «…»; i)`
        // with the payload type a variable *inside* the code literals
        // (docs/inductives/inductive-indexed-lowering.md), so learning `A` from
        // `t: W3<A>(n)` means walking the eliminator and the code
        // constructors (issues/type-arg-inference-through-index.md). Same
        // license as every case here: learn-only, kernel judges. Depths are
        // each variant's own binding structure — motive and Π/Σ/W second
        // components bind one, a step binds two, `Wf`'s arity binds one,
        // `Vec`/`Fin`/`Id`/`sEq`/`+` bind nothing.
        (
            Term::ElimNat {
                motive: m1,
                base: b1,
                step: s1,
                scrut: t1,
                ..
            },
            Term::ElimNat {
                motive: m2,
                base: b2,
                step: s2,
                scrut: t2,
                ..
            },
        ) => opaquely(u, || {
            unify_ty_rc(u, m1, m2, n, d + 1, sols, memo);
            unify_tm_rc(u, b1, b2, n, d, sols, memo);
            unify_tm_rc(u, s1, s2, n, d + 2, sols, memo);
            unify_tm_rc(u, t1, t2, n, d, sols, memo);
        }),
        // Two case analyses over a sum: a `match` on a two-constructor type
        // (`Bool`'s `if`, a lowered `if h:`) is one. Their arms pair, each
        // under its own binder, so a lemma stated over a `match` whose arms
        // are its slots — `λ h => ?f(h)` — learns each arm from the term it
        // is used at (the unfolding equation of a `decreases` function).
        // Learn-only, like `elimNat`'s congruence above; the kernel judges.
        (
            Term::Case {
                lhs: a1,
                rhs: b1,
                motive: m1,
                case_l: l1,
                case_r: r1,
                scrut: t1,
                ..
            },
            Term::Case {
                lhs: a2,
                rhs: b2,
                motive: m2,
                case_l: l2,
                case_r: r2,
                scrut: t2,
                ..
            },
        ) => opaquely(u, || {
            unify_ty_rc(u, a1, a2, n, d, sols, memo);
            unify_ty_rc(u, b1, b2, n, d, sols, memo);
            unify_tm_rc(u, t1, t2, n, d, sols, memo);
            unify_ty_rc(u, m1, m2, n, d + 1, sols, memo);
            unify_tm_rc(u, l1, l2, n, d + 1, sols, memo);
            unify_tm_rc(u, r1, r2, n, d + 1, sols, memo);
        }),
        (
            Term::TmPi {
                dom: a1, cod: b1, ..
            },
            Term::TmPi {
                dom: a2, cod: b2, ..
            },
        )
        | (
            Term::TmSigma {
                fst: a1, snd: b1, ..
            },
            Term::TmSigma {
                fst: a2, snd: b2, ..
            },
        )
        | (
            Term::TmW {
                shape: a1, pos: b1, ..
            },
            Term::TmW {
                shape: a2, pos: b2, ..
            },
        )
        | (
            Term::TmWf {
                shape: a1,
                arity: b1,
                ..
            },
            Term::TmWf {
                shape: a2,
                arity: b2,
                ..
            },
        ) => {
            unify_tm_rc(u, a1, a2, n, d, sols, memo);
            unify_tm_rc(u, b1, b2, n, d + 1, sols, memo);
        }
        (Term::TmDVec { len: k1, fam: f1, .. }, Term::TmDVec { len: k2, fam: f2, .. }) => {
            unify_tm_rc(u, k1, k2, n, d, sols, memo);
            unify_tm_rc(u, f1, f2, n, d + 1, sols, memo);
        }
        (
            Term::TmIWf { idx: x1, shape: s1, arity: a1, out: o1, child: c1, index: m1, .. },
            Term::TmIWf { idx: x2, shape: s2, arity: a2, out: o2, child: c2, index: m2, .. },
        ) => {
            unify_tm_rc(u, x1, x2, n, d, sols, memo);
            unify_tm_rc(u, s1, s2, n, d, sols, memo);
            unify_tm_rc(u, a1, a2, n, d + 1, sols, memo);
            unify_tm_rc(u, o1, o2, n, d + 1, sols, memo);
            unify_tm_rc(u, c1, c2, n, d + 2, sols, memo);
            unify_tm_rc(u, m1, m2, n, d, sols, memo);
        }
        (
            Term::TmM { idx: x1, shape: s1, pos: p1, next: o1, index: j1, .. },
            Term::TmM { idx: x2, shape: s2, pos: p2, next: o2, index: j2, .. },
        ) => {
            unify_tm_rc(u, x1, x2, n, d, sols, memo);
            unify_tm_rc(u, s1, s2, n, d + 1, sols, memo);
            unify_tm_rc(u, p1, p2, n, d + 2, sols, memo);
            unify_tm_rc(u, o1, o2, n, d + 3, sols, memo);
            unify_tm_rc(u, j1, j2, n, d, sols, memo);
        }
        (
            Term::TmSum {
                lhs: a1, rhs: b1, ..
            },
            Term::TmSum {
                lhs: a2, rhs: b2, ..
            },
        ) => {
            unify_tm_rc(u, a1, a2, n, d, sols, memo);
            unify_tm_rc(u, b1, b2, n, d, sols, memo);
        }
        (Term::TmSquash { ty: a1, .. }, Term::TmSquash { ty: a2, .. }) => {
            unify_tm_rc(u, a1, a2, n, d, sols, memo);
        }
        (
            Term::TmVec {
                elem: e1, len: k1, ..
            },
            Term::TmVec {
                elem: e2, len: k2, ..
            },
        ) => {
            unify_tm_rc(u, e1, e2, n, d, sols, memo);
            unify_tm_rc(u, k1, k2, n, d, sols, memo);
        }
        (Term::TmFin { len: k1 }, Term::TmFin { len: k2 }) => {
            unify_tm_rc(u, k1, k2, n, d, sols, memo);
        }
        (
            Term::TmId {
                ty: t1,
                lhs: a1,
                rhs: b1,
                ..
            },
            Term::TmId {
                ty: t2,
                lhs: a2,
                rhs: b2,
                ..
            },
        )
        | (
            Term::TmSEq {
                ty: t1,
                lhs: a1,
                rhs: b1,
                ..
            },
            Term::TmSEq {
                ty: t2,
                lhs: a2,
                rhs: b2,
                ..
            },
        ) => {
            unify_tm_rc(u, t1, t2, n, d, sols, memo);
            unify_tm_rc(u, a1, a2, n, d, sols, memo);
            unify_tm_rc(u, b1, b2, n, d, sols, memo);
        }
        // Any other pairing: the two do not meet as they stand, and the
        // subject may still compute to something that does — a field type
        // read through a projection, `fst(⟨λ b => BitVec(64), …⟩)`, or a
        // definition's body. The δ-lazy order's step, as at a head mismatch.
        _ => unify_unfolded(u, pat, subj, n, d, sols, memo),
    }
}

/// The δ-lazy order's step (issues/unifier-lazy-delta.md): when `pat` and
/// `subj` do not meet as they stand, unfold the subject to its next head
/// ([`U::next_head`]) and compare again. Only while the pattern still has an
/// open slot to learn — otherwise there is nothing to read, and at a closed
/// verdict the unfolding is the verdict's whole evaluation
/// (issues/closed-verdict-evaluated-twice.md) — and only a subject that can
/// step: one headed by a global, a β-redex or an eliminator. Each hop is a
/// strict reduct, so the chain ends where the subject stops reducing.
fn unify_unfolded(u: &U<'_>, pat: &Term, subj: &Term, n: u32, d: u32, sols: &mut [Sol], memo: &mut UnifyMemo) {
    // Two canonical forms of different kinds: neither steps, so they are
    // different values ([`Clash`]).
    if let (Some(a), Some(b)) = (canonical_kind(pat), canonical_kind(subj))
        && (a != b || matches!((pat, subj), (Term::NatLit(x), Term::NatLit(y)) if x != y))
    {
        clash(u);
        return;
    }
    if inert_pattern(pat) || !reducible(subj) || !has_unsolved_tm(pat, n, sols) {
        return;
    }
    if let Some(r) = subject_unfolded(u, subj, d) {
        unify_tm_in(u, pat, &r, n, d, sols, memo);
    }
}

/// A pattern no rule of [`unify_tm`] reads: an eliminator with no
/// congruence (every one but `elimNat`, the projections and β's λ). Whatever
/// the subject unfolds to, the pairing falls through to
/// [`unify_unfolded`] again and learns nothing, so the δ-lazy step is
/// skipped before it zonks the pattern. That zonk is the step's whole cost
/// at such a pattern, and it is not small: a branching inductive's arity is
/// a case tree whose every node spells the remaining shape, so an
/// `n`-constructor type's `Fin(arity(?a))` paid work superlinear in `n` per
/// recursive arm of a lemma by cases
/// (issues/wide-inductive-unifier-case-descent.md).
fn inert_pattern(p: &Term) -> bool {
    matches!(
        p,
        Term::J { .. }
            | Term::ElimSEmpty { .. }
            | Term::ElimSquash { .. }
            | Term::UnsquashEmpty { .. }
            | Term::ElimEmpty { .. }
            | Term::Case { .. }
            | Term::ElimW { .. }
            | Term::ElimWf { .. }
            | Term::ElimIWf { .. }
            | Term::Out { .. }
            | Term::ElimCodeTy { .. }
            | Term::ElimCodeTm { .. }
    )
}

/// Can `t` take a head step: its spine is headed by a global (δ), a λ (β)
/// or an eliminator (ι, once its scrutinee is a constructor)?
fn reducible(t: &Term) -> bool {
    let h = spine_head(t);
    matches!(h, Term::GlobalTm { .. }) || steps_through(h)
}

/// A spine head a walk to the next head keeps stepping through: a λ (the
/// spine is a β-redex) or an eliminator, which reduces once its scrutinee
/// is a constructor and is no head a pattern could meet before then.
pub(crate) fn steps_through(h: &Term) -> bool {
    matches!(
        h,
        Term::Lam { .. }
            | Term::ElimNat { .. }
            | Term::J { .. }
            | Term::ElimSEmpty { .. }
            | Term::ElimSquash { .. }
            | Term::UnsquashEmpty { .. }
            | Term::ElimEmpty { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::FstAt { .. }
            | Term::SndAt { .. }
            | Term::Case { .. }
            | Term::ElimW { .. }
            | Term::ElimWf { .. }
            | Term::ElimIWf { .. }
            | Term::Out { .. }
            | Term::ElimCodeTy { .. }
            | Term::ElimCodeTm { .. }
    )
}

/// A form [`U::canonical_head`] can reduce a subject to.
pub(super) fn canonical(t: &Term) -> bool {
    matches!(t, Term::Succ(_) | Term::NatLit(_)) || canonical_pattern(t)
}

/// A pattern whose congruence a reduced subject could feed: every canonical
/// form but a numeral, which has no metavariable to learn.
fn canonical_pattern(t: &Term) -> bool {
    matches!(t, Term::Succ(_) | Term::Supf { .. } | Term::Sup { .. })
        || pair_of(t).is_some()
        || injection_of_rc(t).is_some()
}

/// Is the spine's head a **committed** global — in the pattern's scratch
/// world, one at index `n` or above, never a metavariable?
fn committed_head(mut t: &Term, n: u32) -> bool {
    while let Some((fun, _)) = spelling::app_of(t) {
        t = fun;
    }
    matches!(t, Term::GlobalTm { var, .. } if var.innermost(n).is_none())
}

/// A Miller pattern `?C(x₁, …, x_k)`: an open slot of this call under the
/// weakened identity, applied to distinct binders the walk entered (indices
/// below `d`). The slot and its arguments' indices, outermost first.
fn miller_spine(u: &U<'_>, pat: &Term, n: u32, d: u32, sols: &[Sol]) -> Option<(usize, Vec<u32>)> {
    let mut args = Vec::new();
    let mut head = pat;
    while let Some((fun, arg)) = spelling::app_of(head) {
        let Term::Var(LocalVar(i)) = &**arg else { return None };
        if *i >= d || args.contains(i) {
            return None;
        }
        args.push(*i);
        head = fun;
    }
    if args.is_empty() {
        return None;
    }
    args.reverse();
    let Term::GlobalTm { var, subst } = head else { return None };
    let slot = var.innermost(n)? as usize;
    (matches!(sols[slot], Sol::Unsolved) && is_embed(subst, u.gamma, d)).then_some((slot, args))
}

/// Do the last `args.len()` arguments of `subj`'s application spine equal
/// `LocalVar(args[0]), …, LocalVar(args[k-1])` in order? Only then can
/// first-order alignment η-contract `?C(x̄) ≟ H(ā, x̄)` to `?C := H(ā)`;
/// when any trailing argument transforms `xᵢ` (e.g. `Not(Q(n))`, `F(n + 1)`),
/// Miller abstraction `?C := λ x̄ => subj` is exact
/// (issues/predicate-lambda-unification.md).
fn eta_spine_args(mut subj: &Term, args: &[u32]) -> bool {
    for &i in args.iter().rev() {
        let Some((fun, arg)) = spelling::app_of(subj) else {
            return false;
        };
        if !matches!(&**arg, Term::Var(LocalVar(v)) if *v == i) {
            return false;
        }
        subj = fun;
    }
    true
}

/// Solve the Miller pattern `?C(x̄) ≟ s` ([`miller_spine`]) by abstraction:
/// `?C := λ ȳ. s[x̄ := ȳ]`, the one solution up to conversion, written only
/// when `s` mentions no other binder the walk entered. The binders are
/// annotated from the slot's declared type ([`U::slot_type`]), which the
/// solution is held to anyway ([`U::admit`]). `true` when the pattern was
/// answered, whether or not the slot took the solution; `false` leaves the
/// pairing to the other rules.
fn miller(u: &U<'_>, slot: usize, args: &[u32], subj: &Term, d: u32, sols: &mut [Sol], memo: &mut UnifyMemo) -> bool {
    let m = u.gamma.entries.len() as u32;
    let k = args.len() as u32;
    // `subj` is scoped in `gamma` and the `d` walked binders; the body is in
    // `gamma` and the λ's `k`. Gamma's entries move up by `k`, the argument
    // binders become the λ's, and every other walked binder is a marker:
    // two different markers giving the same term is the proof it is absent.
    let with = |marker: &Term| {
        let tail = match u.gamma.base {
            CtxBase::Nil => SubstTail::Empty,
            CtxBase::Var(g) => SubstTail::Wk { len: m + k, ctx_var: g },
        };
        let mut terms: Vec<Rc<Term>> = (0..m).map(|j| Term::var_rc(m + k - 1 - j)).collect();
        for p in 0..d {
            let i = d - 1 - p;
            terms.push(match args.iter().position(|&a| a == i) {
                Some(j) => Term::var_rc(k - 1 - j as u32),
                None => Rc::new(marker.clone()),
            });
        }
        subj.apply_local(&LocalSubst { tail, terms })
    };
    let body = with(&Term::Zero);
    if body != with(&Term::Succ(Rc::new(Term::Zero))) {
        return false;
    }
    let body = match u.subject_metas {
        Some((sn, ssols)) => match zonked_tm(&body, sn, ssols) {
            Some(b) => b,
            None => return true,
        },
        None => body,
    };
    let Some(mut ty) = (u.slot_type)(slot, sols) else { return true };
    let mut binders = Vec::with_capacity(args.len());
    for _ in args {
        let Type::Pi { dom_level, cod_level, dom, cod } = &*inductive::decoded(&ty) else { return true };
        binders.push((dom_level.clone(), cod_level.clone(), Rc::clone(dom)));
        let next = (**cod).clone();
        ty = next;
    }
    let solution = binders.into_iter().rev().fold(body, |body, (dom_level, cod_level, dom)| Term::Lam {
        dom_level,
        cod_level,
        dom,
        body: Rc::new(body),
    });
    assign(u, slot, solution, sols, memo);
    true
}

/// A pattern spine headed by a closed constant of Σ, its head unfolded
/// ([`U::unfold_constant`]) and the spine rebuilt over the body: a β-redex
/// the next [`unify_tm`] contracts. `None` for any other head.
fn pattern_unfolded(u: &U<'_>, p: &Term) -> Option<Term> {
    let (head, args) = spelling::app_spine(p);
    let Term::GlobalTm { var, subst } = head else { return None };
    if !var.is_const() || !subst.terms.is_empty() || !matches!(subst.tail, SubstTail::Empty) {
        return None;
    }
    let body = (u.unfold_constant)(head)?;
    Some(args.iter().fold(body, |fun, arg| Term::AppAt { fun: Rc::new(fun), arg: Rc::clone(arg) }))
}

/// Is `t` a meta of this call **applied** to at least one argument —
/// `?M(⌜Nat⌝)`, the type `M(Nat)` of a parameter over a type constructor
/// `M: Type → Type` (issues/higher-kinded-classes.md, piece 1)? Its subject
/// is re-spelled through the declaration's code like a committed head's, so
/// `El(app(?M; ⌜Nat⌝))` meets `El(app(Option#tycode_fn^δ; ⌜Nat⌝))` and the
/// application congruence's aligned-spine rule takes the first-order
/// solution `?M := Option#tycode_fn^δ` (head plus leading type arguments,
/// the last one abstracted — Lean's and Haskell's approximation).
fn flex_applied_head(mut t: &Term, n: u32) -> bool {
    let mut applied = false;
    while let Some((fun, _)) = spelling::app_of(t) {
        applied = true;
        t = fun;
    }
    applied && matches!(t, Term::GlobalTm { var, .. } if var.innermost(n).is_some())
}

/// An applied meta `?M(p̄)` against a rigid application `C(ā)` whose head
/// is a **λ** — [`U::constructor`]'s spelling of a type with no registered
/// code function. The application congruence cannot take this pair, because
/// it contracts a β-redex head before anything else and the λ would vanish
/// into its body; so the first-order rule is applied here directly: `?M`
/// takes `C` with the leading arguments, and the last `|p̄|` arguments pair
/// with the pattern's. Learn-only, like every rule here.
fn flex_spine(u: &U<'_>, pat: &Term, subj: &Term, n: u32, d: u32, sols: &mut [Sol], memo: &mut UnifyMemo) {
    let mut pargs = Vec::new();
    let mut head = pat;
    while let Some((fun, arg)) = spelling::app_of(head) {
        pargs.push(arg);
        head = fun;
    }
    // A longer subject spine is the head-with-leading-arguments guess
    // ([`Guesses`]); an equal one pairs the λ with `?M` as it stands.
    if let Some(slot) = guess_at(head, n, pat, subj, sols)
        && !u.guesses.take(slot)
    {
        memo.skipped_flex = true;
        return;
    }
    let mut sargs = Vec::new();
    let mut prefix = subj;
    for _ in 0..pargs.len() {
        let Some((fun, arg)) = spelling::app_of(prefix) else {
            return;
        };
        sargs.push(arg);
        prefix = fun;
    }
    unify_tm_in(u, head, prefix, n, d, sols, memo);
    for (p, a) in pargs.into_iter().zip(sargs) {
        unify_tm_rc(u, p, a, n, d, sols, memo);
    }
}

/// `?M(p) ≟ D<ā>` at `D`'s declared slot `s`: learn `?M` as the constructor
/// at `s` and pair `p` with `a_s` ([`U::slot_view`]). `subj` is the subject's
/// code spine already strengthened to `gamma` (and, under
/// [`U::subject_metas`], in the committed world), as [`U::subject_tm`] and the
/// re-spelling arm hand it over. `false`, learning nothing, when the pattern
/// is not a meta applied to one argument or `D` declares no slot.
fn slot_pair(u: &U<'_>, pat: &Term, subj: &Term, n: u32, d: u32, sols: &mut [Sol], memo: &mut UnifyMemo) -> bool {
    let Some((pfun, parg)) = spelling::app_of(pat) else { return false };
    if !matches!(&**pfun, Term::GlobalTm { var, .. } if var.innermost(n).is_some()) {
        return false;
    }
    let Some((c, a)) = (u.slot_view)(subj) else { return false };
    let lift = |t: Term| {
        let t = match u.subject_metas {
            Some((m, _)) => t.shift_global(m),
            None => t,
        };
        t.apply_local(&embed(u.gamma, d))
    };
    unify_tm_in(u, pfun, &lift(c), n, d, sols, memo);
    unify_tm_in(u, parg, &lift(a), n, d, sols, memo);
    true
}

/// The head of an application spine (`t` itself when it is no application).
fn spine_head(mut t: &Term) -> &Term {
    while let Some((fun, _)) = spelling::app_of(t) {
        t = fun;
    }
    t
}

/// Is the spine's head a global, the one head δ can unfold?
fn global_head(mut t: &Term) -> bool {
    while let Some((fun, _)) = spelling::app_of(t) {
        t = fun;
    }
    matches!(t, Term::GlobalTm { .. })
}

/// An application whose head is a global: a declaration applied, as an
/// argument's type is before δ has contracted it into its body.
pub(crate) fn global_spine(t: &Term) -> bool {
    spelling::is_app(t) && global_head(t)
}

/// The two components of a pair in either spelling.
fn pair_of(t: &Term) -> Option<(&Term, &Term)> {
    match t {
        Term::Pair { fst, snd, .. } | Term::PairAt { fst, snd, .. } => Some((fst, snd)),
        _ => None,
    }
}

fn pair_of_rc(t: &Term) -> Option<(&Rc<Term>, &Rc<Term>)> {
    match t {
        Term::Pair { fst, snd, .. } | Term::PairAt { fst, snd, .. } => Some((fst, snd)),
        _ => None,
    }
}

/// Which component a projection takes (`true` for `fst`), and its
/// receiver, in either spelling.
/// A local variable, or a chain of projections out of one: a neutral the
/// unifier may η-expand as a pair.
fn local_path(t: &Term) -> bool {
    match t {
        Term::Var(_) => true,
        _ => projection_of(t).is_some_and(|(_, r)| local_path(r)),
    }
}

fn projection_of(t: &Term) -> Option<(bool, &Term)> {
    match t {
        Term::Fst { pair, .. } | Term::FstAt { pair } => Some((true, pair)),
        Term::Snd { pair, .. } | Term::SndAt { pair } => Some((false, pair)),
        _ => None,
    }
}

fn projection_of_rc(t: &Term) -> Option<(bool, &Rc<Term>)> {
    match t {
        Term::Fst { pair, .. } | Term::FstAt { pair } => Some((true, pair)),
        Term::Snd { pair, .. } | Term::SndAt { pair } => Some((false, pair)),
        _ => None,
    }
}

/// Which side an injection takes (`true` for `inl`), and its payload, in
/// either spelling.
fn injection_of_rc(t: &Term) -> Option<(bool, &Rc<Term>)> {
    match t {
        Term::Inl { val, .. } | Term::InlAt { val, .. } => Some((true, val)),
        Term::Inr { val, .. } | Term::InrAt { val, .. } => Some((false, val)),
        _ => None,
    }
}

#[inline]
fn all_solved(n: u32, sols: &[Sol]) -> bool {
    sols[..n as usize].iter().all(|s| s.solved().is_some())
}

#[inline]
fn has_unsolved_ty(dom: &Type, n: u32, sols: &[Sol]) -> bool {
    !all_solved(n, sols) && zonked(dom, n, sols).is_none()
}

#[inline]
fn has_unsolved_tm(t: &Term, n: u32, sols: &[Sol]) -> bool {
    !all_solved(n, sols) && zonked_tm(t, n, sols).is_none()
}

/// A parameter domain with the meta block substituted away — `Some` exactly
/// when every metavariable it mentions is already solved, in which case the
/// result is scoped in the *real* Ψ (a `GlobalSubst` over the `n` metas also
/// renumbers the committed globals back down, as `strengthen_global` records).
///
/// "Mentions no unsolved meta" is decided by substituting **two different**
/// markers for the unsolved ones and comparing: an unsolved occurrence makes
/// the two results differ, and nothing else can. Same device as
/// [`strengthen_tm`] — an exact test that needs no traversal of `Term`/`Type`
/// and so cannot drift out of sync with the syntax.
pub(super) fn zonked(dom: &Type, n: u32, sols: &[Sol]) -> Option<Type> {
    let with = |marker: Term| {
        let entries = (0..n)
            .map(|k| {
                GlobalEntry::Tm(match sols[(n - 1 - k) as usize].solved() {
                    Some(t) => Rc::clone(t),
                    // `Unsolved` and `Withheld` alike: a withheld slot must
                    // keep *blocking* — a deferred argument's occurrences in a
                    // dependent domain are exactly what its retry waits on.
                    None => Rc::new(marker.clone()),
                })
            })
            .collect();
        dom.apply_global(&GlobalSubst { entries })
    };
    let a = with(Term::Zero);
    if all_solved(n, sols) {
        return Some(a);
    }
    (a == with(Term::Succ(Rc::new(Term::Zero)))).then_some(a)
}

/// Substitute known solutions while keeping unresolved slots in their
/// original scratch world. This exposes a solved domain's structure to a
/// partial-subject harvest without disguising its remaining blockers.
pub(super) fn partially_zonked(dom: &Type, n: u32, sols: &[Sol], gamma: &LocalCtx) -> Type {
    let entries = (0..n).rev().map(|slot| GlobalEntry::Tm(Rc::new(
        match sols[slot as usize].solved() {
            Some(t) => t.shift_global(n),
            None => Term::GlobalTm { var: heather_kernel::term::GlobalVar::index(slot), subst: LocalSubst::id(gamma) },
        }
    ))).collect();
    // The substitution consumes n slots, so first weaken the identity region
    // by n. Its payloads already live in the retained scratch world.
    dom.shift_global_above(n, n).apply_global(&GlobalSubst { entries })
}

/// [`partially_zonked`] for a term: solved slots substituted, unsolved ones
/// kept in the scratch world.
fn partially_zonked_tm(t: &Term, n: u32, sols: &[Sol], gamma: &LocalCtx) -> Term {
    let entries = (0..n).rev().map(|slot| GlobalEntry::Tm(Rc::new(
        match sols[slot as usize].solved() {
            Some(t) => t.shift_global(n),
            None => Term::GlobalTm { var: heather_kernel::term::GlobalVar::index(slot), subst: LocalSubst::id(gamma) },
        }
    ))).collect();
    t.shift_global_above(n, n).apply_global(&GlobalSubst { entries })
}

/// [`zonked`] for a *term* — same two-marker test, same guarantee: `Some`
/// exactly when every metavariable the term mentions is already solved, in
/// which case the result is scoped in the committed Ψ. Used by the congruence
/// rule, whose witnesses are compared with `==` and so must be real terms.
pub(crate) fn zonked_tm(t: &Term, n: u32, sols: &[Sol]) -> Option<Term> {
    let with = |marker: Term| {
        let entries = (0..n)
            .map(|k| {
                GlobalEntry::Tm(match sols[(n - 1 - k) as usize].solved() {
                    Some(t) => Rc::clone(t),
                    None => Rc::new(marker.clone()),
                })
            })
            .collect();
        t.apply_global(&GlobalSubst { entries })
    };
    let a = with(Term::Zero);
    if all_solved(n, sols) {
        return Some(a);
    }
    (a == with(Term::Succ(Rc::new(Term::Zero)))).then_some(a)
}

/// The substitution that drops the innermost `d` binders off `gamma`,
/// sending each to a marker. Used only by [`strengthen_ty`]/[`strengthen_tm`].
///
/// `terms` is indexed outermost-first over the *source* context `Γ, d`
/// (length `m + d`), so entry `k` is the image of `Var(m + d - 1 - k)`: the
/// first `m` are `Γ`'s own variables lowered by `d`, and the last `d` are the
/// binders being dropped.
fn drop_binders(gamma: &LocalCtx, d: u32) -> LocalSubst {
    let m = gamma.entries.len() as u32;
    let tail = match gamma.base {
        CtxBase::Nil => SubstTail::Empty,
        CtxBase::Var(g) => SubstTail::Wk { len: m, ctx_var: g },
    };
    let terms = (0..m)
        .map(|k| Term::var_rc(m - 1 - k))
        .chain((0..d).map(|_| Rc::new(Term::Zero)))
        .collect();
    LocalSubst { tail, terms }
}

/// Is `t`, scoped in `Γ` plus `d` further binders, in fact scoped in `Γ`
/// alone — and if so, what is it there?
///
/// Drop the `d` binders to a marker, then shift back by `d` and compare. A
/// term that never mentioned them is restored exactly; one that did keeps a
/// marker where a variable was, and the comparison fails. That is the whole
/// test: no new traversal of `Term`/`Type` is needed, and it cannot drift out
/// of sync with the syntax the way a hand-written occurrence check would.
pub(crate) fn strengthen_tm(gamma: &LocalCtx, t: &Term, d: u32) -> Option<Term> {
    if d == 0 {
        return Some(t.clone());
    }
    let s = t.apply_local(&drop_binders(gamma, d));
    (s.shift_local(d) == *t).then_some(s)
}

/// Does `t`, scoped in a closed context of `m` binders, mention the binder at
/// de Bruijn index `d`?
///
/// The same trick [`strengthen_tm`] uses, narrowed to **one** binder: map
/// index `d` to a marker and every other index to itself, and ask whether the
/// term changed. Precise where `strengthen_ty` is conservative (that one drops
/// a whole *suffix* of binders, so it cannot tell "mentions `f`" from
/// "mentions `a`"), and still no new traversal of the syntax.
///
/// `Term::Zero` is a sound marker: the only position it can land in is one
/// that held `Var(d)`, so the substituted term equals the original exactly
/// when `d` never occurred.
pub(crate) fn mentions_binder(t: &Type, m: u32, d: u32) -> bool {
    let tail = SubstTail::Empty;
    let terms = (0..m)
        .map(|k| {
            let idx = m - 1 - k;
            if idx == d {
                Rc::new(Term::Zero)
            } else {
                Term::var_rc(idx)
            }
        })
        .collect();
    t.apply_local(&LocalSubst { tail, terms }) != *t
}

/// [`strengthen_tm`] at the type level.
pub(crate) fn strengthen_ty(gamma: &LocalCtx, t: &Type, d: u32) -> Option<Type> {
    if d == 0 {
        return Some(t.clone());
    }
    let s = t.apply_local(&drop_binders(gamma, d));
    (s.shift_local(d) == *t).then_some(s)
}

/// Zero-allocation check for `*subst == embed(gamma, extra)`.
#[inline]
fn is_embed(subst: &LocalSubst, gamma: &LocalCtx, extra: u32) -> bool {
    let m = gamma.entries.len() as u32;
    let tail_ok = match (gamma.base, subst.tail) {
        (CtxBase::Nil, SubstTail::Empty) => true,
        (CtxBase::Var(g), SubstTail::Wk { len, ctx_var }) => len == m + extra && ctx_var == g,
        _ => false,
    };
    if !tail_ok || subst.terms.len() != m as usize {
        return false;
    }
    for (j, t) in subst.terms.iter().enumerate() {
        if !matches!(&**t, Term::Var(LocalVar(i)) if *i == m + extra - 1 - j as u32) {
            return false;
        }
    }
    true
}

/// The identity substitution of `gamma`, weakened so its source is `gamma`
/// extended by `extra` fresh entries: maps a term scoped in `gamma, z` (once
/// `extended`) into `gamma` plus the extra binders.
pub(crate) fn embed(gamma: &LocalCtx, extra: u32) -> LocalSubst {
    let m = gamma.entries.len() as u32;
    let tail = match gamma.base {
        CtxBase::Nil => SubstTail::Empty,
        CtxBase::Var(g) => SubstTail::Wk {
            len: m + extra,
            ctx_var: g,
        },
    };
    let terms = (0..m)
        .map(|j| Term::var_rc(m + extra - 1 - j))
        .collect();
    LocalSubst { tail, terms }
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_kernel::term::GlobalVar;

    fn meta(gamma: &LocalCtx) -> Type {
        Type::El {
            level: Level::Zero,
            tm: Rc::new(Term::GlobalTm {
                var: GlobalVar::index(0),
                subst: embed(gamma, 0),
            }),
        }
    }

    #[test]
    fn el_meta_learns_the_subjects_code_without_an_elaborator() {
        let gamma = LocalCtx::nil();
        let mut solutions = [Sol::Unsolved];
        unify_ty(&U::syntactic(&gamma), &meta(&gamma), &Type::Nat, 1, 0, &mut solutions);

        assert!(matches!(
            &solutions[0],
            Sol::Solved(term) if **term == Term::TmNat
        ));
    }

    fn app(fun: Term, dom: Type, arg: Term) -> Term {
        Term::App {
            fun: Rc::new(fun),
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(dom),
            cod: Rc::new(Type::Nat),
            arg: Rc::new(arg),
        }
    }

    #[test]
    fn flex_spines_specialize_types_but_do_not_guess_value_prefixes() {
        let gamma = LocalCtx::nil();
        let global = Term::GlobalTm {
            // Zero is a committed declaration in the subject, not meta 0.
            var: GlobalVar::index(0),
            subst: embed(&gamma, 0),
        };
        let Type::El { tm, .. } = meta(&gamma) else {
            unreachable!()
        };
        let pat = app((*tm).clone(), Type::Nat, Term::Zero);
        let specialized = app(global.clone(), Type::Ty(Level::Zero), Term::TmNat);
        let subject = app(specialized.clone(), Type::Nat, Term::Zero);
        let mut solutions = [Sol::Unsolved];
        unify_tm(&U::syntactic(&gamma), &pat, &subject, 1, 0, &mut solutions);
        assert!(matches!(&solutions[0], Sol::Solved(t) if **t == specialized));

        let value_prefix = app(global, Type::Nat, Term::Zero);
        let subject = app(value_prefix, Type::Nat, Term::Zero);
        let mut solutions = [Sol::Unsolved];
        unify_tm(&U::syntactic(&gamma), &pat, &subject, 1, 0, &mut solutions);
        assert!(matches!(solutions[0], Sol::Unsolved));

        let mut withheld = [Sol::Withheld];
        unify_tm(&U::syntactic(&gamma), &pat, &subject, 1, 0, &mut withheld);
        assert!(matches!(withheld[0], Sol::Withheld));
    }

    #[test]
    fn a_guess_waits_while_postponed_and_is_recorded_when_taken() {
        let gamma = LocalCtx::nil();
        let global = Term::GlobalTm { var: GlobalVar::index(0), subst: embed(&gamma, 0) };
        let Type::El { tm, .. } = meta(&gamma) else {
            unreachable!()
        };
        // `?0(0)` against `g<Nat>(0)`: the type prefix `g<Nat>` is a guess.
        let pat = app((*tm).clone(), Type::Nat, Term::Zero);
        let specialized = app(global.clone(), Type::Ty(Level::Zero), Term::TmNat);
        let subject = app(specialized.clone(), Type::Nat, Term::Zero);
        let postponed = Cell::new(false);
        let u = U { guesses: Guesses::Postpone(&postponed), ..U::syntactic(&gamma) };
        let mut solutions = [Sol::Unsolved];
        unify_tm(&u, &pat, &subject, 1, 0, &mut solutions);
        assert!(matches!(solutions[0], Sol::Unsolved));
        assert!(postponed.get());

        let guessed = RefCell::new(Vec::new());
        let u = U { guesses: Guesses::Record(&guessed), ..U::syntactic(&gamma) };
        unify_tm(&u, &pat, &subject, 1, 0, &mut solutions);
        assert!(matches!(&solutions[0], Sol::Solved(t) if **t == specialized));
        assert_eq!(*guessed.borrow(), vec![0]);

        // `?0(0)` against `g(0)`: the equal-length alignment is decided, and
        // runs while guesses wait.
        let subject = app(global.clone(), Type::Nat, Term::Zero);
        let postponed = Cell::new(false);
        let u = U { guesses: Guesses::Postpone(&postponed), ..U::syntactic(&gamma) };
        let mut solutions = [Sol::Unsolved];
        unify_tm(&u, &pat, &subject, 1, 0, &mut solutions);
        assert!(matches!(&solutions[0], Sol::Solved(t) if **t == global));
        assert!(!postponed.get());
    }

    #[test]
    fn a_clash_is_two_canonical_forms_on_an_injective_path() {
        let gamma = LocalCtx::nil();
        let clashes = |pat: &Term, subj: &Term| {
            let c = Clash::default();
            let u = U { clash: Some(&c), ..U::syntactic(&gamma) };
            unify_tm(&u, pat, subj, 1, 0, &mut [Sol::Unsolved]);
            c.seen()
        };
        let Type::El { tm: hole, .. } = meta(&gamma) else {
            unreachable!()
        };
        let one = Term::Succ(Rc::new(Term::Zero));
        // `Succ(?0)` against `0`, and two numerals: no solution meets them.
        assert!(clashes(&Term::Succ(Rc::clone(&hole)), &Term::Zero));
        assert!(clashes(&Term::NatLit(2u64.into()), &Term::NatLit(3u64.into())));
        // `Succ(?0)` against `1` meets at `?0 := 0`.
        assert!(!clashes(&Term::Succ(Rc::clone(&hole)), &one));
        // Below an application's arguments a difference decides nothing:
        // `g(0)` and `g(1)` may be equal.
        let g = Term::GlobalTm { var: GlobalVar::index(1), subst: embed(&gamma, 0) };
        let g_at = |a: Term| app(g.clone(), Type::Nat, a);
        assert!(!clashes(&g_at(Term::Zero), &g_at(one.clone())));
        // Two type formers of different kinds.
        let c = Clash::default();
        let u = U { clash: Some(&c), ..U::syntactic(&gamma) };
        unify_ty(&u, &Type::Nat, &Type::Ty(Level::Zero), 0, 0, &mut []);
        assert!(c.seen());
    }

    #[test]
    fn rigid_spines_of_different_lengths_pair_no_arguments() {
        let gamma = LocalCtx::nil();
        // Pattern global 1 is the subject's committed global 0 (`n = 1`).
        let committed = |i| Term::GlobalTm { var: GlobalVar::index(i), subst: embed(&gamma, 0) };
        let Type::El { tm: hole, .. } = meta(&gamma) else {
            unreachable!()
        };
        // `F(?0, 0)` against `F(1, 0)`: one application, so `?0 := 1`.
        let pat = app(app(committed(1), Type::Nat, (*hole).clone()), Type::Nat, Term::Zero);
        let one = Term::Succ(Rc::new(Term::Zero));
        let same = app(app(committed(0), Type::Nat, one.clone()), Type::Nat, Term::Zero);
        let mut solutions = [Sol::Unsolved];
        unify_tm(&U::syntactic(&gamma), &pat, &same, 1, 0, &mut solutions);
        assert!(matches!(&solutions[0], Sol::Solved(t) if **t == one));
        // `F(?0, 0)` against `F(Nat, 1, 0)`: aligned from the right the hole
        // would meet `1`, which is not its argument
        // (issues/constrained-predicate-expected-type.md).
        let longer = app(
            app(app(committed(0), Type::Ty(Level::Zero), Term::TmNat), Type::Nat, one),
            Type::Nat,
            Term::Zero,
        );
        let mut solutions = [Sol::Unsolved];
        unify_tm(&U::syntactic(&gamma), &pat, &longer, 1, 0, &mut solutions);
        assert!(matches!(solutions[0], Sol::Unsolved));
    }

    #[test]
    fn a_withheld_solution_keeps_a_domain_blocked() {
        let gamma = LocalCtx::nil();
        assert!(zonked(&meta(&gamma), 1, &[Sol::Withheld]).is_none());
    }

    #[test]
    fn partial_subjects_learn_only_committed_solutions() {
        let gamma = LocalCtx::nil();
        for blocked in [Sol::Unsolved, Sol::Withheld] {
            let outer = [blocked];
            let mut u = U::syntactic(&gamma);
            u.subject_metas = Some((1, &outer));
            let mut inner = [Sol::Unsolved];
            unify_ty(&u, &meta(&gamma), &meta(&gamma), 1, 0, &mut inner);
            assert!(matches!(inner[0], Sol::Unsolved), "the two slot-zero occurrences belong to different calls");
        }
        // A solved outer slot contains a committed global at index zero.
        // Partial substitution must keep it distinct from unsolved slot zero.
        let code = Term::GlobalTm { var: GlobalVar::index(0), subst: embed(&gamma, 0) };
        let outer = [Sol::Solved(Rc::new(code.clone()))];
        let subject = partially_zonked(&meta(&gamma), 1, &outer, &gamma);
        let Type::El { tm, .. } = &subject else { unreachable!() };
        assert!(matches!(&**tm, Term::GlobalTm { var, .. } if *var == GlobalVar::index(1)));
        let mut u = U::syntactic(&gamma);
        u.subject_metas = Some((1, &outer));
        let mut inner = [Sol::Unsolved];
        unify_ty(&u, &meta(&gamma), &subject, 1, 0, &mut inner);
        assert!(matches!(&inner[0], Sol::Solved(t) if **t == code));

        let dependent = Type::Vec {
            level: Level::Zero, elem: Rc::new(Type::Nat), len: Rc::new(Term::Var(LocalVar(0))),
        };
        let pattern = meta(&gamma).apply_local(&embed(&gamma, 1));
        let mut inner = [Sol::Unsolved];
        unify_ty(&u, &pattern, &dependent, 1, 1, &mut inner);
        assert!(matches!(inner[0], Sol::Unsolved), "a solution cannot capture a callback binder");
    }
}
