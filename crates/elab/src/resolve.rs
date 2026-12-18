//! Instance resolution and `:= infer` (`docs/language/classes/traits-layer2-design.md`).
//!
//! One entry point — [`Elaborator::resolve_goal`], `(goal, scope) → term` —
//! consulted from `apply_implicit`'s retry loop for every **solver
//! parameter**. Three sources, in the record's ascending-scope order (§3):
//! the canonical derived table, the local scope innermost-first, then the
//! layer-1 instance registry by backchaining.
//!
//! One consumer reads an answer rather than taking it: a dispatched
//! projection, which asked for a dictionary only to take one field out of it.
//! [`Resolution::resolve_goal_from`] tells it where an **upcast** answer came
//! from, and `docs/language/classes/traits-named-upcast-design.md` is why that matters.
//!
//! Nothing here is trusted. Every proposal, from every source, is handed to
//! the kernel at the goal type before it is returned (§4.4) — which is what
//! makes selection-by-trial (§3.1) a *function* of the goal rather than a
//! guess, and what keeps a wrong candidate from surfacing pages later as a
//! declaration-gate rejection.

use heather_kernel::rc::Rc;

use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::term::{GlobalBinding, GlobalVar, LocalCtx, LocalSubst, SubstTail, Term, Type};
use heather_kernel::typing;
use heather_syntax::{Expr, ExprKind, Span, TyKind};

use crate::oracle::Unfold;
use crate::{Cx, ElabError, Elaborator, oracle, stats};
use crate::gendefs::GeneratedDefs;
use crate::app_unify::AppUnify;
use crate::name_lookup::NameLookup;
use crate::module_delta::DeltasMut;

/// How deep backchaining may go before it refuses. Declaration-time
/// structural decrease (design §6) is what makes this unreachable; the cap is
/// the belt, not the braces — a registry assembled by a *failing* decrease
/// check (a class whose instances were declared before this round) must still
/// terminate.
const MAX_DEPTH: usize = 32;

/// The reduction allowance for a derived-table lookup
/// ([`Resolution::derived_hit`]) and for the pending queue's duplicate check.
/// The table is keyed by conversion, and a conversion that has to reduce two
/// closed goals' operands to find them *unequal* can cost a proof's whole
/// budget (`issues/type-level-reduction-over-computed-operands.md`); the
/// table is an optimization, so its lookup is bounded and an inconclusive
/// comparison is a miss, which costs the registry route and a second mint,
/// never correctness.
const DERIVED_LOOKUP_FUEL: u64 = 1 << 12;

/// The reduction allowance for the **computation** source at a proposition
/// goal (docs/library/positivity-evidence-design.md §6 A): `trivial` is proposed only
/// when the goal reduces to `True` within this much work. A goal whose
/// operands are large closed computations is not worth proving this way, and
/// an inconclusive check is a miss that falls through to the rules.
const COMPUTE_FUEL: u64 = 1 << 12;


/// One record of a resolution search — the trace is a flat list of these, not
/// a prose paragraph (design §7, `issues/ai-facing-tooling.md` §7). `key` is
/// drawn from a closed vocabulary so a consumer can read the trace as data;
/// `depth` is the subgoal nesting.
#[derive(Clone, Debug)]
pub struct TraceLine {
    pub depth: usize,
    pub key: &'static str,
    pub value: String,
}

/// Whether `t` is an elimination spine rooted at a bare local variable `Var(_)`:
/// in DeLaM, local binders carry no definitions, so `El(t)` evaluates to a
/// stuck `VNeTy::El` neutral and can never convert to a canonical type former.
fn is_local_neutral(mut t: &Term) -> bool {
    loop {
        match t {
            Term::Var(_) => return true,
            Term::App { fun, .. }
            | Term::AppAt { fun, .. }
            | Term::UApp { fun, .. }
            | Term::CtxApp { fun, .. }
            | Term::TyApp { fun, .. } => t = fun,
            Term::Fst { pair, .. }
            | Term::Snd { pair, .. }
            | Term::FstAt { pair }
            | Term::SndAt { pair } => t = pair,
            _ => return false,
        }
    }
}

/// Rigid head discriminant of a canonical type code (`Term::Tm*`) that decodes
/// under `Type::El` directly to the matching canonical `Type` head. Invariant
/// under arbitrary local substitution (so safe to read under peeled `Lam`s).
fn canonical_code_head(t: &Term) -> Option<u8> {
    Some(match t {
        Term::TmNat => 1,
        Term::TmTy(_) => 2,
        Term::TmPi { .. } => 3,
        Term::TmId { .. } => 5,
        Term::TmSEq { .. } => 6,
        Term::TmSEmpty { .. } => 7,
        Term::TmSquash { .. } => 8,
        Term::TmSigma { .. } => 9,
        Term::TmUnit { .. } => 10,
        Term::TmEmpty { .. } => 11,
        Term::TmSum { .. } => 12,
        Term::TmW { .. } => 13,
        Term::TmWf { .. } => 14,
        Term::TmIWf { .. } => 15,
        Term::TmM { .. } => 16,
        _ => return None,
    })
}

/// Rigid head discriminant of a WHNF-canonical type former (or a stuck `El`
/// neutral rooted at a local variable); `None` for types that may reduce. Two
/// types with distinct `Some` heads are never convertible.
fn rigid_type_head(t: &Type) -> Option<u8> {
    Some(match t {
        Type::Nat => 1,
        Type::Ty(_) => 2,
        Type::Pi { .. } => 3,
        Type::UPi { .. } => 4,
        Type::Id { .. } => 5,
        Type::SEq { .. } => 6,
        Type::SEmpty { .. } => 7,
        Type::Squash { .. } => 8,
        Type::Sigma { .. } => 9,
        Type::Unit { .. } => 10,
        Type::Empty { .. } => 11,
        Type::Sum { .. } => 12,
        Type::W { .. } => 13,
        Type::Wf { .. } => 14,
        Type::IWf { .. } => 15,
        Type::M { .. } => 16,
        Type::CtxPi { .. } => 17,
        Type::TyPi { .. } => 18,
        Type::CodeTy { .. } => 19,
        Type::CodeTm { .. } => 20,
        Type::El { tm, .. } => {
            return canonical_code_head(tm).or_else(|| is_local_neutral(tm).then_some(21));
        }
        Type::GlobalTy { .. }
        | Type::Vec { .. }
        | Type::Fin { .. }
        | Type::DVec { .. } => return None,
    })
}

/// Two goals whose carrier heads are both known and differ are not compared
/// by conversion in the derived table (see [`DerivedInst::head`]).
fn heads_may_agree(a: Option<&str>, b: Option<&str>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a == b,
        _ => true,
    }
}

/// The head an **open** derivation is filed under ([`Resolution::record_open`]):
/// this prefix and the goal class's key. A lookup compares only the entries
/// of its own class, and the closed table's lookups none of them.
const OPEN_HEAD: &str = "#open:";

pub(crate) fn is_open_head(head: Option<&str>) -> bool {
    head.is_some_and(|h| h.starts_with(OPEN_HEAD))
}

/// `t`, read out of the goal world into the committed Ψ: its committed
/// globals renumbered down past the `pad` goals, or `None` if it mentions a
/// goal (the test [`Resolution::record_joined`] makes of a type).
fn below_goals_ty(t: &Type, pad: u32) -> Option<Type> {
    if pad == 0 {
        return Some(t.clone());
    }
    let down = t.apply_global(&goal_markers(pad));
    (down.shift_global(pad) == *t).then_some(down)
}

/// [`below_goals_ty`] for a term.
fn below_goals_tm(t: &Term, pad: u32) -> Option<Term> {
    if pad == 0 {
        return Some(t.clone());
    }
    let down = t.apply_global(&goal_markers(pad));
    (down.shift_global(pad) == *t).then_some(down)
}

fn goal_markers(pad: u32) -> heather_kernel::subst::GlobalSubst {
    heather_kernel::subst::GlobalSubst {
        entries: (0..pad).map(|_| heather_kernel::subst::GlobalEntry::Tm(Rc::new(Term::Zero))).collect(),
    }
}

/// The binders an open derivation's type abstracts, outermost first, and
/// what is left under them.
fn open_telescope(ty: &Type) -> (Vec<&Rc<Type>>, &Type) {
    let mut doms = Vec::new();
    let mut cur = ty;
    while let Type::Pi { dom, cod, .. } = cur {
        doms.push(dom);
        cur = cod;
    }
    (doms, cur)
}

fn line(depth: usize, key: &'static str, value: impl Into<String>) -> TraceLine {
    TraceLine {
        depth,
        key,
        value: value.into(),
    }
}

/// Render a trace as one `key: value` line per record, indented by depth.
pub(crate) fn render_trace(trace: &[TraceLine]) -> String {
    trace
        .iter()
        .map(|l| format!("\n  {}{}: {}", "  ".repeat(l.depth), l.key, l.value))
        .collect()
}

/// A minted canonical derived instance (design §8): a real Ψ global standing
/// for one derivation, so the second use site references it instead of
/// deriving a second copy.
#[derive(Clone)]
pub(crate) struct DerivedInst {
    /// Machine name, unwritable by construction. Deterministic within one
    /// elaboration; see design §9.2 for what that is *not*.
    pub name: String,
    /// Absolute Ψ index, using the same convention as the name registry's
    /// global metadata.
    pub abs: u32,
    /// The goal this value was derived for — the table's key, compared up to
    /// conversion.
    pub ty: Type,
    pub level: Level,
    /// The goal carrier's head the search was ordered by, when it was read
    /// ([`Classes::solver_carrier_head`](crate::traits::Classes::solver_carrier_head)). A lookup at a goal with a
    /// *different* known head skips the conversion: two goals at different
    /// heads can still convert, but deciding that means unfolding both, which
    /// over computed operands is the cost the head order exists to avoid
    /// (docs/tactics/reflection-through-decide-instances-design.md §3); a miss here
    /// costs the registry route, never correctness.
    pub head: Option<String>,
}

/// One `positivity` run's memory (docs/library/positivity-evidence-design.md §10):
/// the subgoals omega was already stuck on. Every subgoal of one run is
/// elaborated in the caller's context, since rules bind nothing, so a goal is
/// compared by syntax.
#[derive(Clone, Default)]
pub(crate) struct PositivityRun {
    stuck: Vec<Type>,
}

/// Everything a rejected proposition candidate may have left behind, so it
/// can be undone: its dependency edges, its checking notes, and (an `omega`
/// inside `positivity`) its named atom lists, warnings and Omega reports.
pub(crate) struct SearchMark {
    dependencies: usize,
    notes: usize,
    goals: usize,
    warnings: usize,
    omega_reports: usize,
    omega_failures: usize,
    import_usage: usize,
}

impl SearchMark {
    pub(crate) fn of(e: &Elaborator) -> Self {
        SearchMark {
            dependencies: e.attempt.direct_dependencies.borrow().mark(),
            notes: e.attempt.check_notes.borrow().len(),
            goals: e.attempt.goal_arena.mark(),
            warnings: e.pass.warnings.borrow().len(),
            omega_reports: e.pass.omega_reports.borrow().len(),
            omega_failures: e.pass.omega_failure_reports.borrow().len(),
            import_usage: e.pass.import_usage.borrow().len(),
        }
    }

    pub(crate) fn rollback(self, e: &Elaborator) {
        e.attempt.direct_dependencies.borrow_mut().rollback(self.dependencies);
        e.attempt.check_notes.borrow_mut().truncate(self.notes);
        e.attempt.goal_arena.rollback(self.goals);
        e.pass.warnings.borrow_mut().truncate(self.warnings);
        e.pass.omega_reports.borrow_mut().truncate(self.omega_reports);
        e.pass.omega_failure_reports.borrow_mut().truncate(self.omega_failures);
        e.pass.import_usage.borrow_mut().truncate(self.import_usage);
    }
}

/// Instance resolution's part of the elaborator.
pub(crate) struct Resolution<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for Resolution<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl Resolution<'_> {
    /// The surface shape an `evidence theorem` must have before it is
    /// elaborated (docs/library/positivity-evidence-design.md §6 A). A rule is applied
    /// by search, so search has to be able to fill every parameter: a `{…}`
    /// value is solved by unifying the conclusion with the goal, and a
    /// premise is `:= infer`, resolved by the same search.
    pub(crate) fn evidence_shape(&self, decl: &heather_syntax::Decl) -> crate::R<()> {
        if decl.kind != heather_syntax::DeclKind::Theorem || decl.decreases.is_some() {
            return Err(ElabError::Elab {
                msg: "`evidence` marks a `theorem`: a rule is a proof `:= infer` applies, \
                      and only a theorem is one"
                    .into(),
                span: decl.span,
            });
        }
        if let Some(p) = decl.params.iter().find(|p| !p.implicit && p.solver.is_none()) {
            return Err(ElabError::Elab {
                msg: format!(
                    "`{}` is an explicit parameter, but an evidence rule is applied by \
                     search, which has no argument to give it: write it `{{{}: …}}` if \
                     the conclusion determines it, or `{}: … := infer` if it is a premise \
                     (docs/library/positivity-evidence-design.md §6 A)",
                    p.name, p.name, p.name
                ),
                span: p.span,
            });
        }
        Ok(())
    }
}

/// Instance resolution's part of the elaborator that writes: registering evidence.
pub(crate) struct ResolutionMut<'e>(pub(crate) &'e mut Elaborator);

impl std::ops::Deref for ResolutionMut<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl std::ops::DerefMut for ResolutionMut<'_> {
    fn deref_mut(&mut self) -> &mut Elaborator {
        self.0
    }
}

impl ResolutionMut<'_> {
    /// Register a checked `evidence theorem`: key it by its conclusion's
    /// relation and check that backchaining through it terminates.
    ///
    /// Termination is Paterson's condition, the one instances obey
    /// (docs/language/classes/traits-layer2-design.md §6), read on the checked statement: each
    /// `:= infer` premise is strictly smaller than the conclusion and mentions
    /// no binder more often. Every step of a search through rules then
    /// shrinks the goal, so no rule can loop, alone or with others.
    pub(crate) fn register_evidence(&mut self, decl: &heather_syntax::Decl) -> crate::R<()> {
        let refuse = |msg: String| Err(ElabError::Elab { msg, span: decl.span });
        let Some(key) = self.key_of(&decl.name) else {
            return refuse(format!("`{}` is not a declared global", decl.name));
        };
        let Some(info) = self.names.global(&key) else {
            return refuse(format!("`{}` is not a declared global", decl.name));
        };
        let abs = info.abs as usize;
        let params = Rc::clone(&info.params);
        let Some(GlobalBinding::Tm { ty, .. }) = self.psi.bindings.get(abs) else {
            return refuse(format!("`{}` is not a term declaration", decl.name));
        };
        let ty = Rc::clone(ty);
        // Peel the telescope, keeping each premise's domain and the number of
        // binders above it.
        let mut premises = Vec::new();
        let mut binders = 0u32;
        let mut cur: &Type = &ty;
        while let Type::Pi { dom, cod, .. } = cur {
            if params.get(binders as usize).is_some_and(|p| p.solver.is_some()) {
                premises.push((binders, Rc::clone(dom)));
            }
            binders += 1;
            cur = cod;
        }
        let conclusion = cur;
        let name_of = |v: GlobalVar| {
            v.position(abs)
                .and_then(|g| self.names.global_name_at(g as u32).map(str::to_string))
        };
        let conclusion_here = conclusion.shift_global(1);
        let Some((relation, heads)) = proposition_key(conclusion, &name_of).or_else(|| {
            let unspelled = self.unspell_here(&conclusion_here);
            let target = unspelled.as_ref().unwrap_or(&conclusion_here);
            self.tag_of(target)
                .map(|ind| (crate::names::qkey(&ind.scope.module, &ind.name), Vec::new()))
        }) else {
            return refuse(format!(
                "the conclusion of `{}` is not a relation applied to arguments \
                 (`0 < a * b`), so no goal could select it as an evidence rule",
                decl.name
            ));
        };
        let concl = Measure::of(conclusion, binders);
        for (at, dom) in &premises {
            // A dictionary premise (a rule stated in a section over a class,
            // `<A: OrderedField(…)>`) is a class goal: the instance registry
            // answers it, under the instances' own decrease check, and no
            // evidence rule is about a class, so it cannot lead back into
            // this rule set (docs/library/division-design.md §6).
            let written_class = params
                .get(*at as usize)
                .and_then(|p| p.solver.as_deref())
                .and_then(written_head)
                .is_some_and(|name| self.key_of(name).is_some_and(|k| self.traits.has_class(&k)));
            if written_class
                || self.tag_of(dom).is_some_and(|ind| {
                    self.traits.has_class(&crate::names::qkey(&ind.scope.module, &ind.name))
                })
            {
                continue;
            }
            let premise = Measure::of(dom, *at);
            if !premise.smaller_than(&concl) {
                let name = params.get(*at as usize).map_or("?", |p| p.name.as_str());
                return refuse(format!(
                    "the premise `{name}` of evidence rule `{}` is not smaller than its \
                     conclusion, so a search through it might not terminate: each premise \
                     must have fewer symbols than the conclusion and mention no variable \
                     more often (docs/language/classes/traits-layer2-design.md §6)",
                    decl.name
                ));
            }
        }
        if self.traits.has_evidence(&key) {
            return refuse(format!("`{}` is already an evidence rule", decl.name));
        }
        DeltasMut(self).semantic_commit_evidence(crate::traits::EvidenceRule { global: key, relation, heads });
        Ok(())
    }
}

impl Elaborator {
    /// Resolve one goal, or explain in `tr` why not.
    ///
    /// `display` is what the diagnostic calls the goal (the parameter's
    /// written type). It is a display and never a key.
    ///
    /// `prefer` is the goal carrier's head key when the caller could read it
    /// off the solver parameter's written type ([`Classes::solver_carrier_head`](crate::traits::Classes::solver_carrier_head));
    /// it orders the registry's candidates and decides nothing.
    pub(crate) fn resolve_goal(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        display: &str,
        prefer: Option<&str>,
        span: Span,
        tr: &mut Vec<TraceLine>,
    ) -> Option<Term> {
        Resolution(self).resolve_goal_from(cx, goal, lvl, display, prefer, span, tr, &mut None)
    }
}

impl Resolution<'_> {
    /// [`Elaborator::resolve_goal`], reporting **where an upcast came from**.
    ///
    /// When step 1b answers, `up` receives the *child* dictionary and its class
    /// type — the two things a consumer needs to read the answer as a
    /// projection instead of as a value
    /// (`docs/language/classes/traits-named-upcast-design.md` §2). Nothing else about the search
    /// changes, and the upcast proposal itself is still built and still gated:
    /// this reports a provenance, it does not open a second route.
    ///
    /// Only the two **dispatch** sites call this. Every other consumer wants a
    /// dictionary value and takes the plain entry point, whose `&mut None`
    /// makes the whole mechanism inert — including the recursive one, since
    /// backchaining recurses through `elab_check` into [`Elaborator::resolve_goal`]
    /// and so can never leak a nested search's provenance into an outer one.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn resolve_goal_from(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        display: &str,
        prefer: Option<&str>,
        span: Span,
        tr: &mut Vec<TraceLine>,
        up: &mut Option<(Term, Type)>,
    ) -> Option<Term> {
        // Trait/instance resolution's own phase column
        // (`docs/infrastructure/instrumentation-design.md` §5). Backchaining recurses through
        // here; the registry's exclusive rule charges each nesting level only
        // its own share, so the column is search time and not search time
        // times depth.
        crate::stats::count(crate::stats::Counter::ResolveGoals);
        let _phase = crate::stats::guard(crate::stats::Timer::Resolve);
        // The goal in the **inline** spelling: it may arrive off a respelled
        // binder type or statement, where a parameterized class instantiation
        // is `El (app(C#tycode_fn^δ; ā))`, and every structural read below —
        // starting with the class lookup — is written against the lowering
        // (`docs/inductives/per-instantiation-type-codes-design.md` §4.2, amended
        // 2026-09-10; `docs/inductives/wf-shape-code-design.md` §4). One head unspell at
        // the entry, so the whole search sees one spelling.
        let spelled = goal;
        let inline = self.unspell_here(goal);
        let goal = inline.as_ref().unwrap_or(goal);
        let depth = self.scope.resolve_depth.get();
        tr.push(line(depth, "goal", display.to_string()));
        if depth >= MAX_DEPTH {
            tr.push(line(
                depth,
                "depth",
                format!("gave up at {MAX_DEPTH} nested subgoals"),
            ));
            return None;
        }

        let (goal_head, goal_tag) = self.type_head_and_tag(goal);
        let class_info = self.tag_of(goal).and_then(|ind| {
            let k = crate::names::qkey(&ind.scope.module, &ind.name);
            self.traits.has_class(&k).then_some((ind, k))
        });
        let can_memo = !self.under_quotation()
            && matches!(cx.gamma.base, heather_kernel::term::CtxBase::Nil)
            && cx.scoped_instances.is_empty();
        let in_tactic = self.scope.ring_depth.get() > 0
            || self.scope.omega_depth.get() > 0
            || self.is_in_tactic_import_scope();

        if can_memo {
            if let Some(hit) = self.resolve_memo_hit(
                cx,
                goal,
                lvl,
                prefer,
                goal_head,
                goal_tag,
                class_info.as_ref(),
                in_tactic,
                up,
            ) {
                tr.push(line(depth, "cached", "reused within declaration"));
                return Some(hit);
            }
        }

        let dep_mark = self.attempt.direct_dependencies.borrow().mark();
        let pending_mark = self.pass.pending_derived.borrow().len();
        let notes_mark = self.attempt.check_notes.borrow().len();
        let refl_mark = self.attempt.refl_notes.borrow().len();
        let decide_mark = self.attempt.decide_uses.borrow().len();
        let trivial_mark = self.attempt.trivial_uses.borrow().len();
        let goals_mark = self.attempt.goal_arena.mark();
        let warn_mark = self.pass.warnings.borrow().len();

        let out = self.resolve_goal_uncached(
            cx,
            spelled,
            inline.is_some(),
            goal,
            lvl,
            prefer,
            span,
            depth,
            tr,
            up,
            goal_head,
            goal_tag,
        );
        if let Some(ref term) = out
            && can_memo
            && (class_info.is_some()
                || (self.attempt.check_notes.borrow().len() == notes_mark
                    && self.attempt.refl_notes.borrow().len() == refl_mark))
            && self.attempt.decide_uses.borrow().len() == decide_mark
            && self.attempt.trivial_uses.borrow().len() == trivial_mark
            && self.attempt.goal_arena.mark() == goals_mark
            && self.pass.warnings.borrow().len() == warn_mark
        {
            self.resolve_memo_store(
                cx,
                goal,
                lvl,
                prefer,
                goal_head,
                goal_tag,
                class_info.as_ref(),
                in_tactic,
                term,
                up.as_ref(),
                dep_mark,
                pending_mark,
            );
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_goal_uncached(
        &self,
        cx: &Cx,
        spelled: &Type,
        was_spelled: bool,
        goal: &Type,
        lvl: &Level,
        prefer: Option<&str>,
        span: Span,
        depth: usize,
        tr: &mut Vec<TraceLine>,
        up: &mut Option<(Term, Type)>,
        goal_head: Option<u8>,
        goal_tag: Option<u32>,
    ) -> Option<Term> {
        let active_module = {
            let scopes = self.scope.ambient_scopes.borrow();
            scopes
                .last()
                .map_or_else(|| self.names.scope().module.clone(), |s| s.module.clone())
        };
        let has_scoped_instances = !cx.scoped_instances.is_empty()
            || !self.traits.used_instances(&active_module).is_empty();

        // 0. The canonical table (design §8). Skipped whenever a block `let instance`
        //    or module `use instance` is active so scoped installations always
        //    shadow cached derivations (even inside parameterized subgoals).
        if !has_scoped_instances {
            if let Some(t) = self.derived_hit(cx, goal, prefer, goal_head, goal_tag) {
                return Some(t);
            }
            // A merged class's assembly is minted at its applied spelling (step
            // 2b), which the inline lowering does not convert to within the
            // table's lookup fuel.
            if was_spelled && self.tag_of(goal).is_some_and(|i| i.name.contains('+')) {
                if let Some(t) = self.joined_hit(cx, spelled, prefer) {
                    return Some(t);
                }
            }
        }

        // 1. Ascending scopes: block `let instance` installations first, then
        //    locals innermost-first, then `let` aliases.
        //    "An explicit value in scope always wins over derivation" is this
        //    step returning before step 2 runs (design §3).
        for a in cx.scoped_instances.iter_inner() {
            if a.level != *lvl || self.types_manifestly_disjoint(&a.ty, goal_head, goal_tag) {
                continue;
            }
            let by = (cx.names.len() - a.depth) as u32;
            let ty = a.ty.shift_local(by);
            if self.conv_here(cx, &ty, goal, &a.level) {
                let label = if a.name.starts_with('#') {
                    "anonymous (a `let instance`)".to_string()
                } else {
                    format!("{} (a `let instance`)", a.name)
                };
                tr.push(line(depth, "local", label));
                return Some((*a.term).shift_local(by));
            }
        }
        for pos in (0..cx.names.len()).rev() {
            let entry = &cx.gamma.entries[pos];
            if entry.level != *lvl
                || self.types_manifestly_disjoint(&entry.ty, goal_head, goal_tag)
            {
                continue;
            }
            let (t, ty, l) = self.local(cx, pos);
            if self.conv_here(cx, &ty, goal, &l) {
                tr.push(line(depth, "local", cx.names[pos].to_string()));
                return Some(t);
            }
        }
        for a in cx.aliases.iter_inner() {
            if a.level != *lvl || self.types_manifestly_disjoint(&a.ty, goal_head, goal_tag) {
                continue;
            }
            let by = (cx.names.len() - a.depth) as u32;
            let ty = a.ty.shift_local(by);
            if self.conv_here(cx, &ty, goal, &a.level) {
                tr.push(line(depth, "local", format!("{} (a `let`)", a.name)));
                // Read, not spliced (`Alias::splice`): a search's answer can
                // still be dropped by its caller, so a `let` found here is
                // left for its block to discard if nothing else uses it.
                return Some((*a.term).shift_local(by));
            }
        }
        // 1b. The same scope again, by **upcast**: a dictionary of a *child*
        //     class answers an ancestor's goal, through the canonical parent
        //     projection (docs/language/classes/traits-owner-dispatch-design.md §3). After the
        //     exact pass, because an exactly-typed value in scope is the one
        //     the writer named; before the registry, because this is still a
        //     scope answer and not a derivation.
        // 1a. An open derivation minted by an earlier item: the same upcast
        //     or merged-class assembly at the same context prefix, reached
        //     as an application of its global (`Self::record_open`).
        if let Some((t, who, src)) = self.open_hit(cx, goal, lvl) {
            tr.push(line(depth, "local", who));
            if let Some(src) = src {
                *up = Some(src);
            }
            return Some(t);
        }
        if let Some((t, who, src)) = self.scope_upcast(cx, goal, lvl, span) {
            tr.push(line(depth, "local", who));
            self.record_open(cx, goal, lvl, &t);
            *up = Some(src);
            return Some(t);
        }
        // 1c. Squashed hypotheses in scope:
        //   - At `∥P∥`, wrap a local of type `P` in `Term::Squash`.
        //   - At a non-class `P`, recover `h : ∥P∥` via `Squash::recover` when
        //     `Decide<P>` resolves (issues/infer-through-squash-hypothesis.md).
        if let Type::Squash { level: sq_lvl, ty: inner } = goal {
            for pos in (0..cx.names.len()).rev() {
                let entry = &cx.gamma.entries[pos];
                if entry.level != *sq_lvl {
                    continue;
                }
                let (t, ty, l) = self.local(cx, pos);
                if self.conv_here(cx, &ty, inner, &l) {
                    tr.push(line(depth, "local (squashed)", cx.names[pos].to_string()));
                    return Some(Term::Squash {
                        level: sq_lvl.clone(),
                        ty: Rc::clone(inner),
                        tm: Rc::new(t),
                    });
                }
            }
        } else if self.tag_of(goal).is_none_or(|ind| !self.traits.has_class(&crate::names::qkey(&ind.scope.module, &ind.name)))
            && self.key_of("bool::Squash::recover").is_some()
        {
            let recover_from = |t: Term, ty: Type, l: Level, who: String| -> Option<Term> {
                let Type::Squash { level: sq_lvl, ty: inner } = ty else {
                    return None;
                };
                if sq_lvl != *lvl || !self.conv_here(cx, &inner, goal, lvl) {
                    return None;
                }
                let mut bound = cx.clone();
                bound.aliases.push(Rc::new(crate::context::Alias {
                    name: "__infer_sq".to_string(),
                    depth: cx.names.len(),
                    term: Rc::new(t),
                    ty: Type::Squash { level: sq_lvl, ty: inner },
                    level: l,
                    skel: None,
                    spliced: None,
                    shifted: Default::default(),
                }));
                let call = heather_syntax::Expr {
                    kind: heather_syntax::ExprKind::App {
                        head: Box::new(heather_syntax::Expr {
                            kind: heather_syntax::ExprKind::Var("bool::Squash::recover".to_string()),
                            span,
                        }),
                        args: vec![heather_syntax::Expr {
                            kind: heather_syntax::ExprKind::Var("__infer_sq".to_string()),
                            span,
                        }],
                        named: vec![],
                        explicit: false,
                        goal_oriented: false,
                    },
                    span,
                };
                let _ = who;
                self.probe_unless(|| match self.elab_check(&bound, &call, goal, lvl) {
                    Ok(tm) => (Some(tm), true),
                    Err(_) => (None, false),
                })
            };
            for pos in (0..cx.names.len()).rev() {
                let entry = &cx.gamma.entries[pos];
                if entry.level != *lvl || !matches!(*entry.ty, Type::Squash { .. }) {
                    continue;
                }
                let (t, ty, l) = self.local(cx, pos);
                if let Some(recovered) = recover_from(t, ty, l, cx.names[pos].to_string()) {
                    tr.push(line(depth, "local (recovered)", cx.names[pos].to_string()));
                    return Some(recovered);
                }
            }
            for a in cx.aliases.iter_inner() {
                if a.level != *lvl || !matches!(a.ty, Type::Squash { .. }) {
                    continue;
                }
                let by = (cx.names.len() - a.depth) as u32;
                let ty = a.ty.shift_local(by);
                let tm = (*a.term).shift_local(by);
                if let Some(recovered) = recover_from(tm, ty, a.level.clone(), a.name.clone()) {
                    tr.push(line(depth, "local (recovered)", format!("{} (a `let`)", a.name)));
                    return Some(recovered);
                }
            }
        }
        tr.push(line(
            depth,
            "scope",
            format!(
                "{} binder(s) consulted, none of the goal type",
                cx.names.len()
            ),
        ));

        // 2. The registry. Only a *class* has one: an `:= infer` goal at an
        //    ordinary type is a scope search and nothing else, and its trace
        //    says so rather than reporting an empty registry.
        let Some(ind) = self.tag_of(goal) else {
            tr.push(line(depth, "no-class", "the goal type is not a class"));
            return self.resolve_proposition(cx, goal, lvl, span, depth, tr);
        };
        // The goal has already exposed its nominal tag, so its owning
        // declaration is known. Re-resolving the bare class name here lets a
        // same-named local class redirect search away from the goal's actual
        // class; use the declaration identity carried by the tag instead.
        let ckey = crate::names::qkey(&ind.scope.module, &ind.name);
        if !self.traits.has_class(&ckey) {
            if !self.visible_evidence_rules(&ckey).is_empty() {
                if let Some(t) = self.resolve_proposition(cx, goal, lvl, span, depth, tr) {
                    return Some(t);
                }
            }
            if self.demand_with_ambient(|d, active, tac| {
                d.check_evidence(active, Some(&ind.name), tac)
            }) {
                return None;
            }
            if self.visible_evidence_rules(&ckey).is_empty() {
                tr.push(line(
                    depth,
                    "no-class",
                    format!(
                        "`{}` is a record, not a class, so it has no instances",
                        ind.name
                    ),
                ));
            }
            return None;
        }
        // 1.5. Module-scoped `use instance` installations (non-transitive;
        //      most recently installed wins and shadows the ambient registry).
        let used = self.traits.used_instances(&active_module).to_vec();
        if !used.is_empty() {
            for (inst_ckey, g) in used.iter().rev() {
                if inst_ckey == &ckey {
                    let dep_m = self.attempt.direct_dependencies.borrow().mark();
                    let imp_m = self.pass.import_usage.borrow().len();
                    let note_m = self.attempt.check_notes.borrow().len();
                    if !AppUnify(self).conclusion_clashes(cx, g, goal, span) {
                        self.scope.resolve_depth.set(depth + 1);
                        let built = self.build_candidate(cx, g, goal, lvl, span);
                        self.scope.resolve_depth.set(depth);
                        if let Ok(t) = built
                            && self.checks_at(cx, &t, goal, lvl)
                        {
                            tr.push(line(
                                depth,
                                "scoped instance",
                                format!("{} (from `use instance`)", crate::names::display_key(g)),
                            ));
                            self.record_import_instance(g, &ckey);
                            return Some(t);
                        }
                    }
                    self.attempt.direct_dependencies.borrow_mut().rollback(dep_m);
                    self.pass.import_usage.borrow_mut().truncate(imp_m);
                    self.attempt.check_notes.borrow_mut().truncate(note_m);
                } else if let Some(info) = self.names.global(g)
                    && info.params.is_empty()
                    && let Some(heather_kernel::term::GlobalBinding::Tm { ty, level: inst_lvl, .. }) =
                        self.psi.bindings.get(info.abs as usize)
                {
                    let Some(var) = self.goal_psi().reference(info.abs as usize) else {
                        continue;
                    };
                    let shifted_ty = ty.shift_global(var.rescope());
                    if !self.is_descendant_class_ty(&shifted_ty, &ind.name, &ckey) {
                        continue;
                    }
                    let t = Term::GlobalTm { var, subst: LocalSubst::id(&cx.gamma) };
                    if let Some(u) = self.upcast_from(cx, &ind, &ckey, goal, lvl, &t, &shifted_ty, inst_lvl, span) {
                        tr.push(line(
                            depth,
                            "scoped instance",
                            format!(
                                "{} (from `use instance`, upcast to `{}`)",
                                crate::names::display_key(g),
                                ind.name
                            ),
                        ));
                        self.record_import_instance(g, &ckey);
                        return Some(u);
                    }
                }
            }
        }
        let demand_instances_for_goal = || {
            if self.pass.demand.is_none() {
                return;
            }
            let clean_leaf = |key: &str| -> Option<String> {
                let leaf = key.rsplit("::").next().unwrap_or(key);
                let leaf = leaf.split('#').next().unwrap_or(leaf);
                leaf.starts_with(|c: char| c.is_ascii_uppercase())
                    .then(|| leaf.to_string())
            };
            let carrier_leaf: Option<String> = prefer
                .and_then(clean_leaf)
                .or_else(|| {
                    let Type::El { tm, .. } = spelled else {
                        return None;
                    };
                    let mut args = Vec::new();
                    let mut head = tm.as_ref();
                    while let Some((fun, arg)) = crate::spelling::app_of(head) {
                        args.push(&**arg);
                        head = fun;
                    }
                    args.reverse();
                    let arg0 = *args.first()?;
                    if let Some(k) = crate::traits::Classes(self).carrier_key_of_code(arg0) {
                        return clean_leaf(&k);
                    }
                    let arg_ty = Type::El {
                        level: Level::Zero,
                        tm: Rc::new(arg0.clone()),
                    };
                    crate::dispatch::Carriers(self)
                        .carrier_of_ty(cx, &arg_ty, span)
                        .and_then(|c| clean_leaf(&c.key))
                });
            if self.demand_with_ambient(|d, active, tac| {
                d.check_instances(active, &ind.name, carrier_leaf.as_deref(), tac)
            }) {
                return;
            }
            // A carrier that is a defined proposition is also answered by an
            // instance declared at what it unfolds to: `Decide<n < m>` by
            // `Decide<Nat::Le(n, m)>`'s, which a candidate's conclusion meets
            // by unfolding `Nat::Lt`. The index keys an instance by the
            // carrier it is declared at, so that one was never asked for, and
            // the search answered by whether some earlier goal had happened
            // to load it (issues/instance-demand-misses-unfolded-carrier.md).
            // Asked only here, after the search failed with nothing to wait
            // for at the carrier as written.
            let Type::El { tm, .. } = spelled else {
                return;
            };
            let mut carrier = None;
            let mut head = tm.as_ref();
            while let Some((fun, arg)) = crate::spelling::app_of(head) {
                carrier = Some(&**arg);
                head = fun;
            }
            let Some(carrier) = carrier else {
                return;
            };
            let mut asked = carrier_leaf;
            for reduct in self.goal_oracle().unfold(&cx.gamma, carrier, Unfold::InstanceCarrier) {
                let Some(leaf) = crate::traits::Classes(self)
                    .carrier_key_of_code(&reduct)
                    .as_deref()
                    .and_then(clean_leaf)
                else {
                    continue;
                };
                if asked.as_deref() == Some(leaf.as_str()) {
                    continue;
                }
                if self.demand_with_ambient(|d, active, tac| {
                    d.check_instances(active, &ind.name, Some(&leaf), tac)
                }) {
                    return;
                }
                asked = Some(leaf);
            }
        };
        // No `instance` item answers the goal. A `generate` item in scope may
        // declare the instance, which the index cannot tell from its syntax:
        // those are run if this declaration fails, as after a name miss.
        let demand_generators_for_goal = || {
            self.demand_with_ambient(|d, active, tac| d.check_instance_generators(active, tac));
        };
        // Candidates in a *stated* order — sorted by canonical name, never
        // declaration order and never `HashMap` order (design §3.1) — with
        // the instances keyed at the goal carrier's own head first, when the
        // caller could name it.
        let cands = self.visible_candidates(&ckey, prefer);
        if let Some(head) = prefer {
            tr.push(line(depth, "head", head.to_string()));
        }
        if cands.is_empty() {
            if let Some(t) = self.join_parents(cx, &ind, &ckey, spelled, goal, lvl, prefer, span, depth, tr) {
                return Some(t);
            }
            demand_instances_for_goal();
            demand_generators_for_goal();
            tr.push(line(
                depth,
                "no-instance",
                format!("`{}` has no instances", ind.name),
            ));
            return None;
        }
        tr.push(line(
            depth,
            "class",
            format!("{} ({} instance(s))", ind.name, cands.len()),
        ));
        let class_has_value_indices = !self
            .traits
            .class(&ckey)
            .expect("class existence checked above")
            .valparams
            .is_empty();
        for (cand_idx, (head_key, g, parameterized, index)) in cands.iter().enumerate() {
            let parameterized = *parameterized;
            // Candidate construction elaborates a real global reference, but
            // a rejected candidate is search state rather than part of the
            // winning term. Only the accepted branch may publish its edges.
            let dependency_mark = self.attempt.direct_dependencies.borrow().mark();
            let import_mark = self.pass.import_usage.borrow().len();
            // Likewise its checking mismatches: a candidate built at the goal
            // records one wherever it is not of the goal type, and that is
            // the search answering "no", not a site the gate could later
            // blame — `Bool::Monoid` at `and` while `or` was asked
            // (issues/width-specific-method-on-other-width.md).
            let notes_mark = self.attempt.check_notes.borrow().len();
            // The index is part of the candidate line, not a separate one: at a
            // carrier with two structures the trace has to say *which* was
            // tried, and that is the whole observability the registry key buys
            // (docs/language/classes/operation-indexed-classes-design.md §3.1, §11).
            tr.push(line(
                depth,
                "candidate",
                if index.is_empty() {
                    g.clone()
                } else {
                    format!("{g} (index `{index}`)")
                },
            ));
            // A conclusion that cannot meet the goal is dropped unbuilt.
            if AppUnify(self).conclusion_clashes(cx, g, goal, span) {
                crate::stats::count(crate::stats::Counter::ConclusionClashes);
                tr.push(line(depth + 1, "rejected", "conclusion does not match".to_string()));
                continue;
            }
            self.scope.resolve_depth.set(depth + 1);
            let built = self.build_candidate(cx, g, goal, lvl, span);
            self.scope.resolve_depth.set(depth);
            match built {
                Ok(t) if self.checks_at(cx, &t, goal, lvl) => {
                    // Check for rival visible instances at the exact same
                    // `(class, head_key, index)` key: if another module also
                    // provides a matching visible instance, refuse as ambiguous
                    // rather than picking silently by module name order.
                    let rival = cands.iter().enumerate().find_map(|(j, (h2, g2, _, i2))| {
                        if j == cand_idx || h2 != head_key || i2 != index {
                            return None;
                        }
                        if AppUnify(self).conclusion_clashes(cx, g2, goal, span) {
                            return None;
                        }
                        let dep_m = self.attempt.direct_dependencies.borrow().mark();
                        let imp_m = self.pass.import_usage.borrow().len();
                        let note_m = self.attempt.check_notes.borrow().len();
                        self.scope.resolve_depth.set(depth + 1);
                        let built2 = self.build_candidate(cx, g2, goal, lvl, span);
                        self.scope.resolve_depth.set(depth);
                        let ok2 = matches!(built2, Ok(ref t2) if self.checks_at(cx, t2, goal, lvl));
                        self.attempt.direct_dependencies.borrow_mut().rollback(dep_m);
                        self.pass.import_usage.borrow_mut().truncate(imp_m);
                        self.attempt.check_notes.borrow_mut().truncate(note_m);
                        ok2.then(|| g2.clone())
                    });
                    if let Some(g2) = rival {
                        tr.push(line(
                            depth,
                            "ambiguous",
                            format!(
                                "multiple visible instances satisfy this goal: `{}` and `{}` \
                                 (suppress one with `import <module> hiding instances;`)",
                                crate::names::display_key(g),
                                crate::names::display_key(&g2),
                            ),
                        ));
                        self.attempt.direct_dependencies.borrow_mut().rollback(dependency_mark);
                        self.pass.import_usage.borrow_mut().truncate(import_mark);
                        self.attempt.check_notes.borrow_mut().truncate(notes_mark);
                        return None;
                    }
                    self.record_import_instance(g, &ckey);
                    // Only a *derivation* is canonicalized. A declared
                    // instance's value is already one global reached by name,
                    // and minting a second one for it would duplicate the very
                    // thing the table exists to keep single.
                    if parameterized && !class_has_value_indices && !has_scoped_instances {
                        self.record_derived(goal, lvl, prefer);
                    }
                    return Some(t);
                }
                Ok(_) => tr.push(line(
                    depth + 1,
                    "rejected",
                    "built, but not of the goal type".to_string(),
                )),
                Err(ElabError::Resolution { trace, .. }) => {
                    // A subgoal's own search, spliced in at one more level of
                    // nesting: the whole thing stays one flat list.
                    tr.extend(trace.iter().map(|l| TraceLine {
                        depth: l.depth + 1,
                        key: l.key,
                        value: l.value.clone(),
                    }));
                }
                Err(e) => tr.push(line(depth + 1, "rejected", e.message())),
            }
            self.attempt.direct_dependencies.borrow_mut().rollback(dependency_mark);
            self.pass.import_usage.borrow_mut().truncate(import_mark);
            self.attempt.check_notes.borrow_mut().truncate(notes_mark);
        }
        if let Some(t) = self.join_parents(cx, &ind, &ckey, spelled, goal, lvl, prefer, span, depth, tr) {
            return Some(t);
        }
        demand_instances_for_goal();
        demand_generators_for_goal();
        None
    }

    /// Step 2b: a **merged** class — the one a declaration's constraints
    /// sharing symbols at one carrier became (`merge_linked_constraints`,
    /// issues/constraints-sharing-indices.md) — has no instances of its own,
    /// and is assembled from its parents' at the goal: each parent's type is
    /// read off the goal's own arguments, resolved, and every field of the
    /// merged record is read off the first parent that has it.
    ///
    /// At a concrete carrier the parents' shared ancestor is one canonical
    /// instance reached by reference from both (traits-design §4), so the
    /// fields agree and the record checks; at an open carrier with no merged
    /// dictionary in scope they need not, and the kernel gate below says no.
    /// A closed answer is queued for the canonical table like any derivation,
    /// so a carrier pays for its assembly once.
    #[allow(clippy::too_many_arguments)]
    fn join_parents(
        &self,
        cx: &Cx,
        ind: &crate::inductive::Inductive,
        ckey: &str,
        spelled: &Type,
        goal: &Type,
        lvl: &Level,
        prefer: Option<&str>,
        span: Span,
        depth: usize,
        tr: &mut Vec<TraceLine>,
    ) -> Option<Term> {
        if !ind.name.contains('+') || !ind.is_record {
            return None;
        }
        let class = self.traits.class(ckey)?.clone();
        if class.is_kinded() {
            return None;
        }
        // The goal's arguments: off its applied spelling when it arrived
        // spelled (unsolved operations stay goals there, which the parents'
        // searches solve by unification as a registry candidate would), else
        // matched off the inline lowering.
        let read = match spelled {
            Type::El { tm, .. } => match self.gen_app_of(tm) {
                Some((crate::gendefs::GenDef::TyCodeFn(tag), args)) if tag == ind.tag => Some(args),
                _ => None,
            },
            _ => None,
        };
        let args = match read {
            Some(args) => args,
            None => GeneratedDefs(self).instance_match(cx, ind, goal, 0, 0)?.1,
        };
        let np = class.params.len();
        if args.len() != np + class.valparams.len() {
            return None;
        }
        let parts: Vec<&str> = ind.name.split('+').collect();
        let mut tcx = cx.clone();
        let mut parents: Vec<(String, Rc<crate::inductive::Inductive>)> = Vec::new();
        // The parents are the ancestors the name lists; a transitive ancestor
        // need not even be nameable from here.
        let bare = |n: &str| n.rsplit("::").next().unwrap_or(n).to_string();
        for (k, a) in class
            .ancestors
            .iter()
            .filter(|a| a.path.is_empty() && parts.contains(&bare(&a.name).as_str()))
            .enumerate()
        {
            let akey = self.key_of(&a.name)?;
            let ainfo = self.traits.class(&akey)?;
            if !parts.contains(&ainfo.name.as_str()) {
                continue;
            }
            let aind = self.types.inductive(&akey)?.clone();
            // The parent's arguments are the merged class's own, by name: its
            // type arguments are the class's parameters and its index the
            // class's value parameters (`merge_linked_constraints` writes
            // nothing else).
            let mut aargs: Vec<Rc<Term>> = Vec::new();
            for t in &a.args {
                let TyKind::Named { name, args: targs } = &t.kind else { return None };
                if !targs.is_empty() {
                    return None;
                }
                aargs.push(Rc::clone(&args[class.params.iter().position(|p| p == name)?]));
            }
            for e in &a.index {
                let ExprKind::Var(name) = &e.kind else { return None };
                let at = class.valparams.iter().position(|v| v.name == *name)?;
                aargs.push(Rc::clone(&args[np + at]));
            }
            let (aty, alvl) = GeneratedDefs(self).instance_type_at(cx, aind.tag, &aargs)?;
            tr.push(line(depth, "join", format!("`{}` from `{}`", ind.name, ainfo.name)));
            self.scope.resolve_depth.set(depth + 1);
            let shown = ainfo.name.clone();
            let got = self.resolve_goal(cx, &aty, &alvl, &shown, prefer, span, tr);
            self.scope.resolve_depth.set(depth);
            let got = got?;
            let alias = format!("#join{k}");
            tcx.aliases.push(Rc::new(crate::Alias {
                name: alias.clone(),
                depth: cx.names.len(),
                term: Rc::new(got),
                ty: aty,
                level: alvl,
                skel: None,
                spliced: None,
                shifted: Default::default(),
            }));
            parents.push((alias, aind));
        }
        let mut fields = Vec::with_capacity(ind.ctors[0].fields.len());
        for (n, _) in &ind.ctors[0].fields {
            let n = n.clone()?;
            let (alias, _) = parents
                .iter()
                .find(|(_, p)| p.ctors[0].fields.iter().any(|(m, _)| m.as_deref() == Some(n.as_str())))?;
            fields.push(Expr {
                kind: ExprKind::Dot {
                    recv: Box::new(Expr { kind: ExprKind::Var(alias.clone()), span }),
                    name: n,
                    tyargs: Vec::new(),
                    args: None,
                    named: Vec::new(),
                },
                span,
            });
        }
        let t = self.build_ctor(&tcx, ind, 0, &fields, goal, lvl, span).ok()?;
        if !self.checks_at(cx, &t, goal, lvl) {
            tr.push(line(depth, "rejected", "the parents' fields disagree here".to_string()));
            return None;
        }
        self.record_joined(cx, spelled, lvl, prefer);
        self.record_open(cx, goal, lvl, &t);
        Some(t)
    }

    /// Steps 3 to 5 at a goal that is not a class: **computation**, the
    /// **evidence rules** about the goal's relation
    /// (docs/library/positivity-evidence-design.md §6 A), and, only inside a
    /// `positivity` run, **omega** (§10). Locals and derivations have already
    /// had their turn, so an exact proof in scope still wins.
    fn resolve_proposition(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        span: Span,
        depth: usize,
        tr: &mut Vec<TraceLine>,
    ) -> Option<Term> {
        self.computed_or_ruled(cx, goal, lvl, span, depth, tr)
            .or_else(|| self.positivity_omega(cx, goal, lvl, span, depth, tr))
    }

    fn computed_or_ruled(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        span: Span,
        depth: usize,
        tr: &mut Vec<TraceLine>,
    ) -> Option<Term> {
        // 3. Computation. `0 < Succ(k)` and `0 < 5` reduce to `True`, whose η
        //    makes `trivial` its proof; the kernel at bounded fuel decides.
        let trivial = Term::Triv { level: lvl.clone() };
        let psi = self.goal_psi();
        let computes = stats::time_kernel(|| {
            typing::check_term(
                &psi, 0, Layer::Code, &cx.gamma, &trivial, goal, lvl,
                self.policy.fuel.min(COMPUTE_FUEL),
            )
            .is_ok()
        });
        if computes {
            tr.push(line(depth, "computed", "the goal reduces to `True`"));
            return Some(trivial);
        }
        // 4. The evidence rules, keyed by the goal's relation.
        let name_of = |v: GlobalVar| {
            self.global_abs_of(v)
                .and_then(|abs| self.names.global_name_at(abs as u32).map(str::to_string))
        };
        let Some((relation, mut heads)) = proposition_key(goal, &name_of).or_else(|| {
            let unspelled = self.unspell_here(goal);
            let target = unspelled.as_ref().unwrap_or(goal);
            self.tag_of(target)
                .map(|ind| (crate::names::qkey(&ind.scope.module, &ind.name), Vec::new()))
        }) else {
            tr.push(line(depth, "no-rule", "the goal is not a relation applied to arguments"));
            return None;
        };
        // A goal argument headed by a local is neutral for good (a local has
        // no definition to unfold), so it can only meet a rule binder: a
        // rule whose argument has a head (`a * b`) is not worth a trial.
        // Only the goal side is read this way; a rule's binders stay
        // wildcards.
        for (head, arg) in heads.iter_mut().zip(proposition_args(goal)) {
            if head.is_none() && matches!(crate::spelling::app_spine(arg).0, Term::Var(_)) {
                *head = Some("#local".into());
            }
        }
        let pred_leaf = relation.rsplit("::").next().unwrap_or(&relation);
        if self.demand_with_ambient(|d, active, tac| {
            d.check_evidence(active, Some(pred_leaf), tac)
        }) {
            return None;
        }
        // A relation no rule is about at all may be a *computed* proposition
        // (`PowOk(x, n)`, a sign-dependent side condition): search what it
        // computes to, the first reduct whose head some rule is about.
        if self.visible_evidence_rules(&relation).is_empty()
            && let Some(unfolded) = self.unfolded_to_ruled(cx, goal, &relation)
        {
            tr.push(line(
                depth,
                "unfolded",
                format!(
                    "`{}` has no rules; searching what it computes to",
                    short_name(&relation)
                ),
            ));
            return self.computed_or_ruled(cx, &unfolded, lvl, span, depth + 1, tr);
        }
        let rules: Vec<_> = self
            .visible_evidence_rules(&relation)
            .into_iter()
            .filter(|rule| {
                rule.heads.len() == heads.len()
                    && rule.heads.iter().zip(&heads).all(|(r, g)| heads_may_agree(r.as_deref(), g.as_deref()))
            })
            .map(|rule| rule.global.clone())
            .filter(|g| !self.rule_clashes(g, goal))
            .collect();
        // A **search rule** (docs/native/facts-on-demand-design.md §3) is a rule
        // with a premise that runs a tactic, `h: P := omega`: a producer that
        // may cost a search. Every plain rule is tried first, in canonical
        // order, and the search rules after them, so a goal a cheap producer
        // answers never pays for a search.
        let (mut rules, search): (Vec<_>, Vec<_>) = rules.into_iter().partition(|g| !self.is_search_rule(g));
        // Rules stated over a class go weakest class first (a stable sort,
        // so canonical order within one class). The weakest statement of a
        // decomposition is the one with the plainest premises: at a sum,
        // `OrderedAddMonoid::positive_add` asks for two signs, the located
        // monoid's mixed rules ask for a nonnegative, which a search rule
        // answers by a `linarith` run, and canonical order alone would try
        // them first (docs/library/division-design.md §6).
        if rules.len() > 1 {
            rules.sort_by_cached_key(|g| self.rule_class_rank(g));
        }
        // Inside an arithmetic tactic's own run (`linarith`, `ring`,
        // `omega` reading and checking their certificates) no search rule
        // runs: its tactic would start another such run, whose reading can
        // meet the same goal again (a reciprocal's apartness, read while
        // `nlinarith` reads the context that mentions it), and the nesting
        // is bounded only by the depth cap, exponentially. Plain rules still
        // answer there (docs/library/division-design.md §3).
        if self.scope.ring_depth.get() == 0 && self.scope.omega_depth.get() == 0 {
            rules.extend(search);
        }
        if rules.is_empty() {
            tr.push(line(
                depth,
                "no-rule",
                format!("no evidence rule about `{}` fits", short_name(&relation)),
            ));
            return None;
        }
        tr.push(line(
            depth,
            "rules",
            format!("{} ({} rule(s))", short_name(&relation), rules.len()),
        ));
        for g in rules {
            // A rejected rule is search state, exactly as a rejected instance
            // is: neither its edges nor its checking notes survive it. Nor,
            // inside `positivity`, does an `omega` a premise of it ran: its
            // named atom list and its audit report go with it.
            let mark = SearchMark::of(self);
            tr.push(line(depth, "candidate", g.clone()));
            self.scope.resolve_depth.set(depth + 1);
            let built = self.scoped_cell(|s| &s.rule_citation, Some(g.clone()), || {
                self.build_candidate(cx, &g, goal, lvl, span)
            });
            self.scope.resolve_depth.set(depth);
            match built {
                Ok(t) if self.checks_at(cx, &t, goal, lvl) => {
                    self.record_import_evidence(&g, &relation);
                    return Some(t);
                }
                Ok(_) => tr.push(line(
                    depth + 1,
                    "rejected",
                    "built, but not of the goal type".to_string(),
                )),
                Err(ElabError::Resolution { trace, .. }) => {
                    tr.extend(trace.iter().map(|l| TraceLine {
                        depth: l.depth + 1,
                        key: l.key,
                        value: l.value.clone(),
                    }));
                }
                Err(e) => tr.push(line(depth + 1, "rejected", e.message())),
            }
            mark.rollback(self);
        }
        None
    }

    /// The first reduct of `goal` headed by a relation other than `relation`
    /// that some evidence rule is about, within [`Unfold::RuleGoal`]. Stepping
    /// one reduct at a time rather than taking the weak head normal form is
    /// the point: the normal form of `PowOk(x, -1)` is `x.Apart(0)`'s own
    /// disjunction, which no rule is keyed by.
    fn unfolded_to_ruled(&self, cx: &Cx, goal: &Type, relation: &str) -> Option<Type> {
        let Type::El { level, tm } = goal else {
            return None;
        };
        let name_of = |v: GlobalVar| {
            self.global_abs_of(v)
                .and_then(|abs| self.names.global_name_at(abs as u32).map(str::to_string))
        };
        let oracle = self.goal_oracle();
        for reduct in oracle.unfold(&cx.gamma, tm, Unfold::RuleGoal) {
            let unfolded = Type::El { level: level.clone(), tm: Rc::new(reduct) };
            // The first relation the goal reaches decides: a rule about it,
            // or nothing. Stepping on through a rule-less relation would
            // unfold its arithmetic (`Rat::Lt` into `Int::Lt` into `Nat`'s
            // recursor) at every failing proposition goal, which on closed
            // operands is the whole cost of the search.
            if let Some((next, _)) = proposition_key(&unfolded, &name_of)
                && next != relation
            {
                return (!self.visible_evidence_rules(&next).is_empty()).then_some(unfolded);
            }
        }
        None
    }

    /// The `positivity` tactic (docs/library/positivity-evidence-design.md §10): the
    /// search `:= infer` runs at `goal`, with one more source at every
    /// proposition subgoal, `omega`, tried after the evidence rules. Cheap
    /// routes first: a local, computation and a rule are each one kernel
    /// trial, and omega runs only where they all failed, so `0 < a * b` with
    /// `3 <= a` and `0 < b` in scope costs one omega call, at `0 < a`.
    pub(crate) fn positivity(&self, cx: &Cx, goal: &Type, lvl: &Level, span: Span) -> crate::R<Term> {
        let spelled = self
            .spell_type_clean(cx, goal)
            .unwrap_or_else(|| "the goal".to_string());
        let mut tr = Vec::new();
        let found = self.scoped_cell(|s| &s.positivity, Some(PositivityRun::default()), || {
            self.resolve_goal(cx, goal, lvl, &spelled, None, span, &mut tr)
        });
        found.ok_or_else(|| ElabError::Elab {
            msg: format!("`positivity` could not prove `{spelled}` — the search:{}", render_trace(&tr)),
            span,
        })
    }

    /// The search a `:= infer` parameter runs at a proposition goal, as a
    /// term: what fills a `Pos<A>` record field's fact
    /// (`heather_syntax::POS_SEARCH`). Outside any `positivity` run, so omega
    /// is not a source, exactly as at a parameter.
    pub(crate) fn infer_proposition(&self, cx: &Cx, goal: &Type, lvl: &Level, span: Span) -> crate::R<Term> {
        let spelled = self
            .spell_type_clean(cx, goal)
            .unwrap_or_else(|| "the goal".to_string());
        let mut tr = Vec::new();
        let found = self.scoped_cell(|s| &s.positivity, None, || {
            self.resolve_goal(cx, goal, lvl, &spelled, None, span, &mut tr)
        });
        found.ok_or_else(|| ElabError::Elab {
            msg: format!("no evidence for `{spelled}` — the search:{}", render_trace(&tr)),
            span,
        })
    }

    /// Step 5, inside a `positivity` run only: hand the goal to `omega`. A
    /// goal omega was stuck on once in this run is not tried again, which
    /// bounds a failing run at one omega call per distinct subgoal.
    fn positivity_omega(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        span: Span,
        depth: usize,
        tr: &mut Vec<TraceLine>,
    ) -> Option<Term> {
        let stuck_before = match &*self.scope.positivity.borrow() {
            None => return None,
            Some(run) => run.stuck.iter().any(|g| g == goal),
        };
        if self.key_of("omega::nat_le_of_not_not_le").is_none() {
            tr.push(line(depth, "omega", "not imported, so not tried (`import omega;`)"));
            return None;
        }
        if self.shadowed(cx, "omega") {
            tr.push(line(depth, "omega", "a local named `omega` shadows the tactic"));
            return None;
        }
        if stuck_before {
            tr.push(line(depth, "omega", "already stuck on this goal"));
            return None;
        }
        // Omega's own certificate is elaborated with plain `infer`: a
        // positivity run does not reach into it.
        let mark = SearchMark::of(self);
        let e = Expr {
            kind: ExprKind::Var("omega".to_string()),
            span,
        };
        let proved = self.scoped_cell(|s| &s.positivity, None, || self.elab_check(cx, &e, goal, lvl));
        match proved {
            Ok(t) => {
                tr.push(line(depth, "omega", "proved"));
                Some(t)
            }
            Err(err) => {
                mark.rollback(self);
                // Omega's own report (atoms, residual, locals) is pages
                // long; the trace keeps its verdict, and `omega` written at
                // the goal still gives the whole report.
                let msg = err.message();
                let verdict = msg.lines().next().unwrap_or_default();
                let verdict = verdict.split(';').next().unwrap_or_default();
                tr.push(line(depth, "omega", verdict.to_string()));
                if let Some(run) = self.scope.positivity.borrow_mut().as_mut() {
                    run.stuck.push(goal.clone());
                }
                None
            }
        }
    }

    /// Build one candidate: the bare instance reference, elaborated in
    /// **checking** position against the goal (design §3.2). Implicit
    /// insertion supplies the instance's type arguments from the expected
    /// type, and its own `requires` binders recurse through this same
    /// function — which is the whole of backchaining.
    fn build_candidate(
        &self,
        cx: &Cx,
        global: &str,
        goal: &Type,
        lvl: &Level,
        span: Span,
    ) -> Result<Term, ElabError> {
        let mut e = Expr {
            kind: ExprKind::Var(global.to_string()),
            span,
        };
        // A bare reference fills implicits and solver parameters but leaves
        // a defaulted parameter to a call (docs/language/named-arguments-design.md
        // §9.6), so a search rule is built as the call that names nothing:
        // its tactic premises run as their defaults, in the goal's context.
        if self.is_search_rule(global) {
            e = Expr {
                kind: ExprKind::App { head: Box::new(e), args: Vec::new(), named: Vec::new(), explicit: false, goal_oriented: false },
                span,
            };
        }
        self.elab_check(cx, &e, goal, lvl)
    }

    /// Can the rule's conclusion be told apart from the goal without trying
    /// it? Read as a first-order pattern, its binders matched against the
    /// goal's arguments along application spines: a binder the match would
    /// have to set to two different locals cannot fit, since two locals are
    /// never convertible. That is what tells a rule stated over a class,
    /// whose operations are its own binders, from a goal at another
    /// operation: `OrderedField::invertible_mul`'s conclusion
    /// `Invertible(…, *, …, x * y)` against `Invertible(…, *, …, c + d)`
    /// would set its `*` binder to the goal's `*` and its `+` both. An
    /// applied binder against a bare local cannot fit either (a first-order
    /// match has nothing to put there). Anything else (a global, a
    /// projection) says nothing, so a rule is skipped only when it fails.
    fn rule_clashes(&self, global: &str, goal: &Type) -> bool {
        let Some(info) = self.names.global(global) else {
            return false;
        };
        let Some(GlobalBinding::Tm { ty, .. }) = self.psi.bindings.get(info.abs as usize) else {
            return false;
        };
        let mut binders = 0u32;
        let mut cur: &Type = ty;
        while let Type::Pi { cod, .. } = cur {
            binders += 1;
            cur = cod;
        }
        let rule_args = proposition_args(cur);
        let goal_args = proposition_args(goal);
        if rule_args.len() != goal_args.len() {
            return false;
        }
        let mut assigned: Vec<(u32, u32)> = Vec::new();
        rule_args
            .iter()
            .zip(&goal_args)
            .any(|(r, g)| pattern_clashes(r, g, binders, &mut assigned))
    }

    /// How many ancestors the class a rule is stated over has (its section's
    /// dictionary premise), `0` for a rule over no class: the order
    /// [`Self::computed_or_ruled`] tries rules in. The class is read off the
    /// premise as written, in the rule's own module, which the caller may
    /// reach only through an import ([`crate::names::Names::reaches`]).
    fn rule_class_rank(&self, global: &str) -> usize {
        let Some(info) = self.names.global(global) else { return 0 };
        let Some((module, _)) = crate::names::split_qual(global) else { return 0 };
        let Some(scope) = self.names.module_scope(module) else { return 0 };
        for p in info.params.iter() {
            let Some(head) = p.solver.as_deref().and_then(written_head) else { continue };
            let found = self.names.resolve_kinds(Some(scope), head, crate::names::ANY_KIND, |_, _, _| false);
            let crate::names::NameRes::Found(origin) = found else { continue };
            let base = crate::names::split_qual(head).map_or(head, |(_, b)| b);
            if let Some(class) = self.traits.class(&crate::names::qkey(&origin, base)) {
                return class.ancestors.len();
            }
        }
        0
    }

    /// Does the global have a defaulted parameter: is it, as an evidence
    /// rule, a search rule (docs/native/facts-on-demand-design.md §3)? Read off the
    /// declaration's parameter table, so nothing new is stored in an image.
    pub(crate) fn is_search_rule(&self, global: &str) -> bool {
        self.names
            .global(global)
            .is_some_and(|info| info.params.iter().any(|p| p.default.is_some()))
    }

    /// Step 1b: answer the goal from a *child* dictionary in scope
    /// (docs/language/classes/traits-owner-dispatch-design.md §3).
    ///
    /// Owner-keyed dispatch builds its goal at the class that declared the
    /// member, so the dictionary the writer has in hand is routinely a
    /// descendant of the goal's class — `requires m: AddCommMonoid<G>` against
    /// a goal `AddSemigroup<G>`, at an **open** `G` where no registry entry and
    /// no synthesized parent global exist. Conversion cannot see through that:
    /// the two are different records.
    ///
    /// Returns the proposal, what the trace should call it, and the **child
    /// dictionary with its class type** — the provenance
    /// [`Self::resolve_goal_from`] hands a dispatched projection so that it can
    /// read the field out of the child instead of out of the assembled parent
    /// (`docs/language/classes/traits-named-upcast-design.md` §2). `None` is "nothing in scope
    /// upcasts", which costs one `tag_of` when the goal is not a class at all.
    fn scope_upcast(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        span: Span,
    ) -> Option<(Term, String, (Term, Type))> {
        let cind = self.tag_of(goal)?;
        if !cind.is_record {
            return None;
        }
        // By the tag's declaration, not the name: the goal's class may be a
        // parent the client never imported (`MonoidRel` under `Monoid`).
        let ckey = crate::names::qkey(&cind.scope.module, &cind.name);
        if !self.traits.has_class(&ckey) {
            return None;
        }
        // Innermost first, exactly as the exact pass: the two passes must not
        // disagree about which binder is nearer. Pre-check whether each entry's
        // unshifted type is even a descendant class of `ckey` BEFORE paying
        // for `shift_local` on its type or (for aliases) its proof term.
        for a in cx.scoped_instances.iter_inner() {
            if !self.is_descendant_class_ty(&a.ty, &cind.name, &ckey) {
                continue;
            }
            let by = (cx.names.len() - a.depth) as u32;
            let ty = a.ty.shift_local(by);
            let t = (*a.term).shift_local(by);
            if let Some(u) = self.upcast_from(cx, &cind, &ckey, goal, lvl, &t, &ty, &a.level, span)
            {
                let label = if a.name.starts_with('#') {
                    format!("anonymous (a `let instance`, upcast to `{}`)", cind.name)
                } else {
                    format!("{} (a `let instance`, upcast to `{}`)", a.name, cind.name)
                };
                return Some((u, label, (t, ty)));
            }
        }
        for pos in (0..cx.names.len()).rev() {
            if !self.is_descendant_class_ty(&cx.gamma.entries[pos].ty, &cind.name, &ckey) {
                continue;
            }
            let (t, ty, l) = self.local(cx, pos);
            if let Some(u) = self.upcast_from(cx, &cind, &ckey, goal, lvl, &t, &ty, &l, span) {
                return Some((
                    u,
                    format!("{} (upcast to `{}`)", &cx.names[pos], cind.name),
                    (t, ty),
                ));
            }
        }
        for a in cx.aliases.iter_inner() {
            if !self.is_descendant_class_ty(&a.ty, &cind.name, &ckey) {
                continue;
            }
            let by = (cx.names.len() - a.depth) as u32;
            let ty = a.ty.shift_local(by);
            let t = (*a.term).shift_local(by);
            if let Some(u) = self.upcast_from(cx, &cind, &ckey, goal, lvl, &t, &ty, &a.level, span)
            {
                return Some((
                    u,
                    format!("{} (a `let`, upcast to `{}`)", a.name, cind.name),
                    (t, ty),
                ));
            }
        }
        None
    }

    /// Shift-invariant nominal inductive/record tag of `t`, if directly visible
    /// either on the inline lowering or on a respelled `TyCodeFn` application.
    fn type_tag_id(&self, t: &Type) -> Option<u32> {
        self.tag_of(t).map(|i| i.tag).or_else(|| match t {
            Type::El { tm, .. } => match self.gen_app_of(tm) {
                Some((crate::gendefs::GenDef::TyCodeFn(tag), _)) => Some(tag),
                _ => match &**tm {
                    Term::GlobalTm { var, .. } => match self.gen_def_of(*var) {
                        Some(crate::gendefs::GenDef::TyCode(tag)) => Some(tag),
                        _ => None,
                    },
                    _ => None,
                },
            },
            _ => None,
        })
    }

    /// Unfold a committed global type-code application spine (up to a tiny
    /// step cap, without allocating) to see a rigid canonical code head or
    /// nominal inductive tag beneath `fn` abbreviations like `CauchySeq` or
    /// `EventuallyBelow`.
    fn el_global_head_and_tag(&self, tm: &Term) -> (Option<u8>, Option<u32>) {
        let mut apps = [false; 32];
        let mut len = 0usize;
        let mut cur = tm;
        for _ in 0..4 {
            loop {
                match cur {
                    Term::App { fun, .. } | Term::AppAt { fun, .. } => {
                        if len == apps.len() {
                            return (None, None);
                        }
                        apps[len] = false;
                        len += 1;
                        cur = fun;
                    }
                    Term::UApp { fun, .. } => {
                        if len == apps.len() {
                            return (None, None);
                        }
                        apps[len] = true;
                        len += 1;
                        cur = fun;
                    }
                    _ => break,
                }
            }
            if len == 0
                && let Some(h) = canonical_code_head(cur)
            {
                return (Some(h), None);
            }
            let Term::GlobalTm { var, .. } = cur else {
                return (None, None);
            };
            match self.gen_def_of(*var) {
                Some(crate::gendefs::GenDef::TyCode(tag)) if len == 0 => return (None, Some(tag)),
                Some(crate::gendefs::GenDef::TyCodeFn(tag)) => return (None, Some(tag)),
                _ => {}
            }
            let heather_kernel::term::GlobalRef::Const(abs) = var.view() else {
                return (None, None);
            };
            if (abs as usize) >= self.psi.consts() {
                return (None, None);
            }
            let Some(GlobalBinding::Tm { body: Some(body), .. }) = self.psi.bindings.get(abs as usize) else {
                return (None, None);
            };
            let mut body_cur: &Term = body;
            while len > 0 {
                let is_u = apps[len - 1];
                match (is_u, body_cur) {
                    (false, Term::Lam { body, .. }) => {
                        len -= 1;
                        body_cur = body;
                    }
                    (true, Term::ULam { body, .. }) => {
                        len -= 1;
                        body_cur = body;
                    }
                    _ => break,
                }
            }
            if len == 0
                && let Some(h) = canonical_code_head(body_cur)
            {
                return (Some(h), None);
            }
            cur = body_cur;
        }
        (None, None)
    }

    /// Shift-invariant rigid head and nominal inductive tag of `t`, unfolding
    /// committed `fn` type-code abbreviations under `Type::El` when neither is
    /// immediately visible on the surface.
    fn type_head_and_tag(&self, t: &Type) -> (Option<u8>, Option<u32>) {
        let h = rigid_type_head(t);
        let tag = self.type_tag_id(t);
        if h.is_some() || tag.is_some() {
            return (h, tag);
        }
        if let Type::El { tm, .. } = t {
            return self.el_global_head_and_tag(tm);
        }
        (None, None)
    }

    /// Cheap, shift-invariant pre-check: can `cand` ever be convertible to a
    /// goal with rigid head `goal_head` and optional inductive tag `goal_tag`?
    /// Returns `true` only when disjointness is guaranteed by WHNF injectivity.
    fn types_manifestly_disjoint(
        &self,
        cand: &Type,
        goal_head: Option<u8>,
        goal_tag: Option<u32>,
    ) -> bool {
        let (ch, ct) = self.type_head_and_tag(cand);
        if let (Some(ch), Some(gh)) = (ch, goal_head)
            && ch != gh
        {
            return true;
        }
        if let (Some(ct), Some(gt)) = (ct, goal_tag)
            && ct != gt
        {
            return true;
        }
        false
    }

    /// Cheap, shift-invariant pre-check for [`Self::upcast_from`]: whether
    /// `dict_ty`'s outer tag names a strict descendant class of `ckey`.
    fn is_descendant_class_ty(&self, dict_ty: &Type, cind_name: &str, ckey: &str) -> bool {
        let unspelled = self.unspell_here(dict_ty);
        let dict_ty = unspelled.as_ref().unwrap_or(dict_ty);
        let Some(dind) = self.tag_of(dict_ty) else {
            return false;
        };
        if dind.name == cind_name {
            return false;
        }
        let dkey = crate::names::qkey(&dind.scope.module, &dind.name);
        let Some(dinfo) = self.traits.class(&dkey) else {
            return false;
        };
        dinfo
            .ancestors
            .iter()
            .any(|r| self.key_of(&r.name).as_deref() == Some(ckey))
    }

    /// Could any local binder at `from_pos..` or any `let` alias in `cx`
    /// answer a class goal `(goal_head, goal_tag, cind, ckey)` directly or by
    /// upcast? If `false`, a resolution valid at `cx.gamma[0..from_pos]` stays
    /// unshadowed at `cx`.
    fn scope_may_answer_class(
        &self,
        cx: &Cx,
        from_pos: usize,
        goal_head: Option<u8>,
        goal_tag: Option<u32>,
        cind: &crate::inductive::Inductive,
        ckey: &str,
    ) -> bool {
        for pos in from_pos..cx.gamma.entries.len() {
            let ty = &cx.gamma.entries[pos].ty;
            if !self.types_manifestly_disjoint(ty, goal_head, goal_tag)
                || self.is_descendant_class_ty(ty, &cind.name, ckey)
            {
                return true;
            }
        }
        for a in cx.aliases.iter_inner() {
            if !self.types_manifestly_disjoint(&a.ty, goal_head, goal_tag)
                || self.is_descendant_class_ty(&a.ty, &cind.name, ckey)
            {
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_memo_hit(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        prefer: Option<&str>,
        goal_head: Option<u8>,
        goal_tag: Option<u32>,
        class_info: Option<&(Rc<crate::inductive::Inductive>, String)>,
        in_tactic: bool,
        up: &mut Option<(Term, Type)>,
    ) -> Option<Term> {
        let n = cx.gamma.entries.len();
        let mut cache_exact: Option<crate::attempt::ResolveMemoEntry> = None;
        let hit = {
            let memo = self.attempt.resolve_memo.borrow();
            let mut found = None;
            // Pass 1: exact-depth hits first (zero `shift_local`). For class
            // goals, also accept entries whose `aliases` spine is a shared
            // prefix of `cx.aliases` with no shadowing/descendant alias added
            // above it (e.g. sequential `let` lines inside `linarith`/`ring`).
            for e in memo.iter().rev() {
                if e.prefix_only
                    || e.tag != goal_tag
                    || e.level != *lvl
                    || e.prefer.as_deref() != prefer
                    || (class_info.is_none() && e.in_tactic != in_tactic)
                {
                    continue;
                }
                if e.prefix_gamma.entries.len() == n
                    && e.dicts.same(&cx.dicts)
                    && (e.aliases.same(&cx.aliases)
                        || (class_info.is_some() && cx.aliases.len() >= e.aliases.len()))
                    && e.goal == *goal
                    && e.prefix_gamma == cx.gamma
                    && (e.aliases.same(&cx.aliases)
                        || class_info.is_some_and(|(cind, ckey)| {
                            cx.aliases.all_above(&e.aliases, |a| {
                                self.types_manifestly_disjoint(&a.ty, goal_head, goal_tag)
                                    && !self.is_descendant_class_ty(&a.ty, &cind.name, ckey)
                            })
                        }))
                {
                    found = Some((e.term.clone(), e.up.clone(), e.deps.clone(), e.pending.clone()));
                    break;
                }
            }
            // Pass 2: prefix-strengthened class hits (only if exact-depth missed).
            if found.is_none()
                && let Some((cind, ckey)) = class_info
            {
                for e in memo.iter().rev() {
                    if !e.prefix_only
                        || e.tag != goal_tag
                        || e.level != *lvl
                        || e.prefer.as_deref() != prefer
                    {
                        continue;
                    }
                    let has_scope_base = !e.aliases.is_empty() || !e.dicts.is_empty();
                    if has_scope_base
                        && (cx.aliases.len() < e.aliases.len() || !e.dicts.same(&cx.dicts))
                    {
                        continue;
                    }
                    let m = e.prefix_gamma.entries.len();
                    if m > n {
                        continue;
                    }
                    if !e
                        .prefix_gamma
                        .entries
                        .iter()
                        .zip(cx.gamma.entries.iter())
                        .all(|(a, b)| a == b)
                    {
                        continue;
                    }
                    let shadowed = if !has_scope_base {
                        self.scope_may_answer_class(cx, m, goal_head, goal_tag, cind, ckey)
                    } else {
                        let binder_may = (m..n).any(|pos| {
                            let ty = &cx.gamma.entries[pos].ty;
                            !self.types_manifestly_disjoint(ty, goal_head, goal_tag)
                                || self.is_descendant_class_ty(ty, &cind.name, ckey)
                        });
                        binder_may
                            || !cx.aliases.all_above(&e.aliases, |a| {
                                self.types_manifestly_disjoint(&a.ty, goal_head, goal_tag)
                                    && !self.is_descendant_class_ty(&a.ty, &cind.name, ckey)
                            })
                    };
                    if shadowed {
                        continue;
                    }
                    let shift = (n - m) as u32;
                    let goal_matches = if shift == 0 {
                        e.goal == *goal
                    } else {
                        e.goal.shift_local(shift) == *goal
                    };
                    if !goal_matches {
                        continue;
                    }
                    let term = if shift == 0 { e.term.clone() } else { e.term.shift_local(shift) };
                    let up_val = if shift == 0 {
                        e.up.clone()
                    } else {
                        e.up.as_ref()
                            .map(|(t, ty)| (t.shift_local(shift), ty.shift_local(shift)))
                    };
                    if shift > 0 {
                        cache_exact = Some(crate::attempt::ResolveMemoEntry {
                            tag: goal_tag,
                            prefer: prefer.map(str::to_string),
                            in_tactic,
                            prefix_only: false,
                            prefix_gamma: cx.gamma.clone(),
                            aliases: cx.aliases.clone(),
                            dicts: cx.dicts.clone(),
                            goal: goal.clone(),
                            level: lvl.clone(),
                            term: term.clone(),
                            up: up_val.clone(),
                            deps: e.deps.clone(),
                            pending: e.pending.clone(),
                        });
                    }
                    found = Some((term, up_val, e.deps.clone(), e.pending.clone()));
                    break;
                }
            }
            found
        };
        let (term, up_val, deps, pending) = hit?;
        if let Some(exact) = cache_exact {
            self.attempt.resolve_memo.borrow_mut().push(exact);
        }
        if !deps.is_empty() {
            let mut dd = self.attempt.direct_dependencies.borrow_mut();
            for d in &deps {
                dd.insert(d.clone());
            }
            drop(dd);
            for d in &deps {
                if let Some((_, ckey)) = class_info {
                    self.record_import_instance(d, ckey);
                } else {
                    self.record_import_evidence(d, "");
                }
            }
        }
        if !pending.is_empty() {
            let mut queue = self.pass.pending_derived.borrow_mut();
            for item in pending {
                if !queue.iter().any(|existing| existing == &item) {
                    queue.push(item);
                }
            }
        }
        *up = up_val;
        Some(term)
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_memo_store(
        &self,
        cx: &Cx,
        goal: &Type,
        lvl: &Level,
        prefer: Option<&str>,
        goal_head: Option<u8>,
        goal_tag: Option<u32>,
        class_info: Option<&(Rc<crate::inductive::Inductive>, String)>,
        in_tactic: bool,
        term: &Term,
        up: Option<&(Term, Type)>,
        dep_mark: usize,
        pending_mark: usize,
    ) {
        let pad = self.global_padding();
        if pad > 0 {
            if heather_kernel::subst::global_var_bound_ty(&Rc::new(goal.clone())) != 0
                || heather_kernel::subst::global_var_bound_tm(&Rc::new(term.clone())) != 0
                || up.is_some_and(|(ut, uty)| {
                    heather_kernel::subst::global_var_bound_tm(&Rc::new(ut.clone())) != 0
                        || heather_kernel::subst::global_var_bound_ty(&Rc::new(uty.clone())) != 0
                })
                || cx.gamma.entries.iter().any(|e| heather_kernel::subst::global_var_bound_ty(&e.ty) != 0)
            {
                return;
            }
        }
        let deps = self.attempt.direct_dependencies.borrow().since(dep_mark);
        let pending: Vec<crate::lifetimes::PendingDerived> =
            self.pass.pending_derived.borrow()[pending_mark..].to_vec();
        let n = cx.gamma.entries.len();
        let mut prefix_entry = None;
        if let Some((cind, ckey)) = class_info {
            let mut drop = heather_kernel::subst::unused_innermost_ty(goal)
                .min(heather_kernel::subst::unused_innermost_tm(term));
            if let Some((ut, uty)) = up {
                drop = drop
                    .min(heather_kernel::subst::unused_innermost_tm(ut))
                    .min(heather_kernel::subst::unused_innermost_ty(uty));
            }
            let drop = (drop as usize).min(n);
            let m = n - drop;
            if !self.scope_may_answer_class(cx, m, goal_head, goal_tag, cind, ckey) {
                let (pre, g, t, u) = if drop == 0 {
                    (cx.gamma.clone(), Some(goal.clone()), Some(term.clone()), Some(up.cloned()))
                } else {
                    let pre = LocalCtx::from_vec(
                        heather_kernel::term::CtxBase::Nil,
                        (0..m).map(|i| cx.gamma.entries[i].clone()).collect(),
                    );
                    let drop_u32 = drop as u32;
                    let g = crate::unification::strengthen_ty(&pre, goal, drop_u32);
                    let t = crate::unification::strengthen_tm(&pre, term, drop_u32);
                    let u = match up {
                        Some((ut, uty)) => match (
                            crate::unification::strengthen_tm(&pre, ut, drop_u32),
                            crate::unification::strengthen_ty(&pre, uty, drop_u32),
                        ) {
                            (Some(ut), Some(uty)) => Some(Some((ut, uty))),
                            _ => None,
                        },
                        None => Some(None),
                    };
                    (pre, g, t, u)
                };
                if let (Some(g), Some(t), Some(u)) = (g, t, u) {
                    prefix_entry = Some(crate::attempt::ResolveMemoEntry {
                        tag: goal_tag,
                        prefer: prefer.map(str::to_string),
                        in_tactic,
                        prefix_only: true,
                        prefix_gamma: pre,
                        aliases: crate::spine::Spine::new(),
                        dicts: crate::spine::Spine::new(),
                        goal: g,
                        level: lvl.clone(),
                        term: t,
                        up: u,
                        deps: deps.clone(),
                        pending: pending.clone(),
                    });
                }
            } else if !cx.aliases.is_empty()
                && cx.aliases.iter().any(|a| {
                    !self.types_manifestly_disjoint(&a.ty, goal_head, goal_tag)
                        || self.is_descendant_class_ty(&a.ty, &cind.name, ckey)
                })
            {
                // A dictionary alias in `cx.aliases` may have answered the
                // class; record a single reusable base entry at `(cx.gamma,
                // cx.aliases, cx.dicts)` so later binder/alias extensions
                // reuse it without scanning exact-depth entries.
                prefix_entry = Some(crate::attempt::ResolveMemoEntry {
                    tag: goal_tag,
                    prefer: prefer.map(str::to_string),
                    in_tactic,
                    prefix_only: true,
                    prefix_gamma: cx.gamma.clone(),
                    aliases: cx.aliases.clone(),
                    dicts: cx.dicts.clone(),
                    goal: goal.clone(),
                    level: lvl.clone(),
                    term: term.clone(),
                    up: up.cloned(),
                    deps: deps.clone(),
                    pending: pending.clone(),
                });
            }
        }
        let mut memo = self.attempt.resolve_memo.borrow_mut();
        if let Some(pe) = prefix_entry {
            let dup = memo.iter().any(|e| {
                e.prefix_only
                    && e.tag == pe.tag
                    && e.level == pe.level
                    && e.prefer == pe.prefer
                    && e.aliases.same(&pe.aliases)
                    && e.dicts.same(&pe.dicts)
                    && e.prefix_gamma.entries.len() == pe.prefix_gamma.entries.len()
                    && e.goal == pe.goal
                    && e.prefix_gamma == pe.prefix_gamma
            });
            if !dup {
                memo.push(pe);
            }
        }
        memo.push(crate::attempt::ResolveMemoEntry {
            tag: goal_tag,
            prefer: prefer.map(str::to_string),
            in_tactic,
            prefix_only: false,
            prefix_gamma: cx.gamma.clone(),
            aliases: cx.aliases.clone(),
            dicts: cx.dicts.clone(),
            goal: goal.clone(),
            level: lvl.clone(),
            term: term.clone(),
            up: up.cloned(),
            deps,
            pending,
        });
    }

    /// One candidate for the upcast: is `dict_ty`'s class a descendant of the
    /// goal's, and if so does the canonical parent record built from it check?
    ///
    /// The record is assembled rather than projected, because at an open
    /// carrier there is nothing to project *from* — layer 1 §4.4 synthesizes a
    /// canonical parent per instance declaration, not per binder. So this is
    /// that same assembly (the parent record over the child's own components),
    /// with the dictionary bound as an unspellable `#` alias so the fields can
    /// be written as ordinary projections and go down the existing constructor
    /// path. Dependent law fields need no handling: `build_ctor` substitutes
    /// the earlier components into the later field types, and the components
    /// here are literally the dictionary's own.
    #[allow(clippy::too_many_arguments)]
    fn upcast_from(
        &self,
        cx: &Cx,
        cind: &crate::inductive::Inductive,
        ckey: &str,
        goal: &Type,
        lvl: &Level,
        dict: &Term,
        dict_ty: &Type,
        dict_lvl: &Level,
        span: Span,
    ) -> Option<Term> {
        let unspelled = self.unspell_here(dict_ty);
        let dict_ty = unspelled.as_ref().unwrap_or(dict_ty);
        let dind = self.tag_of(dict_ty)?;
        if dind.name == cind.name {
            return None; // the exact pass already had its chance
        }
        let dkey = crate::names::qkey(&dind.scope.module, &dind.name);
        let dinfo = self.traits.class(&dkey)?;
        let mut tcx = cx.clone();
        tcx.aliases.push(Rc::new(crate::Alias {
            name: "#dict".into(),
            depth: cx.names.len(),
            term: Rc::new(dict.clone()),
            ty: dict_ty.clone(),
            level: dict_lvl.clone(),
            skel: None,
            spliced: None,
            shifted: Default::default(),
        }));
        // A class may now contain the same ancestor at several tagged fibers.
        // Try each matching path; the expected goal (including its index)
        // remains the final authority over which one is the requested parent.
        for ancestor in dinfo
            .ancestors
            .iter()
            .filter(|r| self.key_of(&r.name).as_deref() == Some(ckey))
        {
            let mut source = Expr {
                kind: ExprKind::Var("#dict".into()),
                span,
            };
            for component in &ancestor.path {
                source = Expr {
                    kind: ExprKind::Dot {
                        recv: Box::new(source),
                        name: component.clone(),
                        tyargs: Vec::new(),
                        args: None,
                        named: Vec::new(),
                    },
                    span,
                };
            }
            let mark = SearchMark::of(self);
            let (acx, recv_expr) = if ancestor.path.is_empty() {
                (tcx.clone(), source)
            } else {
                // Elaborate the ancestor sub-dictionary path once and bind it
                // as an unspellable alias so every field of `cind` projects
                // off it directly instead of re-projecting the whole path per field.
                let Ok((src_tm, src_ty, src_lvl)) = self.elab_infer(&tcx, &source) else {
                    mark.rollback(self);
                    continue;
                };
                let mut acx = tcx.clone();
                acx.aliases.push(Rc::new(crate::Alias {
                    name: "#source".into(),
                    depth: cx.names.len(),
                    term: Rc::new(src_tm),
                    ty: src_ty,
                    level: src_lvl,
                    skel: None,
                    spliced: None,
                    shifted: Default::default(),
                }));
                (acx, Expr { kind: ExprKind::Var("#source".into()), span })
            };
            let mut args = Vec::with_capacity(cind.ctors[0].fields.len());
            for (n, _) in &cind.ctors[0].fields {
                args.push(Expr {
                    kind: ExprKind::Dot {
                        recv: Box::new(recv_expr.clone()),
                        name: n.clone()?,
                        tyargs: Vec::new(),
                        args: None,
                        named: Vec::new(),
                    },
                    span,
                });
            }
            let Ok(t) = self.build_ctor(&acx, cind, 0, &args, goal, lvl, span) else {
                mark.rollback(self);
                continue;
            };
            // The gate every proposal passes (design §4.4). In particular it
            // distinguishes two paths to one operation-indexed class.
            if self.checks_at(cx, &t, goal, lvl) {
                return Some(t);
            }
            mark.rollback(self);
        }
        None
    }
}

impl Elaborator {
    /// [`Resolution::conv_here`] for consumers outside this module — the value-slot
    /// ladder's carrier test (`docs/language/classes/operation-indexed-classes-design.md` §5).
    pub(crate) fn conv_types(&self, cx: &Cx, ty: &Type, goal: &Type, lvl: &Level) -> bool {
        Resolution(self).conv_here(cx, ty, goal, lvl)
    }
}

impl Resolution<'_> {
    /// Is `ty` the goal type, here? Conversion, in the use site's context.
    fn conv_here(&self, cx: &Cx, ty: &Type, goal: &Type, lvl: &Level) -> bool {
        stats::time_kernel(|| {
            self.goal_oracle()
                .convert_type(&cx.gamma, Layer::Prog, ty, goal, lvl)
                .is_ok()
        })
    }

    /// The kernel, at the goal type (design §4.4). Selection by trial is only
    /// a function of the goal because this runs on every proposal.
    fn checks_at(&self, cx: &Cx, t: &Term, goal: &Type, lvl: &Level) -> bool {
        let psi = self.goal_psi();
        stats::time_kernel(|| {
            typing::check_term(&psi, 0, Layer::Code, &cx.gamma, t, goal, lvl, self.policy.fuel).is_ok()
        })
    }

    // -- the canonical derived table (design §8) ----------------------------

    /// A reference to the already-minted derivation of this goal, if there is
    /// one. Keyed by conversion, which is the right notion of "the same goal"
    /// and needs no encoding of a kernel type (design §9.2).
    /// Conversion under [`DERIVED_LOOKUP_FUEL`]: the table's notion of "the
    /// same goal", with an inconclusive answer counted as "not".
    fn derived_conv(&self, cx: &Cx, ty: &Type, goal: &Type, lvl: &Level) -> bool {
        stats::time_kernel(|| {
            oracle::SemanticOracle::in_world(self.goal_psi(), self.policy.fuel.min(DERIVED_LOOKUP_FUEL))
                .convert_type(&cx.gamma, Layer::Prog, ty, goal, lvl)
                .is_ok()
        })
    }

    fn record_derived_import_usage(&self, d: &DerivedInst, goal: &Type) {
        let class_key = self
            .tag_of(goal)
            .map(|ind| crate::names::qkey(&ind.scope.module, &ind.name))
            .unwrap_or_default();
        self.record_import_instance(&d.name, &class_key);
        if let Some((_, body)) = NameLookup(self).global_body_at(d.abs as usize) {
            for abs in heather_kernel::subst::global_positions_tm(&body, d.abs as usize) {
                if let Some(g) = self.names.global_name_at(abs as u32) {
                    self.record_import_instance(g, &class_key);
                }
            }
        }
    }

    /// Whether a cached canonical derivation `d` relies exclusively on
    /// instances that are visible and unambiguous in the active scope.
    fn derived_visible(&self, d: &DerivedInst) -> bool {
        let Some((_, body)) = NameLookup(self).global_body_at(d.abs as usize) else {
            return self
                .names
                .global_name_at(d.abs)
                .and_then(|g| crate::names::split_qual(g).map(|(m, _)| m))
                .is_none_or(|owner| {
                    self.instance_visible_in_active_scope(owner, heather_syntax::Visibility::Public)
                });
        };
        for abs in heather_kernel::subst::global_positions_tm(&body, d.abs as usize) {
            let Some(g) = self.names.global_name_at(abs as u32) else {
                continue;
            };
            if let Some((ikey, vis)) = self.traits.instance_entry_by_global(g) {
                let owner = crate::names::split_qual(g).map(|(m, _)| m).unwrap_or("");
                if !self.instance_visible_in_active_scope_for_class(owner, vis, &ikey.0) {
                    return false;
                }
                let visible_at_key = self.traits.visible_instances_at(ikey, |o, v| {
                    self.instance_visible_in_active_scope_for_class(o, v, &ikey.0)
                });
                if visible_at_key.len() > 1 {
                    return false;
                }
            }
        }
        true
    }

    fn derived_hit(
        &self,
        cx: &Cx,
        goal: &Type,
        prefer: Option<&str>,
        goal_head: Option<u8>,
        goal_tag: Option<u32>,
    ) -> Option<Term> {
        let d = self
            .traits
            .derived()
            .iter()
            .filter(|d| {
                !is_open_head(d.head.as_deref())
                    && heads_may_agree(d.head.as_deref(), prefer)
                    && !self.types_manifestly_disjoint(&d.ty, goal_head, goal_tag)
            })
            .find(|d| self.derived_conv(cx, &d.ty, goal, &d.level) && self.derived_visible(d))?;
        self.record_derived_import_usage(d, goal);
        Some(self.derived_ref(d.abs))
    }

    /// [`Self::derived_hit`] for a merged class's assembly (step 2b), at the
    /// goal's applied spelling and in the goal world: a table entry names
    /// committed definitions only, so it reads the same there. A tactic's
    /// certificate is elaborated with goals in flight, which is where
    /// nearly every such call is.
    fn joined_hit(&self, cx: &Cx, spelled: &Type, prefer: Option<&str>) -> Option<Term> {
        let spelled_head = rigid_type_head(spelled);
        let spelled_tag = self.type_tag_id(spelled);
        let d = self
            .traits
            .derived()
            .iter()
            .filter(|d| {
                !is_open_head(d.head.as_deref())
                    && heads_may_agree(d.head.as_deref(), prefer)
                    && !self.types_manifestly_disjoint(&d.ty, spelled_head, spelled_tag)
            })
            .find(|d| self.derived_conv(cx, &d.ty, spelled, &d.level) && self.derived_visible(d))?;
        self.record_derived_import_usage(d, spelled);
        Some(self.derived_ref(d.abs))
    }

    /// Queue a merged class's assembly for the canonical table. Unlike
    /// [`Self::record_derived`] it accepts a goal met with goals in flight:
    /// the type is read out of the goal world (its committed globals
    /// renumbered down past the arena, refused if it mentions a goal) and
    /// out of the call's Γ (refused if it mentions a local), so the mint
    /// re-runs the search in the empty context of the committed Ψ.
    fn record_joined(&self, cx: &Cx, spelled: &Type, lvl: &Level, prefer: Option<&str>) {
        if !matches!(cx.gamma.base, heather_kernel::term::CtxBase::Nil) {
            return;
        }
        let n = cx.gamma.entries.len() as u32;
        let Some(local) = crate::unification::strengthen_ty(&LocalCtx::nil(), spelled, n) else {
            return;
        };
        let Some(closed) = below_goals_ty(&local, self.global_padding()) else {
            return;
        };
        if !self.type_is_closed(&closed, lvl) {
            return;
        }
        let mut pending = self.pass.pending_derived.borrow_mut();
        if pending.iter().any(|(t, l, head, open)| {
            open.is_none() && heads_may_agree(head.as_deref(), prefer) && self.derived_conv(&Cx::empty(), t, &closed, l)
        }) {
            return;
        }
        pending.push((closed, lvl.clone(), prefer.map(str::to_string), None));
    }

    /// `f`'s answer at this scope and carrier, from [`Memos::scope_memo`]
    /// when the same scope asked before. For a tactic's reading of a class
    /// carrier that it elaborates from generated source; only an answer is
    /// kept, and the memo holds the last few scopes.
    ///
    /// [`Memos::scope_memo`]: crate::lifetimes::Memos::scope_memo
    pub(crate) fn scope_memo<T: Clone + Send + Sync + 'static>(
        &self,
        cx: &Cx,
        carrier: &Type,
        which: &'static str,
        f: impl FnOnce() -> Option<T>,
    ) -> Option<T> {
        const KEEP: usize = 8;
        let psi = self.psi.bindings.len() as u32;
        let pad = self.global_padding();
        let hit = self.memos.scope_memo.borrow().iter().find_map(|m| {
            (m.which == which
                && m.psi == psi
                && m.pad == pad
                && m.aliases.same(&cx.aliases)
                && m.dicts.same(&cx.dicts)
                && m.gamma == cx.gamma
                && m.carrier == *carrier)
                .then(|| m.value.downcast_ref::<T>().cloned())
                .flatten()
        });
        if hit.is_some() {
            return hit;
        }
        let value = f()?;
        let mut memo = self.memos.scope_memo.borrow_mut();
        if memo.len() >= KEEP {
            memo.remove(0);
        }
        memo.push(crate::lifetimes::ScopeMemo {
            which,
            psi,
            pad,
            gamma: cx.gamma.clone(),
            aliases: cx.aliases.clone(),
            dicts: cx.dicts.clone(),
            carrier: carrier.clone(),
            value: std::sync::Arc::new(value.clone()),
        });
        Some(value)
    }

    /// Queue an **open** derivation: a class dictionary found at a class
    /// carrier, by upcast from a dictionary in scope (step 1b) or by a merged
    /// class's assembly (step 2b). Neither is closed, so the canonical table
    /// cannot take it; but both are built from the context's *prefix* alone
    /// (the section's carrier, its operations, its dictionary), and every
    /// item of that section repeats them. So the answer is abstracted over
    /// the shortest prefix of Γ that its goal and its value live in, and
    /// minted between items as one global of type `Π prefix. goal`; a later
    /// item with the same prefix reads it as that global applied to its own
    /// prefix variables ([`Self::open_hit`]). An assembled record is dozens of
    /// fields of projections, checked by the kernel at each use and carried
    /// in the proof term at each use; the application is a few nodes.
    ///
    /// The value is stored rather than re-searched, because a merged class's
    /// parents can come out of a `let` in scope (a tactic's certificate
    /// binds the integers it needs) that an empty context would not have.
    /// The mint checks it in the empty context; a failure costs sharing,
    /// never correctness.
    fn record_open(&self, cx: &Cx, goal: &Type, lvl: &Level, term: &Term) {
        if self.under_quotation() || !matches!(cx.gamma.base, heather_kernel::term::CtxBase::Nil) {
            return;
        }
        if matches!(goal, Type::Pi { .. }) {
            return; // the telescope must end at the goal (`open_telescope`)
        }
        let Some(ind) = self.tag_of(goal) else { return };
        let head = format!("{OPEN_HEAD}{}", crate::names::qkey(&ind.scope.module, &ind.name));
        let n = cx.gamma.entries.len() as u32;
        let prefix = |m: u32| {
            LocalCtx::from_vec(
                heather_kernel::term::CtxBase::Nil,
                (0..m as usize).map(|i| cx.gamma.entries[i].clone()).collect(),
            )
        };
        let fits = |m: u32| {
            let pre = prefix(m);
            let ty = crate::unification::strengthen_ty(&pre, goal, n - m)?;
            let tm = crate::unification::strengthen_tm(&pre, term, n - m)?;
            Some((ty, tm))
        };
        // The shortest prefix: read directly off the 60-bit `uses` mask when
        // possible, falling back to binary search only past 60 unused binders.
        let unused = heather_kernel::subst::unused_innermost_ty(goal)
            .min(heather_kernel::subst::unused_innermost_tm(term));
        let m = if unused == u32::MAX {
            0
        } else if unused < 60 || n <= 60 {
            n.saturating_sub(unused)
        } else {
            let (mut lo, mut hi) = (0u32, n.saturating_sub(60));
            while lo < hi {
                let mid = (lo + hi) / 2;
                if fits(mid).is_some() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            lo
        };
        if m == 0 {
            return; // closed: the canonical table's business
        }
        let Some((ty, tm)) = fits(m) else { return };
        let pad = self.global_padding();
        let (Some(ty), Some(tm)) = (below_goals_ty(&ty, pad), below_goals_tm(&tm, pad)) else {
            return;
        };
        let mut binders = Vec::with_capacity(m as usize);
        for i in 0..m as usize {
            let e = &cx.gamma.entries[i];
            let Some(t) = below_goals_ty(&e.ty, pad) else { return };
            binders.push((Rc::new(t), e.level.clone()));
        }
        let (mut ty, mut tm, mut level) = (ty, tm, lvl.clone());
        for (dom, dom_level) in binders.into_iter().rev() {
            tm = Term::Lam {
                dom_level: dom_level.clone(),
                cod_level: level.clone(),
                dom: Rc::clone(&dom),
                body: Rc::new(tm),
            };
            ty = Type::Pi { dom_level: dom_level.clone(), cod_level: level.clone(), dom, cod: Rc::new(ty) };
            level = Level::max(dom_level, level);
        }
        let mut pending = self.pass.pending_derived.borrow_mut();
        if pending.iter().any(|(t, _, h, open)| open.is_some() && h.as_deref() == Some(head.as_str()) && *t == ty) {
            return;
        }
        pending.push((ty, level, Some(head), Some(tm)));
    }

    /// Step 1a: a minted open derivation ([`Self::record_open`]) whose
    /// telescope is a prefix of Γ and whose goal, under it, is this one —
    /// the innermost such prefix, as step 1b takes the innermost dictionary.
    /// When the prefix ends in a dictionary of a descendant class, that is
    /// the answer's provenance, as step 1b reports it.
    fn open_hit(&self, cx: &Cx, goal: &Type, lvl: &Level) -> Option<(Term, String, Option<(Term, Type)>)> {
        if self.under_quotation() || !matches!(cx.gamma.base, heather_kernel::term::CtxBase::Nil) {
            return None;
        }
        let ind = self.tag_of(goal)?;
        if !ind.is_record {
            return None;
        }
        let ckey = crate::names::qkey(&ind.scope.module, &ind.name);
        let head = format!("{OPEN_HEAD}{ckey}");
        let n = cx.gamma.entries.len() as u32;
        let mut best: Option<(u32, u32)> = None;
        for d in self.traits.derived().iter().filter(|d| d.head.as_deref() == Some(head.as_str())) {
            // An entry names committed definitions only: it reads the same
            // under the goals in flight.
            let (doms, cod) = open_telescope(&d.ty);
            let m = doms.len() as u32;
            if m == 0 || m > n || best.is_some_and(|(_, b)| b >= m) {
                continue;
            }
            if !doms.iter().enumerate().all(|(i, dom)| *cx.gamma.entries[i].ty == ***dom) {
                continue;
            }
            if self.derived_conv(cx, &cod.shift_local(n - m), goal, lvl) {
                best = Some((d.abs, m));
            }
        }
        let (abs, m) = best?;
        let mut t = self.derived_ref(abs);
        for i in 0..m {
            t = Term::AppAt { fun: Rc::new(t), arg: Rc::new(Term::Var(heather_kernel::term::LocalVar(n - 1 - i))) };
        }
        let pos = (m - 1) as usize;
        let (dict, dict_ty, _) = self.local(cx, pos);
        let src = self
            .tag_of(&dict_ty)
            .filter(|dind| dind.name != ind.name)
            .and_then(|dind| self.traits.class(&crate::names::qkey(&dind.scope.module, &dind.name)))
            .filter(|dinfo| dinfo.ancestors.iter().any(|a| self.key_of(&a.name).as_deref() == Some(ckey.as_str())))
            .map(|_| (dict, dict_ty));
        let who = format!("{} (derived `{}` over the context's first {m})", &cx.names[pos], ind.name);
        Some((t, who, src))
    }

    /// Is `t` an open derivation applied to its prefix ([`Self::open_hit`]):
    /// a dictionary built from its arguments, which a structural matcher
    /// should compare by conversion rather than spine by spine?
    pub(crate) fn is_open_app(&self, t: &Term) -> bool {
        let Term::GlobalTm { var, .. } = crate::spelling::app_spine(t).0 else { return false };
        let Some(abs) = self.global_abs_of(*var) else { return false };
        self.traits.derived().iter().any(|d| d.abs as usize == abs && is_open_head(d.head.as_deref()))
    }

    /// Is `t` any derived class dictionary (either an open derivation `#openN`
    /// or a closed derived dictionary `#derivedN`)?
    pub(crate) fn is_derived_app(&self, t: &Term) -> bool {
        let Term::GlobalTm { var, .. } = crate::spelling::app_spine(t).0 else { return false };
        let Some(abs) = self.global_abs_of(*var) else { return false };
        self.traits.derived().iter().any(|d| d.abs as usize == abs)
    }

    /// `t` when it is an open derivation applied to its prefix
    /// ([`Self::open_hit`]): the minted body instantiated at the arguments,
    /// i.e. the record the derivation assembled, read where `t` stands. For a
    /// syntactic reader of dictionary fields (`ring`'s atoms), which a
    /// reference hides behind a δ step; `None` for anything else.
    pub(crate) fn unfold_open_app(&self, t: &Term) -> Option<Term> {
        let (head, args) = crate::spelling::app_spine(t);
        let Term::GlobalTm { var, .. } = head else { return None };
        let abs = self.global_abs_of(*var)? as u32;
        if !self.traits.derived().iter().any(|d| d.abs == abs && is_open_head(d.head.as_deref())) {
            return None;
        }
        let (_, body) = NameLookup(self).global_body_at(abs as usize)?;
        // Scoped in its prefix of Ψ; rescoped as `resolve` rescopes a
        // global's type, by the reference's own distance.
        let mut inner: Term = body.shift_global(var.rescope());
        let mut m = 0;
        while let Term::Lam { body, .. } = inner {
            inner = (*body).clone();
            m += 1;
        }
        if m != args.len() {
            return None;
        }
        let delta = LocalSubst {
            tail: SubstTail::Empty,
            terms: args.iter().map(|a| Rc::clone(a)).collect(),
        };
        Some(inner.apply_local(&delta))
    }
}

impl ResolutionMut<'_> {
    /// Mint one open derivation ([`Resolution::record_open`]): `ty` is the closed
    /// `Π prefix. goal` and `body` the λ over the same binders.
    fn mint_open(&mut self, ty: &Type, lvl: &Level, body: &Term, head: Option<&str>) {
        if self
            .traits
            .derived()
            .iter()
            .any(|d| d.head.as_deref() == head && d.ty == *ty)
        {
            return;
        }
        let name = format!("#open{}", self.traits.derived().len());
        if !self.mint_passes(&name, ty, lvl, body) {
            return;
        }
        let abs = self.psi.bindings.len() as u32;
        self.psi.commit(GlobalBinding::Tm {
            ctx: LocalCtx::nil(),
            layer: Layer::Code,
            ty: Rc::new(ty.clone()),
            level: lvl.clone(),
            // A `fn`, as a closed derivation is: a field is read off it by
            // unfolding.
            body: Some(Rc::new(body.clone())),
        });
        let derived = DerivedInst {
            name,
            abs,
            ty: ty.clone(),
            level: lvl.clone(),
            head: head.map(str::to_string),
        };
        DeltasMut(self).semantic_commit_derived(derived);
        self.refresh_delta_psi();
    }
}

impl Resolution<'_> {
    /// `u^δ` for a minted global, the same construction [`Elaborator::resolve`]
    /// makes for a written name: a committed binding is a constant, and a
    /// closed statement's delayed substitution is the empty map out of the
    /// current Γ.
    fn derived_ref(&self, abs: u32) -> Term {
        if let Some(key) = self.names.global_name_at(abs) {
            self.attempt
                .direct_dependencies
                .borrow_mut()
                .insert(key.to_string());
        }
        let var = GlobalVar::constant(abs);
        Term::GlobalTm {
            var,
            subst: LocalSubst {
                tail: SubstTail::Empty,
                terms: vec![],
            },
        }
    }

    /// Record that this goal deserves a canonical global. Minting itself
    /// cannot happen here — Ψ must not grow while a declaration is being
    /// elaborated (design §8) — so the goal is queued and the *item* is
    /// re-elaborated once the queue is drained.
    ///
    /// Two narrowings, both stated in the design: only a goal reached through
    /// the registry (this is called from that branch alone), and only while no
    /// goals are in flight (`goal_base == 0`), which is what keeps the queued
    /// type in a world the mint can still read.
    ///
    /// `prefer` travels with the goal: the mint re-runs the search in the
    /// empty context, and the head that ordered the first search is what
    /// keeps the second from building the general candidates first.
    fn record_derived(&self, goal: &Type, lvl: &Level, prefer: Option<&str>) {
        if self.global_padding() != 0 || !self.type_is_closed(goal, lvl) {
            return;
        }
        let mut pending = self.pass.pending_derived.borrow_mut();
        if pending.iter().any(|(t, l, head, open)| {
            open.is_none()
                && heads_may_agree(head.as_deref(), prefer)
                && self.derived_conv(&Cx::empty(), t, goal, l)
        }) {
            return;
        }
        pending.push((
            goal.clone(),
            lvl.clone(),
            prefer.map(str::to_string),
            None,
        ));
    }

    /// Is this type closed? Asked of the kernel, in the empty context — the
    /// honest test, and the one the mint has to pass anyway.
    fn type_is_closed(&self, goal: &Type, lvl: &Level) -> bool {
        stats::time_kernel(|| {
            typing::check_type(
                &self.psi,
                0,
                Layer::Prog,
                &LocalCtx::nil(),
                goal,
                lvl,
                self.policy.fuel,
            )
            .is_ok()
        })
    }
}

impl ResolutionMut<'_> {
    /// May `body : ty` be minted at the end of Ψ? The gate's pair, a closed
    /// statement in the empty context and the body against it, asked through
    /// the gate's oracle as every other bodied binding's is (`gate.rs`). So a
    /// verdict about a mint is kept as any other is: a later elaboration of
    /// the module, or a replay of its image, finds it and does not ask the
    /// kernel again (`issues/first-replay-rechecks-what-the-build-checked.md`).
    ///
    /// A derivation that reached into a scope is not closed, and the kernel
    /// is what says so. A refusal mints nothing and is no error; the oracle
    /// is told the question is dead.
    fn mint_passes(&mut self, name: &str, ty: &Type, lvl: &Level, body: &Term) -> bool {
        let empty = LocalCtx::nil();
        let item = crate::gate::GateItem {
            name,
            ctx: &empty,
            ty,
            level: lvl,
            body,
            opaque: false,
            layer: Layer::Code,
            lands_in_psi: true,
        };
        let gate = self.policy.gate.clone();
        if gate.as_ref().is_some_and(|g| g.admits(&self.psi, &item)) {
            return true;
        }
        // Whatever sealed proofs the statement or the body open are part of
        // what the verdict is about (`KernelGate::accepted`).
        let recording = heather_kernel::unseal::Recording::start();
        let glued_recording = heather_kernel::withheld::Recording::start();
        let passes = stats::time_kernel(|| {
            typing::check_type(&self.psi, 0, Layer::Prog, &empty, ty, lvl, self.policy.fuel).is_ok()
                && typing::check_term(&self.psi, 0, Layer::Code, &empty, body, ty, lvl, self.policy.fuel).is_ok()
        });
        let unsealed = recording.finish();
        let glued = glued_recording.finish();
        if let Some(g) = &gate {
            match passes {
                true => g.accepted(&self.psi, &item, &unsealed, &glued),
                false => g.abandon(&self.psi),
            }
        }
        passes
    }

    /// Drain the pending queue, minting one Ψ global per derivation
    /// (design §8). Called **between items**, where Ψ may grow.
    ///
    /// Deliberately not a restart: the item that discovered a derivation has
    /// already inlined its copy, and re-elaborating it to make it reference
    /// the global instead would cost a whole second elaboration of every item
    /// that resolves anything new. So the *first* use site of a derivation
    /// inlines it and every later one references the mint — which is what the
    /// canonical table is for (one value, reached by name), one use site
    /// later than the record's wording suggests.
    ///
    /// Order is the order recorded, which is innermost-first (a subgoal's
    /// derivation completes inside its parent's), so a derived parent
    /// references its derived children instead of inlining them.
    pub(crate) fn mint_pending(&mut self) {
        // A mint resolves, and resolving can discover further derivations, so
        // the queue is drained to fixpoint rather than once. It is finite: a
        // mint either registers a table entry (and the goal that produced it
        // now hits) or fails and is dropped.
        for _ in 0..MAX_DEPTH {
            let pending: Vec<crate::lifetimes::PendingDerived> =
                std::mem::take(&mut self.pass.pending_derived.borrow_mut());
            if pending.is_empty() {
                return;
            }
            for (goal, lvl, prefer, open) in pending {
                // A queued goal was read out of the goal world into the
                // committed Ψ, where a reference is a constant: the globals
                // the item pushed since do not move it.
                debug_assert!(goal.shift_global(1) == goal, "a queued derivation mentions a global variable");
                match open {
                    None => self.mint_one(&goal, &lvl, prefer.as_deref()),
                    Some(body) => self.mint_open(&goal, &lvl, &body, prefer.as_deref()),
                }
            }
        }
        self.pass.pending_derived.borrow_mut().clear();
    }

    fn mint_one(&mut self, goal: &Type, lvl: &Level, prefer: Option<&str>) {
        let cx = Cx::empty();
        let res = Resolution(self);
        if res.derived_hit(&cx, goal, prefer, rigid_type_head(goal), res.type_tag_id(goal)).is_some() {
            return;
        }
        let mut tr = Vec::new();
        let span = Span { start: 0, end: 0 };
        let Some(term) =
            self.resolve_goal(&cx, goal, lvl, "a derived instance", prefer, span, &mut tr)
        else {
            return;
        };
        // A derivation that reached into a scope is not a global; a goal that
        // is not closed has no statement. Both are asked of the kernel rather
        // than tracked, and a failure costs sharing, never correctness.
        let name = format!("#derived{}", self.traits.derived().len());
        if !self.mint_passes(&name, goal, lvl, &term) {
            return;
        }
        let abs = self.psi.bindings.len() as u32;
        self.psi.commit(GlobalBinding::Tm {
            ctx: LocalCtx::nil(),
            layer: Layer::Code,
            ty: Rc::new(goal.clone()),
            level: lvl.clone(),
            // A `fn`, not a `theorem`: the whole point of the canonical name
            // is that "which multiplication is this" is answered by unfolding
            // it (record §6.1).
            body: Some(Rc::new(term)),
        });
        let derived = DerivedInst {
            name,
            abs,
            ty: goal.clone(),
            level: lvl.clone(),
            head: prefer.map(str::to_string),
        };
        DeltasMut(self).semantic_commit_derived(derived);
        self.refresh_delta_psi();
    }
}

/// The name a written solver type is headed by: `OrderedField` in a
/// section's constraint binder `OrderedField(A)(≈, <, …)`.
fn written_head(ty: &heather_syntax::Ty) -> Option<&str> {
    fn expr_head(e: &Expr) -> Option<&str> {
        match &e.kind {
            ExprKind::Var(name) => Some(name),
            ExprKind::App { head, .. } | ExprKind::TyApp { head, .. } => expr_head(head),
            _ => None,
        }
    }
    match &ty.kind {
        TyKind::Named { name, .. } => Some(name),
        TyKind::OfExpr(e) => expr_head(e),
        _ => None,
    }
}

/// [`Resolution::rule_clashes`]'s match of one rule argument against one
/// goal argument. `assigned` holds the binders already set to a goal local,
/// as (binder, local index).
fn pattern_clashes(rule: &Term, goal: &Term, binders: u32, assigned: &mut Vec<(u32, u32)>) -> bool {
    let (rh, rargs) = crate::spelling::app_spine(rule);
    let Term::Var(rv) = rh else {
        return false;
    };
    if rv.0 >= binders {
        return false;
    }
    let (gh, gargs) = crate::spelling::app_spine(goal);
    // An applied binder (a class operation, `x + y`) against a bare local:
    // only a higher-order solution would fit, and the rule's operation is
    // pinned by its dictionary.
    if !rargs.is_empty() && gargs.is_empty() && matches!(gh, Term::Var(_)) {
        return true;
    }
    if !rargs.is_empty() && rargs.len() != gargs.len() {
        return false;
    }
    let target = if rargs.is_empty() { goal } else { gh };
    if let Term::Var(gv) = target {
        match assigned.iter().find(|(b, _)| *b == rv.0) {
            Some((_, prev)) if *prev != gv.0 => return true,
            Some(_) => {}
            None => assigned.push((rv.0, gv.0)),
        }
    } else if !rargs.is_empty() {
        return false;
    }
    rargs.iter().zip(&gargs).any(|(r, g)| pattern_clashes(r, g, binders, assigned))
}

/// A qualified key without its module, for a trace line: `Nat::Lt`.
fn short_name(key: &str) -> &str {
    key.split_once("::").map_or(key, |(_, rest)| rest)
}

/// The head of an evidence rule's or a goal's argument: the global it is an
/// application of, or the Nat, pair or sum constructor it is, `None` where it
/// is a variable or anything else. Only a prefilter reads it.
fn argument_head(t: &Term, name_of: &dyn Fn(GlobalVar) -> Option<String>) -> Option<String> {
    let (head, _) = crate::spelling::app_spine(t);
    match head {
        Term::GlobalTm { var, .. } => name_of(*var),
        Term::Zero => Some("#zero".into()),
        Term::Succ(_) => Some("#succ".into()),
        Term::NatLit(n) => Some(if n.is_zero() { "#zero" } else { "#succ" }.into()),
        // A record or sum value written out: no rule about an application
        // of a global fits it without unfolding that global, which the
        // prefilter does not do (a literal `Rat(2, 1)` would otherwise try
        // every rule about products, powers and inverses).
        Term::Pair { .. } | Term::PairAt { .. } => Some("#pair".into()),
        Term::Inl { .. } | Term::InlAt { .. } => Some("#inl".into()),
        Term::Inr { .. } | Term::InrAt { .. } => Some("#inr".into()),
        _ => None,
    }
}

/// The arguments of a relation application, in [`proposition_key`]'s order.
fn proposition_args(ty: &Type) -> Vec<&Rc<Term>> {
    match ty {
        Type::El { tm, .. } => crate::spelling::app_spine(tm).1,
        _ => Vec::new(),
    }
}

/// A proposition as an evidence-rule key: the qualified name of its relation
/// (the head global of `El(R a₁ … aₙ)`) and the head of each argument.
pub(crate) fn proposition_key(
    ty: &Type,
    name_of: &dyn Fn(GlobalVar) -> Option<String>,
) -> Option<(String, Vec<Option<String>>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let (head, args) = crate::spelling::app_spine(tm);
    let Term::GlobalTm { var, .. } = head else {
        return None;
    };
    let relation = name_of(*var)?;
    let heads = args.iter().map(|a| argument_head(a, name_of)).collect();
    Some((relation, heads))
}

/// Symbol count and per-binder variable occurrences of a premise or
/// conclusion, for an evidence rule's termination check. Binders are numbered
/// from the outside of the rule's telescope, so a premise and the conclusion,
/// which sit under different numbers of them, compare.
struct Measure {
    size: usize,
    occurrences: std::collections::BTreeMap<u32, usize>,
}

impl Measure {
    fn of(ty: &Type, under: u32) -> Measure {
        let mut m = Measure { size: 0, occurrences: Default::default() };
        m.ty(ty, under);
        m
    }

    fn ty(&mut self, ty: &Type, under: u32) {
        match ty {
            Type::El { tm, .. } => self.term(tm, under),
            Type::Pi { dom, cod, .. } => {
                self.size += 1;
                self.ty(dom, under);
                self.ty(cod, under + 1);
            }
            Type::Sigma { fst, snd, .. } => {
                self.size += 1;
                self.ty(fst, under);
                self.ty(snd, under + 1);
            }
            Type::Sum { lhs, rhs, .. } => {
                self.size += 1;
                self.ty(lhs, under);
                self.ty(rhs, under);
            }
            Type::Id { ty, lhs, rhs, .. } | Type::SEq { ty, lhs, rhs, .. } => {
                self.size += 1;
                self.ty(ty, under);
                self.term(lhs, under);
                self.term(rhs, under);
            }
            Type::Squash { ty, .. } => {
                self.size += 1;
                self.ty(ty, under);
            }
            Type::Nat | Type::Unit { .. } | Type::Empty { .. } | Type::Ty(_) => {
                self.size += 1;
            }
            _ => self.size = self.size.saturating_add(usize::MAX / 4),
        }
    }

    fn term(&mut self, t: &Term, under: u32) {
        self.size += 1;
        match t {
            Term::Var(v) => {
                if let Some(b) = under.checked_sub(v.0 + 1) {
                    *self.occurrences.entry(b).or_default() += 1;
                }
            }
            Term::Succ(x) => self.term(x, under),
            Term::Lam { body, .. } => self.term(body, under + 1),
            _ => {
                let (head, args) = crate::spelling::app_spine(t);
                if !args.is_empty() {
                    // The head already counted as this node.
                    if let Term::Var(_) = head {
                        self.term(head, under);
                        self.size -= 1;
                    }
                    for a in args {
                        self.term(a, under);
                    }
                }
            }
        }
    }

    fn smaller_than(&self, other: &Measure) -> bool {
        self.size < other.size
            && self
                .occurrences
                .iter()
                .all(|(b, n)| other.occurrences.get(b).is_some_and(|m| n <= m))
    }
}

