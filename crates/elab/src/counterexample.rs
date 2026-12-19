//! Concrete counterexamples for failed automation
//! (issues/tactics-differential-counterexample-diagnostics.md, issues/heather-disprove.md).
//!
//! When `omega`, `bv_omega`, `grind`, `cs_grind` or any other `by` tactic
//! gives up on a goal, the failure usually means a premise is missing: a
//! bound (`l < na + nd`), a no-overflow guard (`a + b < 2^64`), an edge case
//! (`xs = Nil`). This module looks for a **concrete assignment** of the
//! goal's variables under which every hypothesis holds and the goal is false,
//! and the failure message then says so in one line:
//!
//! ```text
//! counterexample: na = 0, nd = 0, l = 0
//!   the goal is false there: `l < na + nd` is `0 < 0`
//! ```
//!
//! **Only on the failure path.** Nothing here runs while a proof succeeds.
//! The elaborator backtracks over refusals in many places (an argument tried
//! in two modes, a default search's fallback, a tactic's alternatives), so a
//! refusal is no verdict where it happens. The refusal sites — the final
//! `Fail` of a `by` tactic ([`crate::host`]) and the final refusal of a
//! user-written `omega` / `bv_omega` ([`crate::checking`]) — only
//! [`record`] their goal and context, a clone; the search runs in
//! [`Counterexamples::enrich`], which the declaration loop calls once with
//! the error a declaration *fails* with, and only when that error is the
//! recorded refusal (same span) and the declaration is the item the module
//! is checking ([`CheckedItem`]): a declaration derived from it (a branch
//! equation, an unfolding) re-elaborates its source and may be refused while
//! the item checks. When the parallel kernel gate discards a failing
//! module's pass and replays it serially, the replay searches again, as it
//! elaborates everything again. Refusals inside a probe ([`Speculation`])
//! and `omega`s a tactic asks ([`TacticRun`]) are not even recorded.
//! [`searches`] counts the searches, so a test can pin that a passing proof
//! ran none.
//!
//! **Two engines**, tried in this order:
//!
//! 1. *Linear model extraction.* The hypotheses and the negated goal are
//!    reflected into [`Prop`]s; where they are linear over `Nat`/`Int`
//!    atoms (a local, `x.toNat()`, or any other subterm read as an unknown)
//!    CutSat ([`crate::cutsat`]) is asked for an integer model. A model whose
//!    atoms are all variables is turned into an assignment and confirmed by
//!    evaluation (below); one that reads a compound term as an unknown is
//!    kept as a *possible* counterexample, labelled as such.
//! 2. *Bounded enumeration* (Nitpick/QuickCheck-style). Each variable of a
//!    first-order type (`Bool`, `Nat`, `Int`, `BitVec(w)`, `Option`, `List`,
//!    small flat inductives and records over those) gets a short list of
//!    small values, boundary values for words (`0`, `1`, `2^w - 1`,
//!    `2^(w-1)`), generated as surface syntax and elaborated at the
//!    variable's type. Assignments are tried smallest first.
//!
//! **Honesty.** An assignment is reported as a counterexample only if, with
//! the values substituted, every hypothesis *evaluates* to true and the goal
//! *evaluates* to false in the kernel's evaluator: a hypothesis or goal this
//! module cannot decide makes the assignment undecided, never a witness.
//! "Nothing found" prints nothing — it must never read as "true".
//!
//! **Bounded and deterministic.** Every evaluation runs on a fuel-capped
//! oracle, candidate lists and the number of assignments are capped, and
//! enumeration is in a fixed order, so a search finishes in a few
//! milliseconds and gives the same answer every time. A wall-clock backstop
//! ([`BACKSTOP`]) exists only so a pathological evaluator cannot hold a
//! failure message hostage; the step budgets are sized to finish well
//! before it.

use std::cell::{Cell, RefCell};
use std::fmt::Write as _;
use std::time::{Duration, Instant};

use heather_kernel::eval::Eval;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::reduce::Defs;
use heather_kernel::term::{LocalCtx, LocalSubst, LocalVar, Term, Type};
use heather_kernel::value::{Env, Val, ValueArena};
use heather_syntax::{Expr, Item, Span, parse_file};

use crate::arithmetic::{Affine, Relation, Z};
use crate::omega_cert::{integral_order, named_args, negated_domain};
use crate::oracle::SemanticOracle;
use crate::{Cx, Elaborator};

// ---------------------------------------------------------------------------
// Budgets
// ---------------------------------------------------------------------------

/// Evaluator steps for one side of one relation under one assignment.
const EVAL_STEPS: u64 = 20_000;
/// Values per variable the enumeration draws from.
const MAX_CANDIDATES: usize = 12;
/// Assignments the enumeration evaluates at most.
const MAX_ASSIGNMENTS: usize = 1_200;
/// Variables a search takes on; more is not a "small missing premise".
const MAX_VARIABLES: usize = 8;
/// How deep a generated inductive value nests.
const MAX_VALUE_DEPTH: usize = 2;
/// CutSat's budget per disjunct of the negated goal.
const CUTSAT_STEPS: usize = 4_000;
/// A module with hundreds of refusals pays for the first ones only. A
/// worker checking the next module must still be able to explain its errors.
const MAX_SEARCHES_PER_PASS: u64 = 256;
/// The wall-clock backstop (see the module doc): never the expected bound.
const BACKSTOP: Duration = Duration::from_millis(50);

thread_local! {
    /// Searches run on this thread ([`searches`]).
    static SEARCHES: Cell<u64> = const { Cell::new(0) };
    /// Refusals searched in this module pass on this worker.
    static PASS_SEARCHES: Cell<u64> = const { Cell::new(0) };
    /// Open `by` tactic runs ([`TacticRun`]).
    static TACTIC_DEPTH: Cell<usize> = const { Cell::new(0) };
    /// Open speculative probes ([`Speculation`]).
    static PROBE_DEPTH: Cell<usize> = const { Cell::new(0) };
}

/// How many counterexample searches this thread has run: the zero-overhead
/// test reads it before and after elaborating passing proofs.
pub fn searches() -> u64 {
    SEARCHES.with(Cell::get)
}

/// Start a fresh diagnostic budget without losing the thread's statistics.
pub(crate) fn reset_budget() {
    PASS_SEARCHES.with(|s| s.set(0));
}

/// Reset the per-thread counterexample search counter (used by `heather probe`
/// between speculative probes so long runs keep counterexample diagnostics).
pub(crate) fn reset_searches() {
    reset_budget();
    SEARCHES.with(|s| s.set(0));
}

/// Marks one `by` tactic run open for as long as it lives. Only the
/// outermost run's failure is a verdict; a nested one (a tactic's quoted
/// term elaborating another `by`) may be caught by its caller.
pub(crate) struct TacticRun(());

impl TacticRun {
    pub(crate) fn enter() -> Self {
        TACTIC_DEPTH.with(|d| d.set(d.get() + 1));
        TacticRun(())
    }
}

impl Drop for TacticRun {
    fn drop(&mut self) {
        TACTIC_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// Marks a speculative elaboration ([`Elaborator::probe`]) open: a failure
/// inside one is taken back, so it is never reported.
pub(crate) struct Speculation(());

impl Speculation {
    pub(crate) fn enter() -> Self {
        PROBE_DEPTH.with(|d| d.set(d.get() + 1));
        Speculation(())
    }

    pub(crate) fn is_active() -> bool {
        PROBE_DEPTH.with(|d| d.get() > 0)
    }
}

impl Drop for Speculation {
    fn drop(&mut self) {
        PROBE_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// Marks the user-written declaration a module is checking: only its own
/// failure is reported as the item's error. A declaration derived from it
/// (a branch equation, an unfolding, a companion) re-elaborates its source
/// and may be refused while the item itself checks, so its refusals are
/// never searched.
pub(crate) struct CheckedItem(Option<(String, Span)>);

impl CheckedItem {
    pub(crate) fn enter(decl: &heather_syntax::Decl) -> Self {
        CheckedItem(ITEM.with(|i| i.replace(Some((decl.name.clone(), decl.span)))))
    }
}

impl Drop for CheckedItem {
    fn drop(&mut self) {
        ITEM.with(|i| *i.borrow_mut() = self.0.take());
    }
}

fn is_item(decl: &heather_syntax::Decl) -> bool {
    ITEM.with(|i| i.borrow().as_ref().is_some_and(|(name, span)| *name == decl.name && *span == decl.span))
}

/// A failure that may become a declaration's error: where it was, and the
/// goal it failed on in its context.
struct Capsule {
    span: Span,
    cx: Cx,
    goal: Type,
}

thread_local! {
    /// The latest failure [`record`]ed; [`Counterexamples::enrich`] takes it.
    static CAPSULE: RefCell<Option<Capsule>> = const { RefCell::new(None) };
    /// The item being checked ([`CheckedItem`]).
    static ITEM: RefCell<Option<(String, Span)>> = const { RefCell::new(None) };
}

/// Record that the search at `span` refused `goal` in `cx`, should that be
/// the declaration's error. Nothing is searched here: the elaborator
/// backtracks over refusals in many places (an argument tried in two modes,
/// a fallback after a default search), so a refusal is a verdict only once
/// it leaves the declaration ([`Counterexamples::enrich`]). Recording is a
/// clone of the context, and skipped inside a probe, whose refusals are
/// taken back, and inside more than `max_tactic_runs` open tactic runs (an
/// `omega` a tactic asks is part of the tactic's search).
pub(crate) fn record(span: Span, max_tactic_runs: usize, cx: &Cx, goal: &Type) {
    let (probes, runs) = (PROBE_DEPTH.with(Cell::get), TACTIC_DEPTH.with(Cell::get));
    if probes > 0 || runs > max_tactic_runs {
        return;
    }
    CAPSULE.with(|c| *c.borrow_mut() = Some(Capsule { span, cx: cx.clone(), goal: goal.clone() }));
}

/// Drop what was recorded: a declaration's attempt starts afresh.
pub(crate) fn forget() {
    CAPSULE.with(|c| c.borrow_mut().take());
}

/// `HEATHER_COUNTEREXAMPLE_TRACE=1`: say on stderr why a search found
/// nothing (nothing recorded, a variable it cannot generate, a budget spent).
fn trace(msg: impl FnOnce() -> String) {
    thread_local! {
        static ON: bool = std::env::var_os("HEATHER_COUNTEREXAMPLE_TRACE").is_some_and(|v| v != "0");
    }
    if ON.with(|on| *on) {
        eprintln!("counterexample: {}", msg());
    }
}

// ---------------------------------------------------------------------------
// What a search reports
// ---------------------------------------------------------------------------

/// A counterexample, ready to append to a failure message.
#[derive(Clone, Debug)]
pub(crate) struct Found {
    /// `name = value`, in the context's order.
    assignment: Vec<(String, String)>,
    /// Confirmed by evaluation, or an arithmetic model over unknowns.
    confirmed: bool,
    /// The compound terms a model read as unknowns (unconfirmed only).
    unknowns: Vec<String>,
    /// Each hypothesis that mentions a variable, and what it evaluates to.
    hypotheses: Vec<String>,
    /// The goal's failing instance, as `lhs ⋈ rhs` is `v ⋈ w`.
    goal: Option<String>,
    /// Where word arithmetic wrapped around under the assignment.
    wraps: Vec<String>,
    /// Which engine found it.
    engine: &'static str,
}

impl Found {
    /// The lines appended to the failure: a leading newline, then
    /// `counterexample: …` and indented details.
    pub(crate) fn render(&self) -> String {
        let point = self.assignment.iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ");
        let mut out = String::new();
        if self.confirmed {
            let _ = write!(out, "\ncounterexample: {point}");
        } else {
            let _ = write!(
                out,
                "\npossible counterexample: {point} (an integer model reading {} as unknown; not confirmed by evaluation)",
                self.unknowns.join(", ")
            );
        }
        for h in &self.hypotheses {
            let _ = write!(out, "\n  hypothesis holds: {h}");
        }
        if let Some(g) = &self.goal {
            let _ = write!(out, "\n  the goal is false there: {g}");
        }
        for w in &self.wraps {
            let _ = write!(out, "\n  overflow: {w}");
        }
        let _ = write!(out, "\n  (found by {})", self.engine);
        out
    }
}

// ---------------------------------------------------------------------------
// Values
// ---------------------------------------------------------------------------

/// A closed, fully evaluated first-order value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    /// A `Nat` or `Int`.
    Num(Z),
    /// A `BitVec(w)`, as its unsigned value.
    Word(u32, Z),
    /// A constructor of an inductive: the type's name, the constructor's,
    /// and its fields.
    Ctor(String, String, Vec<Value>),
}

impl Value {
    fn render(&self) -> String {
        match self {
            Value::Num(n) => n.to_string(),
            Value::Word(w, n) => render_word(*w, *n),
            Value::Ctor(ty, ctor, fields) => {
                let short = ty.rsplit("::").next().unwrap_or(ty);
                match (short, ctor.as_str(), fields.as_slice()) {
                    ("Int", "OfNat", [Value::Num(n)]) => n.to_string(),
                    ("Int", "NegSucc", [Value::Num(n)]) => format!("-{}", n + 1),
                    ("List", _, _) => {
                        let mut items = Vec::new();
                        let mut cur = self;
                        while let Value::Ctor(_, c, fs) = cur {
                            match (c.as_str(), fs.as_slice()) {
                                ("Cons", [head, tail]) => {
                                    items.push(head.render());
                                    cur = tail;
                                }
                                _ => break,
                            }
                        }
                        format!("[{}]", items.join(", "))
                    }
                    (_, _, []) => ctor.clone(),
                    _ => format!("{ctor}({})", fields.iter().map(Value::render).collect::<Vec<_>>().join(", ")),
                }
            }
        }
    }
}

fn render_word(w: u32, n: Z) -> String {
    let top = pow2(w);
    let mut shown = n.to_string();
    if w >= 8 && n >= 256 {
        if n == top - 1 {
            shown = format!("{shown} (2^{w} - 1)");
        } else if n == top / 2 {
            shown = format!("{shown} (2^{})", w - 1);
        } else {
            shown = format!("{shown} ({n:#x})");
        }
    }
    shown
}

fn pow2(w: u32) -> Z {
    if w >= 126 { Z::MAX } else { 1 << w }
}

// ---------------------------------------------------------------------------
// Propositions
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Carrier {
    Nat,
    Int,
    Word(u32),
    /// Any other first-order type, compared structurally.
    Data,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel {
    Eq,
    Le,
    Lt,
}

impl Rel {
    fn symbol(self) -> &'static str {
        match self {
            Rel::Eq => "=",
            Rel::Le => "<=",
            Rel::Lt => "<",
        }
    }
}

/// A proposition as the search reads one, its terms in the context Γ.
#[derive(Clone, Debug)]
enum Prop {
    Rel { rel: Rel, carrier: Carrier, lhs: Rc<Term>, rhs: Rc<Term> },
    Not(Box<Prop>),
    And(Box<Prop>, Box<Prop>),
    Or(Box<Prop>, Box<Prop>),
    Imp(Box<Prop>, Box<Prop>),
    /// Anything else: decided, if at all, by evaluating the closed type to
    /// `True` or `False`.
    Opaque(Type),
}

/// A literal of a negated goal or a hypothesis, over CutSat's atoms.
type Lit = (Affine, Relation, Affine);

// ---------------------------------------------------------------------------
// The search
// ---------------------------------------------------------------------------

/// One variable of the goal's context.
struct Var {
    name: String,
    /// Its type, in the empty context.
    ty: Type,
    level: Level,
    /// Its values, smallest first, each closed: the term and its rendering.
    candidates: Vec<(Rc<Term>, String)>,
    /// Its numeric reading, for CutSat's models.
    carrier: Option<Carrier>,
}

/// What each local of Γ is to the search.
enum Local {
    Var(usize),
    Hyp(String, Prop),
    /// Neither: substituted by a placeholder, and the search gives up if
    /// the goal or a hypothesis mentions it.
    Other,
}

pub(crate) struct Counterexamples<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for Counterexamples<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

struct Search<'s> {
    el: &'s Elaborator,
    cx: Cx,
    oracle: SemanticOracle,
    nil: LocalCtx,
    vars: Vec<Var>,
    locals: Vec<Local>,
    goal: Prop,
    started: Instant,
    /// `λ v: BitVec(w). v.toNat()` per width, elaborated once.
    to_nat: Vec<(u32, Option<Rc<Term>>)>,
}

impl Counterexamples<'_> {
    /// Look for a counterexample to `goal` in `cx`. `None` when there is
    /// none within the budgets, or the goal is out of reach (a variable of a
    /// type this module cannot generate that the goal depends on).
    pub(crate) fn search(&self, cx: &Cx, goal: &Type) -> Option<Found> {
        SEARCHES.with(|s| s.set(s.get() + 1));
        let _phase = crate::stats::guard(crate::stats::Timer::ElabWhnf);
        let started = Instant::now();
        let mut search = Search::new(self.0, cx, goal)?;
        let found = search.run();
        trace(|| format!("{} after {:?}", if found.is_some() { "found" } else { "nothing found" }, started.elapsed()));
        found
    }

    /// A declaration's error, with a counterexample appended where the
    /// error is a recorded refusal ([`record`], matched by its span) and
    /// one is found. Called once per failed declaration, before its attempt
    /// is taken down, so the recorded context is still the world's.
    pub(crate) fn enrich(&self, decl: &heather_syntax::Decl, error: crate::ElabError) -> crate::ElabError {
        let Some(capsule) = CAPSULE.with(|c| c.borrow_mut().take()) else { return error };
        if self.0.policy.halted() {
            return error;
        }
        if !is_item(decl) {
            trace(|| format!("`{}` is not the item being checked", decl.name));
            return error;
        }
        let crate::ElabError::Elab { msg, span } = error else { return error };
        if span != capsule.span {
            trace(|| "the declaration's error is not the recorded refusal".into());
            return crate::ElabError::Elab { msg, span };
        }
        if PASS_SEARCHES.with(Cell::get) >= MAX_SEARCHES_PER_PASS {
            trace(|| "module pass counterexample budget exhausted".into());
            return crate::ElabError::Elab { msg, span };
        }
        PASS_SEARCHES.with(|s| s.set(s.get() + 1));
        trace(|| format!("searching the refusal at {span:?}"));
        let note = self.search(&capsule.cx, &capsule.goal).map(|f| f.render()).unwrap_or_default();
        crate::ElabError::Elab { msg: format!("{msg}{note}"), span }
    }
}

impl<'s> Search<'s> {
    fn new(el: &'s Elaborator, cx: &Cx, goal: &Type) -> Option<Self> {
        let mut search = Search {
            el,
            cx: cx.clone(),
            oracle: el.goal_oracle().bounded(EVAL_STEPS),
            nil: LocalCtx::nil(),
            vars: Vec::new(),
            locals: Vec::new(),
            goal: Prop::Opaque(goal.clone()),
            started: Instant::now(),
            to_nat: Vec::new(),
        };
        // An open context (a section variable, a metavariable's) has no
        // closed instances to substitute.
        if !matches!(cx.gamma.base, heather_kernel::term::CtxBase::Nil) {
            trace(|| "the goal's context is open".into());
            return None;
        }
        // Leading `∀`/`→` binders of the goal are variables and hypotheses
        // like the context's own.
        let mut goal = goal.clone();
        for _ in 0..MAX_VARIABLES {
            let Type::Pi { dom, cod, dom_level, .. } = &goal else { break };
            let name = format!("x{}", search.cx.gamma.len());
            search.cx.push(name, (**dom).clone(), dom_level.clone());
            goal = (**cod).clone();
        }
        let n = search.cx.gamma.len();
        for i in 0..n {
            let entry = search.cx.gamma.entries.get(i)?.clone();
            let name = search.cx.names.get(i).map(str::to_string).unwrap_or_else(|| "_".into());
            let full = entry.ty.shift_local((n - i) as u32);
            // A type mentioning an earlier local (`BitVec(w)` for a local
            // `w`) has no closed instances to generate.
            let closed = entry.ty.unshift_local(i as u32);
            let local = match closed.as_ref().and_then(|ty| search.variable(&name, ty, &entry.level)) {
                Some(var) if search.vars.len() < MAX_VARIABLES => {
                    search.vars.push(var);
                    Local::Var(search.vars.len() - 1)
                }
                Some(_) => {
                    trace(|| format!("more than {MAX_VARIABLES} variables"));
                    return None;
                }
                None => match search.reflect(&full, 0) {
                    Prop::Opaque(_) if !search.looks_like_prop(&full) => Local::Other,
                    p => Local::Hyp(name, p),
                },
            };
            trace(|| format!("local `{}`: {}", search.cx.names.get(i).unwrap_or("_"), match &local {
                Local::Var(v) => format!("variable with {} values", search.vars[*v].candidates.len()),
                Local::Hyp(_, p) => format!("hypothesis {p:?}"),
                Local::Other => format!("neither, `{}`", search.el.display_type(&search.cx, &full)),
            }));
            search.locals.push(local);
        }
        search.goal = search.reflect(&goal, 0);
        // A goal or hypothesis about a local the search cannot instantiate
        // is out of reach.
        for (i, local) in search.locals.iter().enumerate() {
            if !matches!(local, Local::Other) {
                continue;
            }
            let var = Term::Var(LocalVar((n - 1 - i) as u32));
            let hyps_mention = search.locals.iter().enumerate().any(|(j, l)| {
                j > i && matches!(l, Local::Hyp(..)) && {
                    let e = search.cx.gamma.entries.get(j).expect("an entry below the length");
                    e.ty.shift_local((n - j) as u32).mentions_local(&var)
                }
            });
            if hyps_mention || goal.mentions_local(&var) {
                trace(|| format!("the goal depends on `{}`, which it cannot instantiate", search.cx.names.get(i).unwrap_or("_")));
                return None;
            }
        }
        if search.vars.is_empty() {
            trace(|| "no variable to instantiate".into());
            return None;
        }
        trace(|| format!("goal {:?}", search.goal));
        Some(search)
    }

    fn out_of_time(&self) -> bool {
        self.started.elapsed() > BACKSTOP
    }

    fn run(&mut self) -> Option<Found> {
        let mut possible = None;
        match self.linear_model() {
            Some(Ok(found)) => return Some(found),
            Some(Err(unconfirmed)) => possible = Some(unconfirmed),
            None => {}
        }
        if let Some(found) = self.enumerate() {
            return Some(found);
        }
        possible
    }

    // -- variables and their values -----------------------------------------

    /// A variable of closed type `ty`, with its candidate values; `None` for
    /// a type this module does not generate (a proposition, a function).
    fn variable(&mut self, name: &str, ty: &Type, level: &Level) -> Option<Var> {
        let nil = Cx::empty();
        let spelled = self.el.display_type(&nil, ty);
        let Some(shape) = TyShape::parse(&spelled) else {
            trace(|| format!("`{name}: {spelled}` is no type it generates"));
            return None;
        };
        let carrier = match shape.head.as_str() {
            "Nat" => Some(Carrier::Nat),
            "Int" => Some(Carrier::Int),
            _ => shape.word_width().map(Carrier::Word),
        };
        if let Some(Carrier::Word(w)) = carrier {
            self.to_nat_of(w);
        }
        let sources = self.values_of(&shape, MAX_VALUE_DEPTH, MAX_CANDIDATES)?;
        let mut candidates = Vec::new();
        for src in sources {
            if candidates.len() >= MAX_CANDIDATES {
                break;
            }
            let Some(term) = self.closed_value(&src, ty, level) else {
                trace(|| format!("`{src}` does not elaborate at `{spelled}`"));
                continue;
            };
            let shown = self.read(&term, carrier.unwrap_or(Carrier::Data)).map(|v| v.render()).unwrap_or(src);
            candidates.push((term, shown));
        }
        if candidates.is_empty() {
            return None;
        }
        trace(|| format!("`{name}: {spelled}` takes [{}]", candidates.iter().map(|(_, s)| s.as_str()).collect::<Vec<_>>().join(", ")));
        Some(Var { name: name.to_string(), ty: ty.clone(), level: level.clone(), candidates, carrier })
    }

    /// Source spellings of small values of `shape`, smallest first.
    fn values_of(&self, shape: &TyShape, depth: usize, limit: usize) -> Option<Vec<String>> {
        let out: Vec<String> = match shape.head.as_str() {
            "Nat" => (0..6).map(|n| n.to_string()).collect(),
            "Int" => vec!["0", "1", "-1", "2", "-2", "3"].into_iter().map(String::from).collect(),
            "Bool" => vec!["False".into(), "True".into()],
            _ if shape.word_width().is_some() => {
                let w = shape.word_width()?;
                let top = pow2(w);
                let mut v: Vec<Z> = vec![0, 1, top - 1, 2, top / 2, top / 2 - 1, top - 2, 3];
                v.retain(|n| *n >= 0 && *n < top);
                let mut seen = Vec::new();
                v.retain(|n| {
                    let fresh = !seen.contains(n);
                    seen.push(*n);
                    fresh
                });
                v.into_iter().map(|n| n.to_string()).collect()
            }
            "List" => {
                let [elem] = shape.args.as_slice() else { return None };
                let elems = if depth == 0 { Vec::new() } else { self.values_of(elem, depth - 1, 3).unwrap_or_default() };
                let mut out = vec!["Nil".to_string()];
                for a in elems.iter().take(3) {
                    out.push(format!("Cons({a}, Nil)"));
                }
                if let [a, b, ..] = elems.as_slice() {
                    out.push(format!("Cons({a}, Cons({a}, Nil))"));
                    out.push(format!("Cons({a}, Cons({b}, Nil))"));
                    out.push(format!("Cons({b}, Cons({a}, Nil))"));
                }
                if let [a, b, c, ..] = elems.as_slice() {
                    out.push(format!("Cons({a}, Cons({b}, Cons({c}, Nil)))"));
                }
                out
            }
            "Option" => {
                let [elem] = shape.args.as_slice() else { return None };
                let elems = if depth == 0 { Vec::new() } else { self.values_of(elem, depth - 1, 4).unwrap_or_default() };
                let mut out = vec!["None".to_string()];
                out.extend(elems.iter().take(4).map(|a| format!("Some({a})")));
                out
            }
            _ => self.inductive_values(shape, depth, limit)?,
        };
        Some(out.into_iter().take(limit).collect())
    }

    /// Small values of a declared inductive or record over first-order
    /// fields: each constructor in order, its fields drawn from their own
    /// smallest values.
    fn inductive_values(&self, shape: &TyShape, depth: usize, limit: usize) -> Option<Vec<String>> {
        let ind = self.el.lookup_inductive(&shape.head)?;
        if ind.codata || ind.index.is_some() || ind.ctors.is_empty() || ind.params.len() != shape.args.len() || !ind.valparams.is_empty() {
            return None;
        }
        let mut out = Vec::new();
        // Non-recursive constructors first, so a recursive type's base
        // values lead.
        let recursive = |c: &crate::inductive::Ctor| c.fields.iter().any(|(_, t)| TyShape::of_ty(t).is_some_and(|s| s.head == shape.head));
        let mut order: Vec<_> = ind.ctors.iter().collect();
        order.sort_by_key(|c| recursive(c));
        for ctor in order {
            if out.len() >= limit {
                break;
            }
            let head = format!("{}::{}", ind.name, ctor.name);
            if ctor.fields.is_empty() {
                out.push(head);
                continue;
            }
            if depth == 0 {
                continue;
            }
            let mut columns = Vec::new();
            for (_, field) in &ctor.fields {
                let field = TyShape::of_ty(field)?.substitute(&ind.params, &shape.args);
                let values = if field.head == shape.head {
                    // A recursive field takes the base values found so far.
                    out.iter().take(2).cloned().collect()
                } else {
                    self.values_of(&field, depth - 1, 3)?
                };
                if values.is_empty() {
                    return None;
                }
                columns.push(values);
            }
            // The first value of every field, then each field's second.
            let first: Vec<String> = columns.iter().map(|c| c[0].clone()).collect();
            out.push(format!("{head}({})", first.join(", ")));
            for (k, column) in columns.iter().enumerate() {
                for v in column.iter().skip(1).take(1) {
                    let mut row = first.clone();
                    row[k] = v.clone();
                    out.push(format!("{head}({})", row.join(", ")));
                }
            }
        }
        Some(out)
    }

    /// A value's source, elaborated at `ty` in the empty context, in a
    /// probe so that nothing of it stays.
    fn closed_value(&self, src: &str, ty: &Type, level: &Level) -> Option<Rc<Term>> {
        let expr = parse_value(src)?;
        let nil = Cx::empty();
        let _speculation = Speculation::enter();
        let term = self.el.probe(|| self.el.elab_check(&nil, &expr, ty, level).ok())?;
        Some(Rc::new(term))
    }

    // -- reading values ------------------------------------------------------

    /// A closed `Nat` term's value, past `u64` too.
    fn nat(&self, t: &Rc<Term>) -> Option<Z> {
        let world = self.oracle.world();
        let arena = ValueArena::new();
        let mut ev = Eval::new(EVAL_STEPS, Defs::transparent(world), self.nil.base, &arena);
        let env = Env::identity(0);
        let mut v = ev.eval_tm(t, &env).ok()?;
        let mut total: Z = 0;
        loop {
            v = ev.delta_whnf(v).ok()?;
            let next = match &*v {
                Val::Zero => return Some(total),
                Val::Succ(pred) => {
                    total = total.checked_add(1)?;
                    *pred
                }
                Val::NatRun { program, tail } => {
                    // A run can hold more than `u64::MAX` successors (`2^64`).
                    let count = Z::try_from(program.len().as_u128()?).ok()?;
                    total = total.checked_add(count)?;
                    *tail
                }
                _ => return None,
            };
            if total > Z::MAX / 4 {
                return None;
            }
            v = ev.force(next).ok()?;
        }
    }

    /// `λ v: BitVec(w). v.toNat()`, closed.
    fn to_nat_of(&mut self, w: u32) -> Option<Rc<Term>> {
        if let Some((_, f)) = self.to_nat.iter().find(|(k, _)| *k == w) {
            return f.clone();
        }
        let f = (|| {
            let expr = parse_value(&format!("λ (v: BitVec({w})) => BitVec::toNat(v)"))?;
            let nil = Cx::empty();
            let _speculation = Speculation::enter();
            let (t, _, _) = self.el.probe(|| self.el.elab_infer(&nil, &expr).ok())?;
            Some(Rc::new(t))
        })();
        self.to_nat.push((w, f.clone()));
        f
    }

    /// A closed term's value at `carrier`; `None` when it does not evaluate
    /// to a first-order value within the budget.
    fn read(&self, t: &Rc<Term>, carrier: Carrier) -> Option<Value> {
        match carrier {
            Carrier::Nat => self.nat(t).map(Value::Num),
            Carrier::Int => match self.read_data(t, 2)? {
                Value::Ctor(_, c, f) => match (c.as_str(), f.as_slice()) {
                    ("OfNat", [Value::Num(n)]) => Some(Value::Num(*n)),
                    ("NegSucc", [Value::Num(n)]) => Some(Value::Num(-n - 1)),
                    _ => None,
                },
                v => Some(v),
            },
            Carrier::Word(w) => {
                let f = self.to_nat.iter().find(|(k, _)| *k == w).and_then(|(_, f)| f.clone())?;
                let applied = Rc::new(Term::AppAt { fun: f, arg: Rc::clone(t) });
                self.nat(&applied).map(|n| Value::Word(w, n))
            }
            Carrier::Data => self.read_data(t, 6),
        }
    }

    /// A closed data term's value, constructor by constructor.
    fn read_data(&self, t: &Rc<Term>, depth: usize) -> Option<Value> {
        if let Some(n) = self.nat(t) {
            return Some(Value::Num(n));
        }
        if depth == 0 {
            return None;
        }
        let w = self.oracle.whnf_term(&self.nil, t).ok()?;
        let (ind, k, fields) = self.el.view_ctor(&Cx::empty(), &w)?;
        let ctor = ind.ctors.get(k)?.name.clone();
        let fields = fields.iter().map(|f| self.read_data(f, depth - 1)).collect::<Option<Vec<_>>>()?;
        Some(Value::Ctor(ind.name.clone(), ctor, fields))
    }

    // -- reflection ---------------------------------------------------------

    fn carrier_of(&mut self, ty: &Type) -> Carrier {
        let spelled = self.el.display_type(&self.cx, ty);
        match TyShape::parse(&spelled) {
            Some(s) if s.head == "Nat" => Carrier::Nat,
            Some(s) if s.head == "Int" => Carrier::Int,
            Some(s) => match s.word_width() {
                Some(w) => {
                    self.to_nat_of(w);
                    Carrier::Word(w)
                }
                None => Carrier::Data,
            },
            None => Carrier::Data,
        }
    }

    fn reflect(&mut self, ty: &Type, depth: usize) -> Prop {
        if depth > 8 {
            return Prop::Opaque(ty.clone());
        }
        let decoded = crate::inductive::decoded(ty).into_owned();
        if let Some((nat, strict, l, r)) = integral_order(self.el, &decoded) {
            let carrier = if nat { Carrier::Nat } else { Carrier::Int };
            return Prop::Rel { rel: if strict { Rel::Lt } else { Rel::Le }, carrier, lhs: l, rhs: r };
        }
        if let Type::Id { ty: carrier, lhs, rhs, .. } = &decoded {
            let carrier = self.carrier_of(carrier);
            return Prop::Rel { rel: Rel::Eq, carrier, lhs: Rc::clone(lhs), rhs: Rc::clone(rhs) };
        }
        if let Some(dom) = negated_domain(self.el, &self.cx, &decoded) {
            return Prop::Not(Box::new(self.reflect(&dom, depth + 1)));
        }
        if let Type::El { level, tm } = &decoded {
            for (name, both) in [("logic::And", true), ("logic::Or", false)] {
                if let Some(args) = named_args(self.el, tm, name)
                    && let [p, q] = args.as_slice()
                {
                    let el = |t: &Rc<Term>| Type::El { level: level.clone(), tm: Rc::clone(t) };
                    let (p, q) = (self.reflect(&el(p), depth + 1), self.reflect(&el(q), depth + 1));
                    return if both { Prop::And(Box::new(p), Box::new(q)) } else { Prop::Or(Box::new(p), Box::new(q)) };
                }
            }
        }
        if let Type::Pi { dom, cod, .. } = &decoded
            && let Some(cod) = cod.unshift_local(1)
        {
            let p = self.reflect(dom, depth + 1);
            if !matches!(p, Prop::Opaque(_)) || self.looks_like_prop(dom) {
                return Prop::Imp(Box::new(p), Box::new(self.reflect(&cod, depth + 1)));
            }
        }
        Prop::Opaque(ty.clone())
    }

    /// Whether a type the reflection did not read is still a proposition
    /// (a hypothesis to respect) rather than data: its spelling says so.
    fn looks_like_prop(&self, ty: &Type) -> bool {
        let s = self.el.display_type(&self.cx, ty);
        [" = ", " < ", " <= ", "≠", "¬", "->", "→", "False", "True", " ∧ ", " ∨ "].iter().any(|m| s.contains(m))
    }

    // -- evaluation under an assignment ------------------------------------

    /// The substitution sending each local to its value (a placeholder for
    /// one the search does not instantiate).
    fn subst(&self, values: &[usize]) -> LocalSubst {
        let mut delta = LocalSubst::id(&LocalCtx::nil());
        for local in &self.locals {
            let t = match local {
                Local::Var(v) => Rc::clone(&self.vars[*v].candidates[values[*v]].0),
                _ => Rc::new(Term::Zero),
            };
            delta = delta.extended(t);
        }
        delta
    }

    /// Whether `p` holds under `delta`: `None` when undecided.
    fn holds(&self, p: &Prop, delta: &LocalSubst) -> Option<bool> {
        match p {
            Prop::Rel { rel, carrier, lhs, rhs } => {
                let l = self.read(&Rc::new(lhs.apply_local(delta)), *carrier)?;
                let r = self.read(&Rc::new(rhs.apply_local(delta)), *carrier)?;
                Some(match rel {
                    Rel::Eq => l == r,
                    Rel::Le | Rel::Lt => {
                        let (Value::Num(a) | Value::Word(_, a), Value::Num(b) | Value::Word(_, b)) = (&l, &r) else { return None };
                        if *rel == Rel::Le { a <= b } else { a < b }
                    }
                })
            }
            Prop::Not(q) => self.holds(q, delta).map(|b| !b),
            Prop::And(a, b) => match (self.holds(a, delta), self.holds(b, delta)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            },
            Prop::Or(a, b) => match (self.holds(a, delta), self.holds(b, delta)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            },
            Prop::Imp(a, b) => match self.holds(a, delta)? {
                false => Some(true),
                true => self.holds(b, delta),
            },
            Prop::Opaque(ty) => {
                let closed = ty.apply_local(delta);
                let w = self.oracle.whnf_type(&self.nil, &closed).ok()?;
                match self.el.display_type(&Cx::empty(), &w).as_str() {
                    "True" | "Unit" => Some(true),
                    "False" | "Empty" => Some(false),
                    _ => None,
                }
            }
        }
    }

    /// Every hypothesis holds and the goal fails under `values`.
    fn refutes(&self, values: &[usize]) -> bool {
        let delta = self.subst(values);
        for local in &self.locals {
            if let Local::Hyp(name, p) = local
                && self.holds(p, &delta) != Some(true)
            {
                trace(|| format!("{values:?}: hypothesis `{name}` does not hold"));
                return false;
            }
        }
        let goal = self.holds(&self.goal, &delta);
        trace(|| format!("{values:?}: the goal evaluates to {goal:?} after {:?}", self.started.elapsed()));
        goal == Some(false)
    }

    // -- engine 1: linear models ----------------------------------------------

    /// CutSat on the hypotheses and the negated goal. `Some(Ok)` for a
    /// model confirmed by evaluation, `Some(Err)` for one over unknowns,
    /// `None` for no model (or no linear reading).
    fn linear_model(&mut self) -> Option<Result<Found, Found>> {
        let mut atoms: Vec<(Rc<Term>, bool)> = Vec::new();
        let mut hyps: Vec<Lit> = Vec::new();
        for local in &self.locals {
            if let Local::Hyp(_, p) = local {
                // A hypothesis not read linearly is dropped: a weaker
                // problem, whose model the evaluation then checks.
                if let Some(lits) = self.conjuncts(p, true, &mut atoms) {
                    hyps.extend(lits);
                }
            }
        }
        let disjuncts = self.negations(&self.goal.clone(), &mut atoms)?;
        if atoms.is_empty() {
            return None;
        }
        for lits in disjuncts {
            if self.out_of_time() {
                return None;
            }
            let mut problem = crate::cutsat::Problem::new();
            let mut ok = true;
            for (k, (_, nat)) in atoms.iter().enumerate() {
                if *nat {
                    ok &= problem.assume(Affine::constant(0), Relation::Le, Affine::atom(k)).is_ok();
                }
            }
            for (k, lit) in hyps.iter().chain(&lits).enumerate() {
                ok &= assume(&mut problem, lit, atoms.len() + k).is_some();
            }
            if !ok {
                trace(|| "a literal does not fit CutSat".into());
                continue;
            }
            let limits = crate::cutsat::Limits { max_steps: CUTSAT_STEPS, max_cases: CUTSAT_STEPS / 4 };
            let outcome = problem.solve(limits);
            let Ok((_, crate::cutsat::Outcome::Model { values, .. })) = outcome else {
                trace(|| format!("CutSat: {:?}", outcome.map(|(_, o)| o)));
                continue;
            };
            trace(|| format!("CutSat's model {values:?} over {} atoms", atoms.len()));
            let value = |k: usize| values.get(k).copied().unwrap_or(0);
            // Each atom a variable (or a word's `toNat`) fixes that
            // variable; every other variable keeps its first value.
            let mut chosen: Vec<Option<Z>> = vec![None; self.vars.len()];
            let mut unknowns = Vec::new();
            for (k, (atom, _)) in atoms.iter().enumerate() {
                match self.atom_var(atom) {
                    Some(v) => chosen[v] = Some(value(k)),
                    None => unknowns.push((k, self.el.display_rough_term(&self.cx, atom, &[]))),
                }
            }
            if unknowns.is_empty()
                && let Some(values) = self.instantiate(&chosen)
                && self.refutes(&values)
            {
                return Some(Ok(self.found(&values, true, "an integer model of the hypotheses and the negated goal")));
            }
            if !unknowns.is_empty() {
                let mut assignment: Vec<(String, String)> = Vec::new();
                for (v, c) in chosen.iter().enumerate() {
                    if let Some(c) = c {
                        assignment.push((self.vars[v].name.clone(), c.to_string()));
                    }
                }
                for (k, shown) in &unknowns {
                    assignment.push((shown.clone(), value(*k).to_string()));
                }
                return Some(Err(Found {
                    assignment,
                    confirmed: false,
                    unknowns: unknowns.into_iter().map(|(_, s)| format!("`{s}`")).collect(),
                    hypotheses: Vec::new(),
                    goal: None,
                    wraps: Vec::new(),
                    engine: "CutSat over the hypotheses and the negated goal",
                }));
            }
        }
        None
    }

    /// The variable an atom stands for: a local, or a word local's `toNat`.
    fn atom_var(&self, atom: &Rc<Term>) -> Option<usize> {
        let local = match &**atom {
            Term::Var(LocalVar(k)) => *k,
            _ => {
                let args = named_args(self.el, atom, "bitvec::BitVec::toNat")?;
                match &***args.last()? {
                    Term::Var(LocalVar(k)) => *k,
                    _ => return None,
                }
            }
        };
        let n = self.locals.len();
        let i = n.checked_sub(1 + local as usize)?;
        match self.locals.get(i)? {
            Local::Var(v) => Some(*v),
            _ => None,
        }
    }

    /// Candidate indices for a model: a variable the model fixes gets that
    /// value (elaborated afresh unless it is already a candidate).
    fn instantiate(&mut self, chosen: &[Option<Z>]) -> Option<Vec<usize>> {
        let mut out = Vec::with_capacity(chosen.len());
        for (v, c) in chosen.iter().enumerate() {
            let Some(c) = c else {
                out.push(0);
                continue;
            };
            let carrier = self.vars[v].carrier?;
            let src = match carrier {
                Carrier::Nat | Carrier::Word(_) if *c < 0 => return None,
                Carrier::Word(w) if *c >= pow2(w) => return None,
                _ => c.to_string(),
            };
            let existing = self.vars[v].candidates.iter().position(|(t, _)| self.read(t, carrier) == Some(Value::Num(*c)) || self.read(t, carrier) == Some(Value::Word(match carrier { Carrier::Word(w) => w, _ => 0 }, *c)));
            let k = match existing {
                Some(k) => k,
                None => {
                    let (ty, level) = (self.vars[v].ty.clone(), self.vars[v].level.clone());
                    let term = self.closed_value(&src, &ty, &level)?;
                    let shown = self.read(&term, carrier).map(|v| v.render()).unwrap_or(src);
                    self.vars[v].candidates.push((term, shown));
                    self.vars[v].candidates.len() - 1
                }
            };
            out.push(k);
        }
        Some(out)
    }

    /// `p` as a conjunction of linear literals (`positive`), or its negation
    /// as one; `None` when it is not one.
    fn conjuncts(&self, p: &Prop, positive: bool, atoms: &mut Vec<(Rc<Term>, bool)>) -> Option<Vec<Lit>> {
        match (p, positive) {
            (Prop::Rel { rel, carrier, lhs, rhs }, _) => {
                let nat = match carrier {
                    Carrier::Nat => true,
                    Carrier::Int => false,
                    _ => return None,
                };
                let l = self.linear(lhs, nat, atoms, 0)?;
                let r = self.linear(rhs, nat, atoms, 0)?;
                let relation = match (rel, positive) {
                    (Rel::Eq, true) => Relation::Eq,
                    (Rel::Le, true) => Relation::Le,
                    (Rel::Lt, true) => Relation::Lt,
                    (Rel::Eq, false) => Relation::Ne,
                    (Rel::Le, false) => Relation::Gt,
                    (Rel::Lt, false) => Relation::Ge,
                };
                Some(vec![(l, relation, r)])
            }
            (Prop::Not(q), _) => self.conjuncts(q, !positive, atoms),
            (Prop::And(a, b), true) => {
                let mut out = self.conjuncts(a, true, atoms)?;
                out.extend(self.conjuncts(b, true, atoms)?);
                Some(out)
            }
            (Prop::Or(a, b), false) => {
                let mut out = self.conjuncts(a, false, atoms)?;
                out.extend(self.conjuncts(b, false, atoms)?);
                Some(out)
            }
            (Prop::Imp(a, b), false) => {
                let mut out = self.conjuncts(a, true, atoms)?;
                out.extend(self.conjuncts(b, false, atoms)?);
                Some(out)
            }
            _ => None,
        }
    }

    /// The negated goal as a disjunction of conjunctions of literals.
    fn negations(&self, goal: &Prop, atoms: &mut Vec<(Rc<Term>, bool)>) -> Option<Vec<Vec<Lit>>> {
        match goal {
            Prop::And(a, b) => {
                let mut out = self.negations(a, atoms)?;
                out.extend(self.negations(b, atoms)?);
                Some(out)
            }
            Prop::Imp(a, b) => {
                let assumed = self.conjuncts(a, true, atoms)?;
                Some(self.negations(b, atoms)?.into_iter().map(|mut lits| {
                    lits.extend(assumed.iter().cloned());
                    lits
                }).collect())
            }
            // `¬(x = y)` fails where `x = y`.
            Prop::Not(q) => Some(vec![self.conjuncts(q, true, atoms)?]),
            p => Some(vec![self.conjuncts(p, false, atoms)?]),
        }
    }

    /// A `Nat` (`nat`) or `Int` term as an affine form over atoms.
    fn linear(&self, t: &Rc<Term>, nat: bool, atoms: &mut Vec<(Rc<Term>, bool)>, depth: u32) -> Option<Affine> {
        if depth > 32 {
            return None;
        }
        if nat {
            if let Some(n) = self.el.goal_oracle().nat_value(&self.cx.gamma, t, 64) {
                return Some(Affine::constant(Z::from(n)));
            }
            if let Term::Succ(inner) = &**t {
                return self.linear(inner, nat, atoms, depth + 1)?.checked_add(&Affine::constant(1)).ok();
            }
        } else if let Some(Value::Num(n)) = self.closed_int(t) {
            return Some(Affine::constant(n));
        }
        let (add, mul, sub) = if nat {
            ("nat::Nat::add", "nat::Nat::mul", None)
        } else {
            ("int::Int::add", "int::Int::mul", Some("int::Int::sub"))
        };
        if let Some(args) = named_args(self.el, t, add)
            && let [a, b] = args.as_slice()
        {
            return self.linear(a, nat, atoms, depth + 1)?.checked_add(&self.linear(b, nat, atoms, depth + 1)?).ok();
        }
        if let Some(sub) = sub
            && let Some(args) = named_args(self.el, t, sub)
            && let [a, b] = args.as_slice()
        {
            return self.linear(a, nat, atoms, depth + 1)?.checked_sub(&self.linear(b, nat, atoms, depth + 1)?).ok();
        }
        if let Some(args) = named_args(self.el, t, mul)
            && let [a, b] = args.as_slice()
        {
            let (la, lb) = (self.linear(a, nat, atoms, depth + 1)?, self.linear(b, nat, atoms, depth + 1)?);
            return if la.coeffs.is_zero() {
                lb.checked_scale(la.constant).ok()
            } else if lb.coeffs.is_zero() {
                la.checked_scale(lb.constant).ok()
            } else {
                Some(self.atom(t, nat, atoms))
            };
        }
        if !nat
            && let Some(args) = named_args(self.el, t, "int::Int::OfNat")
            && let [n] = args.as_slice()
        {
            return self.linear(n, true, atoms, depth + 1);
        }
        Some(self.atom(t, nat, atoms))
    }

    fn atom(&self, t: &Rc<Term>, nat: bool, atoms: &mut Vec<(Rc<Term>, bool)>) -> Affine {
        let k = match atoms.iter().position(|(a, _)| **a == **t) {
            Some(k) => k,
            None => {
                atoms.push((Rc::clone(t), nat));
                atoms.len() - 1
            }
        };
        Affine::atom(k)
    }

    fn closed_int(&self, t: &Rc<Term>) -> Option<Value> {
        let closed = t.unshift_local(self.cx.gamma.len() as u32)?;
        self.read(&Rc::new(closed), Carrier::Int)
    }

    // -- engine 2: bounded enumeration -----------------------------------------

    fn enumerate(&mut self) -> Option<Found> {
        let sizes: Vec<usize> = self.vars.iter().map(|v| v.candidates.len()).collect();
        let longest = sizes.iter().copied().max().unwrap_or(0);
        let mut tried = 0usize;
        // Smallest first: every assignment whose largest index is `cap`
        // before any with a larger one.
        for cap in 0..longest {
            let mut values = vec![0usize; sizes.len()];
            loop {
                if values.iter().zip(&sizes).all(|(v, s)| v < s) && values.contains(&cap) && values.iter().all(|v| *v <= cap) {
                    tried += 1;
                    if tried > MAX_ASSIGNMENTS || (tried % 32 == 0 && self.out_of_time()) {
                        return None;
                    }
                    if self.refutes(&values) {
                        return Some(self.found(&values, true, "evaluating small values"));
                    }
                }
                // Next tuple with every index at most `cap`.
                let mut k = 0;
                loop {
                    if k == values.len() {
                        break;
                    }
                    values[k] += 1;
                    if values[k] <= cap.min(sizes[k].saturating_sub(1)) {
                        break;
                    }
                    values[k] = 0;
                    k += 1;
                }
                if k == values.len() {
                    break;
                }
            }
        }
        None
    }

    // -- reporting --------------------------------------------------------------

    fn found(&self, values: &[usize], confirmed: bool, engine: &'static str) -> Found {
        let delta = self.subst(values);
        let assignment = self.vars.iter().zip(values).map(|(v, k)| (v.name.clone(), v.candidates[*k].1.clone())).collect();
        let mut hypotheses = Vec::new();
        for local in &self.locals {
            if let Local::Hyp(name, p) = local
                && let Some(inst) = self.instance(p, &delta)
            {
                hypotheses.push(format!("{name}: {inst}"));
            }
        }
        let goal = self.instance(&self.goal, &delta);
        let mut wraps = Vec::new();
        let mut terms = Vec::new();
        collect_terms(&self.goal, &mut terms);
        for local in &self.locals {
            if let Local::Hyp(_, p) = local {
                collect_terms(p, &mut terms);
            }
        }
        for t in terms {
            self.wraps(&t, &delta, &mut wraps, 0);
        }
        wraps.dedup();
        Found { assignment, confirmed, unknowns: Vec::new(), hypotheses, goal, wraps, engine }
    }

    /// A relation's instance: `` `l < na + nd` is `0 < 0` ``.
    fn instance(&self, p: &Prop, delta: &LocalSubst) -> Option<String> {
        let Prop::Rel { rel, carrier, lhs, rhs } = p else {
            return match p {
                Prop::Not(q) => self.instance(q, delta).map(|s| format!("not ({s})")),
                _ => None,
            };
        };
        let l = self.read(&Rc::new(lhs.apply_local(delta)), *carrier)?;
        let r = self.read(&Rc::new(rhs.apply_local(delta)), *carrier)?;
        let ls = self.el.display_rough_term(&self.cx, lhs, &[]);
        let rs = self.el.display_rough_term(&self.cx, rhs, &[]);
        let sym = rel.symbol();
        Some(if *rel == Rel::Eq && !matches!(carrier, Carrier::Nat | Carrier::Int) {
            format!("LHS `{ls}` = {}, RHS `{rs}` = {}", l.render(), r.render())
        } else {
            format!("`{ls} {sym} {rs}` is `{} {sym} {}`", l.render(), r.render())
        })
    }

    /// Word additions, subtractions and multiplications in `t` whose
    /// mathematical result leaves `[0, 2^w)` under `delta`.
    fn wraps(&self, t: &Rc<Term>, delta: &LocalSubst, out: &mut Vec<String>, depth: u32) {
        if depth > 12 {
            return;
        }
        for (name, op) in [("bitvec::BitVec::add", '+'), ("bitvec::BitVec::sub", '-'), ("bitvec::BitVec::mul", '*')] {
            let Some(args) = named_args(self.el, t, name) else { continue };
            let [.., a, b] = args.as_slice() else { continue };
            trace(|| format!("word arithmetic `{}`", self.el.display_rough_term(&self.cx, t, &[])));
            let read = |x: &Rc<Term>| -> Option<(u32, Z)> {
                let closed = Rc::new(x.apply_local(delta));
                self.to_nat.iter().filter_map(|(w, f)| Some((*w, f.clone()?))).find_map(|(w, f)| {
                    let n = self.nat(&Rc::new(Term::AppAt { fun: f, arg: Rc::clone(&closed) }))?;
                    Some((w, n))
                })
            };
            if let (Some((w, x)), Some((_, y))) = (read(a), read(b)) {
                let exact = match op {
                    '+' => x.checked_add(y),
                    '-' => x.checked_sub(y),
                    _ => x.checked_mul(y),
                };
                if let Some(exact) = exact
                    && (exact < 0 || exact >= pow2(w))
                {
                    let shown = self.el.display_rough_term(&self.cx, t, &[]);
                    let wrapped = exact.rem_euclid(pow2(w));
                    out.push(format!(
                        "`{shown}` wraps around: {} {op} {} = {exact} in Nat, but {} in BitVec({w}); a no-overflow premise such as `{}` is missing",
                        render_word(w, x),
                        render_word(w, y),
                        render_word(w, wrapped),
                        match op {
                            '+' => format!("a.toNat() + b.toNat() < 2^{w}"),
                            '-' => "b.toNat() <= a.toNat()".to_string(),
                            _ => format!("a.toNat() * b.toNat() < 2^{w}"),
                        }
                    ));
                }
            }
            for arg in [a, b] {
                self.wraps(arg, delta, out, depth + 1);
            }
            return;
        }
        let mut cur: &Term = t;
        while let Some((fun, arg)) = crate::spelling::app_of(cur) {
            self.wraps(arg, delta, out, depth + 1);
            cur = fun;
        }
    }
}

/// One literal as CutSat's `=`, `<=` and `≠` take it, `<` and `>`
/// tightened by one over the integers.
fn assume(problem: &mut crate::cutsat::Problem, (l, rel, r): &Lit, index: usize) -> Option<()> {
    let one = Affine::constant(1);
    match rel {
        Relation::Eq | Relation::Le => problem.assume(l.clone(), *rel, r.clone()).ok(),
        Relation::Lt => problem.assume(l.checked_add(&one).ok()?, Relation::Le, r.clone()).ok(),
        Relation::Ge => problem.assume(r.clone(), Relation::Le, l.clone()).ok(),
        Relation::Gt => problem.assume(r.checked_add(&one).ok()?, Relation::Le, l.clone()).ok(),
        Relation::Ne => problem.assume_ne(l.checked_sub(r).ok()?, index).ok(),
    }
}

fn collect_terms(p: &Prop, out: &mut Vec<Rc<Term>>) {
    match p {
        Prop::Rel { lhs, rhs, .. } => {
            out.push(Rc::clone(lhs));
            out.push(Rc::clone(rhs));
        }
        Prop::Not(q) => collect_terms(q, out),
        Prop::And(a, b) | Prop::Or(a, b) | Prop::Imp(a, b) => {
            collect_terms(a, out);
            collect_terms(b, out);
        }
        Prop::Opaque(_) => {}
    }
}

/// A value's source as an expression.
fn parse_value(src: &str) -> Option<Expr> {
    // Only parsed, never elaborated: the statement is a placeholder.
    let wrapper = format!("theorem __counterexample_value(): 0 = 0 {{ {src} }}");
    let mut file = parse_file(&wrapper).ok()?;
    match file.items.pop()? {
        Item::Decl(decl) => Some(*decl.body.result),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Type shapes
// ---------------------------------------------------------------------------

/// A type as its spelling names it: `List<Nat>`, `BitVec(64)`, `u64`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct TyShape {
    head: String,
    args: Vec<TyShape>,
    /// A numeric argument, `BitVec(64)`'s.
    width: Option<u32>,
}

impl TyShape {
    fn parse(s: &str) -> Option<TyShape> {
        let (shape, rest) = Self::parse_at(s.trim())?;
        rest.trim().is_empty().then_some(shape)
    }

    fn parse_at(s: &str) -> Option<(TyShape, &str)> {
        let s = s.trim_start();
        let end = s.find(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':')).unwrap_or(s.len());
        if end == 0 {
            return None;
        }
        let head = s[..end].to_string();
        let mut rest = &s[end..];
        let mut args = Vec::new();
        let mut width = None;
        if let Some(r) = rest.strip_prefix('<') {
            rest = r;
            loop {
                let (arg, r) = Self::parse_at(rest)?;
                args.push(arg);
                let r = r.trim_start();
                if let Some(r) = r.strip_prefix(',') {
                    rest = r;
                } else {
                    rest = r.strip_prefix('>')?;
                    break;
                }
            }
        } else if let Some(r) = rest.strip_prefix('(') {
            let close = r.find(')')?;
            width = Some(r[..close].trim().parse().ok()?);
            rest = &r[close + 1..];
        }
        Some((TyShape { head, args, width }, rest))
    }

    /// A field's declared type.
    fn of_ty(t: &heather_syntax::Ty) -> Option<TyShape> {
        match &t.kind {
            heather_syntax::TyKind::Nat => Some(TyShape { head: "Nat".into(), args: Vec::new(), width: None }),
            heather_syntax::TyKind::Named { name, args } => {
                let args = args.iter().map(Self::of_ty).collect::<Option<Vec<_>>>()?;
                Some(TyShape { head: name.clone(), args, width: None })
            }
            _ => None,
        }
    }

    /// Type parameters replaced by the arguments the use gives.
    fn substitute(&self, params: &[String], args: &[TyShape]) -> TyShape {
        if self.args.is_empty()
            && let Some(k) = params.iter().position(|p| *p == self.head)
            && let Some(a) = args.get(k)
        {
            return a.clone();
        }
        TyShape { head: self.head.clone(), args: self.args.iter().map(|a| a.substitute(params, args)).collect(), width: self.width }
    }

    /// `BitVec(w)`'s, or `u64`'s, width.
    fn word_width(&self) -> Option<u32> {
        let short = self.head.rsplit("::").next().unwrap_or(&self.head);
        match (short, self.width) {
            ("BitVec", Some(w)) if (1..=128).contains(&w) => Some(w),
            (u, None) if u.len() > 1 && u.starts_with('u') => u[1..].parse().ok().filter(|w| (1..=128).contains(w)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn type_shapes_parse_as_spelled() {
        let s = TyShape::parse("List<Option<Nat>>").unwrap();
        assert_eq!(s.head, "List");
        assert_eq!(s.args[0].head, "Option");
        assert_eq!(s.args[0].args[0].head, "Nat");
        assert_eq!(TyShape::parse("BitVec(64)").unwrap().word_width(), Some(64));
        assert_eq!(TyShape::parse("u8").unwrap().word_width(), Some(8));
        assert_eq!(TyShape::parse("Nat").unwrap().word_width(), None);
        assert!(TyShape::parse("Nat -> Nat").is_none());
    }

    #[test]
    fn values_render_as_source() {
        let nil = Value::Ctor("List".into(), "Nil".into(), vec![]);
        let one = Value::Ctor("List".into(), "Cons".into(), vec![Value::Num(1), nil.clone()]);
        assert_eq!(one.render(), "[1]");
        assert_eq!(Value::Ctor("Int".into(), "NegSucc".into(), vec![Value::Num(0)]).render(), "-1");
        assert_eq!(Value::Word(64, (1i128 << 64) - 1).render(), "18446744073709551615 (2^64 - 1)");
        assert_eq!(Value::Ctor("Option".into(), "Some".into(), vec![Value::Num(3)]).render(), "Some(3)");
    }
}
