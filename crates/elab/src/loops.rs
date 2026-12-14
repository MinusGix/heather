//! `for x in xs { body }` in pure code (docs/language/sequencing-surface-design.md
//! §5.2): the loop's body becomes a **named step** over a fold.
//!
//! The parser has already threaded the `let mut` locals the body assigns
//! ([`heather_syntax::LOOP`]): a loop arrives as
//!
//! ```text
//! let #forN = \0loop(xs, λ x => { body; \0state(v̄) }, v̄);
//! let vᵢ: TypeOf(vᵢ) = \0proj(#forN, vᵢ);          // one per local
//! ```
//!
//! and this pass, before the declaration is elaborated, turns it into a
//! family of ordinary declarations, each checked the ordinary way:
//!
//! - with one local `v: T`, `fn f#step(c̄, v: T, x: E) → T { body; v }`;
//! - with several, `record f#State { v₁: T₁, … }` and
//!   `fn f#step(c̄, #s: f#State, x: E) → f#State { let vᵢ = #s.vᵢ; …; body;
//!   f#State(v̄) }`;
//! - and `f` itself, with the loop replaced by `xs.foldl(λ #s x =>
//!   f#step(c̄, #s, x), v)` (or `f#State(v̄)`) and each `\0proj` by the state
//!   or its field.
//!
//! `c̄` are the captures: the locals in scope at the loop that the body
//! mentions, at the types the [`BinderTys`] oracle recovers, after every
//! solver parameter of `f` (a body's operators may resolve through them).
//! The step and state are designated `f::step` and `f::State` (with several
//! loops, `f::loop1_step`, …; §5.4), the spellings proofs cite.
//!
//! A `while c decreases m { body }` arrives as the same marker over the
//! header `\0while(decide_bit<c>(), m)` and lifts to `fn f#run(c̄, v̄) → S
//! decreases m`, the body hoisted above `match h: decide_bit<c>() { True =>
//! f#run(c̄, v̄'), False => v̄ }` in SSA form ([`crate::alpha::ssa`]), and the
//! loop to `f#run(c̄, v̄)`; designated `f::run` and `f::run_unfold` (§5.3).
//!
//! In a `runtime fn`, a `while` or counted `for` whose locals and captures
//! are words, with no facts, no receiver and a word's `toNat` as measure,
//! is written where it stands as the library's loop
//! (docs/language/loop-combinator-design.md §6.2):
//! `loop::Loop::steps(loop::Loop::passes(), λ (t: S) =>
//! loop::Step::turn(<test bits>, λ _ => <body; S(v̄′)>, t), S(v̄₀))`, the
//! form the runtime reflector reads as one `Iterate` node. Beside it come
//! the loop's reasoning declarations: `f::loop::step`, a `Pass` whose
//! decrease the found proof gives, `f::loop::of`, the `Loop` it makes, and
//! `f::loop::runs`, the theorem that the written loop is that `Loop`'s
//! `run` (with several loops, `f::loop1_loop::…`).
//!
//! Nothing here is trusted: a wrong capture or type is refused by the
//! checker at the generated declaration.

use heather_syntax::{
    Arm, Block, CtorDecl, Decl, DeclKind, Expr, ExprKind, FieldDecl, InductiveDecl, LamBinder, MatchForm, Param,
    ParamOrigin, Pat, Span, Stmt, Ty, TyKind,
};

use crate::measure::{self, Binder, BinderTys};
use crate::{R, err};

/// What a declaration with loops lowers to, in elaboration order.
pub(crate) enum Part {
    State(InductiveDecl),
    Decl(Decl),
}

/// The lowered family, and the designed spellings to install after it.
pub(crate) struct Family {
    pub(crate) parts: Vec<Part>,
    /// The counted loops lifted as `mut self` methods of the declaration's
    /// receiver type (minted names, in the order they are elaborated): a
    /// prefix generator over the declaration runs over each of them too.
    pub(crate) methods: Vec<String>,
    /// `f_unfold : f(x̄) = <the lowered body>` by `refl` (§7.1), attempted
    /// after the family and skipped, with its reason recorded, if refused.
    /// None for a `decreases` function, whose equation the measure
    /// lowering writes.
    pub(crate) unfold: Option<Decl>,
    pub(crate) designations: Vec<(String, String)>,
    /// Where a combinator loop's step owes its decrease, and the measure:
    /// a refusal there is reworded to name it.
    pub(crate) decreases: Vec<(Span, String)>,
}

fn loop_parts(e: &Expr) -> Option<(&Expr, &LamBinder, &Block, Vec<&str>)> {
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    if args.len() < 2 || !matches!(&head.kind, ExprKind::Var(n) if n == heather_syntax::LOOP) {
        return None;
    }
    let ExprKind::Lam { binders, body } = &args[1].kind else { return None };
    let ExprKind::Block(b) = &body.kind else { return None };
    let vars = args[2..]
        .iter()
        .map(|a| match &a.kind {
            ExprKind::Var(n) => Some(n.as_str()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((&args[0], binders.first()?, b, vars))
}

/// Does the declaration's body hold a `for` over a range of numerals?
pub(crate) fn has_numeral_range(decl: &Decl) -> bool {
    let e = Expr { kind: ExprKind::Block(Box::new(decl.body.clone())), span: decl.body.span };
    let mut found = false;
    crate::surface::walk_expr(&e, &mut |x| {
        if let Some((iter, ..)) = loop_parts(x)
            && let Some((lo, hi)) = range_parts(iter)
        {
            found |= matches!(lo.kind, ExprKind::Num(_)) && matches!(hi.kind, ExprKind::Num(_));
        }
    });
    found
}

/// Does the declaration's body hold a `for` over a range whose bounds are
/// not both numerals (`0..xs.len()`), which [`Ranges::Counted`] may count?
pub(crate) fn has_bounded_range(decl: &Decl) -> bool {
    let e = Expr { kind: ExprKind::Block(Box::new(decl.body.clone())), span: decl.body.span };
    let mut found = false;
    crate::surface::walk_expr(&e, &mut |x| {
        if let Some((iter, ..)) = loop_parts(x)
            && let Some((lo, hi)) = range_parts(iter)
        {
            found |= !(matches!(lo.kind, ExprKind::Num(_)) && matches!(hi.kind, ExprKind::Num(_)));
        }
    });
    found
}

/// Does the declaration's body hold a lowered loop?
pub(crate) fn has_loop(decl: &Decl) -> bool {
    let e = Expr { kind: ExprKind::Block(Box::new(decl.body.clone())), span: decl.body.span };
    let mut found = false;
    crate::surface::walk_expr(&e, &mut |x| {
        found |= loop_parts(x).is_some();
    });
    found
}

fn count_loops(b: &Block) -> usize {
    let e = Expr { kind: ExprKind::Block(Box::new(b.clone())), span: b.span };
    // Signed: the walk meets a loop before the loops inside it, so a step
    // with two loops takes the count below zero before they add back.
    let mut n: isize = 0;
    crate::surface::walk_expr(&e, &mut |x| {
        if let Some((_, _, body, _)) = loop_parts(x) {
            // A nested loop is the step's, counted when the step is lowered.
            n += 1;
            n -= count_loops(body) as isize;
        }
    });
    n as usize
}

/// A declaration's name past its type's qualifier, `f` of `T::f`.
fn base_name(name: &str) -> &str { name.rsplit("::").next().unwrap_or(name) }

fn var(name: &str, span: Span) -> Expr { Expr { kind: ExprKind::Var(name.into()), span } }

/// A loop's fact restated at its result: each `(local, field)` read as
/// that field of the result (`recv`), `j` as `result.value`. Each read
/// takes the span of the name it replaces, so two reads in one fact are
/// two expressions to a cache keyed by span (`Cx::dot_receiver`).
fn at_result(fact: &Ty, fields: &[(&str, &str)], recv: &dyn Fn(Span) -> Expr) -> Ty {
    let read = |x: &Expr| -> Option<Expr> {
        let ExprKind::Var(n) = &x.kind else { return None };
        let (_, f) = fields.iter().find(|(l, _)| l == n)?;
        Some(Expr {
            kind: ExprKind::Dot { recv: Box::new(recv(x.span)), name: f.to_string(), tyargs: vec![], args: None, named: vec![] },
            span: x.span,
        })
    };
    let mut out = fact.clone();
    let mut restate = |e: &mut Expr| {
        crate::alpha::walk_expr_mut(e, &mut |x| match read(x) {
            Some(r) => {
                *x = r;
                true
            }
            None => false,
        })
    };
    match &mut out.kind {
        TyKind::Squash(inner) => match &mut inner.kind {
            TyKind::OfExpr(e) => restate(e),
            _ => {
                return fields.iter().fold(fact.clone(), |t, (l, f)| {
                    let at = fact.span;
                    let field = Expr { kind: ExprKind::Dot { recv: Box::new(recv(at)), name: f.to_string(), tyargs: vec![], args: None, named: vec![] }, span: at };
                    measure::subst_surface_ty(&t, l, &field)
                });
            }
        },
        TyKind::OfExpr(e) => restate(e),
        _ => {}
    }
    out
}

fn call(head: Expr, args: Vec<Expr>, span: Span) -> Expr {
    Expr {
        kind: ExprKind::App { head: Box::new(head), args, named: vec![], explicit: false, goal_oriented: false },
        span,
    }
}

fn named_ty(name: &str, args: Vec<Ty>, span: Span) -> Ty { Ty { kind: TyKind::Named { name: name.into(), args }, span } }

/// The proof of a loop's fact `∥P∥` passed where the loop starts:
/// `bitvec_omega::found_fact<P>(fact := bv_omega)`, the search written in
/// the caller's scope with its goal named. The caller's own lowering finds
/// it once as a proof of its own (`measure::lift_found`), so every copy of
/// the caller's body names that one proof: a bare `bv_omega` argument was
/// searched again in each copy, and a decrease hypothesis naming the call
/// held a search no tactic could spell
/// (issues/bv-omega-unspellable-fact-refuses-outer-loop-ext.md).
fn found_at_entry(fact: &Param, at: Span) -> Expr { found_at_entry_by(fact, "bv_omega", at) }

/// [`found_at_entry`] by the search `by`.
fn found_at_entry_by(fact: &Param, by: &str, at: Span) -> Expr {
    let inner = match &fact.ty.kind { TyKind::Squash(p) => (**p).clone(), _ => fact.ty.clone() };
    let head = Expr { kind: ExprKind::TyApp { head: Box::new(var(measure::FOUND_FACT, at)), args: vec![inner] }, span: at };
    Expr {
        kind: ExprKind::App {
            head: Box::new(head),
            args: vec![],
            named: vec![heather_syntax::NamedArg { name: "fact".into(), name_span: at, expr: var(by, at), span: at }],
            explicit: false,
            goal_oriented: false,
        },
        span: at,
    }
}

/// The receiver a `Mutated` result returns: the `self` parameter, unless
/// another parameter is a live path (`x: &mut T`,
/// docs/language/sequencing-surface-design.md §24), whose value the result
/// carries instead.
fn mut_receiver(decl: &Decl) -> Option<&Param> {
    if decl.params.iter().any(|p| p.mode == heather_syntax::ParamMode::Write && !p.is_self) {
        return None;
    }
    decl.params.iter().find(|p| p.is_self)
}

fn param(name: &str, ty: Ty, span: Span) -> Param {
    Param {
        name: name.into(),
        ty,
        implicit: false,
        is_self: false,
        solver: None,
        default: None,
        origin: ParamOrigin::Written,
        symbol: None,
        mode: Default::default(),
        span,
    }
}

struct Lift<'a> {
    decl: &'a Decl,
    tys: &'a dyn BinderTys,
    /// Whether a range of numerals counts words (`u64`) rather than
    /// listing `Nat`s ([`Ranges`]).
    ranges: Ranges,
    /// The counted loops lifted as `mut self` methods, by minted name.
    methods: Vec<String>,
    /// Counted loops lifted so far, for their tests' private names.
    next_if: usize,
    /// Whether a `while`'s body runs inside its test's `True` arm rather
    /// than above the test: under `DynamicScope::let_redexes`, where the
    /// body's `let`s are binders that run where they stand.
    tested_body: bool,
    loops: usize,
    next: usize,
    parts: Vec<Part>,
    designations: Vec<(String, String)>,
    /// What the last loop lifted leaves known after it: each invariant
    /// fact restated at the loop's result, and the call of the theorem
    /// that proves it ([`Lift::keeps`]), for [`Lift::block_after`] to bind.
    held: Vec<Held>,
    /// The tests known where the walk is (a `True` arm of `decide_bit<P>()`,
    /// as an `if` and a lifted loop spell their tests), each with the
    /// length of the scope where it became known: a loop below passes on
    /// the ones it cannot change ([`Lift::free_facts`]).
    known: Vec<(Ty, usize)>,
    /// Whether loops are given the facts they cannot change at all.
    free: bool,
    /// Each combinator loop's decrease: its span and the measure written.
    decreases: Vec<(Span, String)>,
    /// The span of a `mut self` method that the last loop lifted carries
    /// though it only reads it ([`Lift::adopt_span`]): no `\0proj` reads it
    /// back, so [`Lift::block_after`] rebinds it to the loop's `after`.
    adopted: Option<String>,
}

/// An invariant fact after its loop: `fact` over the loop's state, the
/// receiver `receiver` and the local `local` the loop returns, and
/// `proof`, the call of the theorem proving it at the loop's result.
struct Held {
    fact: Ty,
    receiver: String,
    local: String,
    proof: Expr,
    /// A combinator loop's fact is a field of its answer, which also holds
    /// every local by name: `Some(field)`, and the fact restated by field
    /// (docs/language/loop-combinator-design.md §5).
    field: Option<(String, Vec<String>)>,
    /// A lifted `f#run`'s fact (`Lift::keeps_run`): each local read off the
    /// loop's result, the result itself (`None`, one local) or its
    /// `f#State` field (`Some(v)`).
    reads: Option<Vec<(String, Option<String>)>>,
}

/// A fact restated at a value: each local `v` of `reads` replaced by
/// `recv` itself (`None`) or its field (`Some(f)`), each read at the span of
/// the name it replaces, as [`at_result`] reads.
fn at_value(fact: &Ty, reads: &[(String, Option<String>)], recv: &dyn Fn(Span) -> Expr) -> Ty {
    let read = |x: &Expr| -> Option<Expr> {
        let ExprKind::Var(n) = &x.kind else { return None };
        let (_, f) = reads.iter().find(|(l, _)| l == n)?;
        Some(match f {
            None => recv(x.span),
            Some(f) => Expr { kind: ExprKind::Dot { recv: Box::new(recv(x.span)), name: f.clone(), tyargs: vec![], args: None, named: vec![] }, span: x.span },
        })
    };
    let mut out = fact.clone();
    let restate = |e: &mut Expr| {
        crate::alpha::walk_expr_mut(e, &mut |x| match read(x) {
            Some(r) => {
                *x = r;
                true
            }
            None => false,
        })
    };
    match &mut out.kind {
        TyKind::Squash(inner) => match &mut inner.kind {
            TyKind::OfExpr(e) => restate(e),
            _ => {
                return reads.iter().fold(fact.clone(), |t, (l, f)| {
                    let at = fact.span;
                    let value = match f {
                        None => recv(at),
                        Some(f) => Expr { kind: ExprKind::Dot { recv: Box::new(recv(at)), name: f.clone(), tyargs: vec![], args: None, named: vec![] }, span: at },
                    };
                    measure::subst_surface_ty(&t, l, &value)
                });
            }
        },
        TyKind::OfExpr(e) => restate(e),
        _ => {}
    }
    out
}

/// How a loop's result holds its state, for the `\0proj`s after it: the
/// one local itself, a field of `f#State` per local, or a `Mutated` whose
/// `after` is the receiver of a `mut self` method and whose `value` is the
/// one other local beside it.
#[derive(Clone)]
enum Shape {
    Single,
    Record,
    Mutated { receiver: String },
    /// A `Mutated` whose `after` is the receiver and whose `value` is the
    /// `f#State` of the other locals.
    MutatedRecord { receiver: String },
}

impl Shape {
    fn of(single: bool) -> Shape { if single { Shape::Single } else { Shape::Record } }
}

/// A local in scope: its name, and its type once one is needed.
#[derive(Clone)]
struct Local {
    name: String,
    written: Option<Ty>,
    value: Option<Expr>,
}

impl<'a> Lift<'a> {
    /// The scope's surface types, in order, inferring each local's from its
    /// value under the ones before it. `None` where the oracle declines.
    fn typed(&self, scope: &[Local]) -> Vec<Binder> {
        let mut out: Vec<Binder> = Vec::new();
        for l in scope {
            let ty = match &l.written {
                // `x := e` annotates its alias with the type of `x` before it.
                Some(Ty { kind: TyKind::TypeOf(e), .. }) => match &e.kind {
                    ExprKind::Var(n) if *n == l.name => out.iter().rev().find(|b| b.name == l.name).and_then(|b| b.ty.clone()),
                    _ => self.infer(&out, e),
                },
                Some(t) => Some(t.clone()),
                None => l.value.as_ref().and_then(|v| self.infer(&out, v)),
            };
            out.push(Binder::new(l.name.clone(), ty, None));
        }
        out
    }

    /// `e`'s surface type under the part of `scope` it reads: the locals it
    /// mentions and those their types mention, each at its last binding.
    /// `None` where one of them is untyped or the oracle declines.
    fn infer(&self, scope: &[Binder], e: &Expr) -> Option<Ty> {
        let mut keep = vec![false; scope.len()];
        let mut changed = true;
        let live = |i: usize| !scope[i + 1..].iter().any(|c| c.name == scope[i].name);
        for i in 0..scope.len() {
            keep[i] = live(i) && measure::mentions_context(e, &scope[i].name);
        }
        while changed {
            changed = false;
            for i in 0..scope.len() {
                if keep[i] || !live(i) {
                    continue;
                }
                let needed = (0..scope.len()).any(|j| keep[j] && scope[j].ty.as_ref().is_some_and(|t| measure::mentions_ty(t, &scope[i].name)));
                if needed {
                    keep[i] = true;
                    changed = true;
                }
            }
        }
        let selected: Vec<Binder> = scope.iter().zip(&keep).filter(|(_, k)| **k).map(|(b, _)| b.clone()).collect();
        if selected.iter().any(|b| b.ty.is_none()) {
            return None;
        }
        self.tys.infer_local(self.decl, &[], &selected, e)
    }

    /// The declaration's solver parameters, which a lifted loop takes
    /// first: a body's operators may resolve through them.
    fn solver_params(&self) -> Vec<Param> { self.decl.params.iter().filter(|p| p.solver.is_some()).cloned().collect() }

    /// The declaration's parameters that only the types of a loop's
    /// captures or state mention (`{n: u64}` of a receiver at `Bytes(n)`,
    /// or the same `n` once an outer loop's lifting has made it a capture),
    /// captured too, first: a lifted loop takes them as it takes any
    /// capture, so its calls and its own recursion pass them.
    fn implicit_captures<'t>(&self, captures: &mut Vec<(String, Ty)>, tys: impl Iterator<Item = &'t Ty>) {
        let tys: Vec<Ty> = tys.cloned().chain(captures.iter().map(|(_, t)| t.clone())).collect();
        let found: Vec<(String, Ty)> = self
            .decl
            .params
            .iter()
            .filter(|p| p.solver.is_none() && p.default.is_none())
            .filter(|p| !captures.iter().any(|(n, _)| *n == p.name))
            .filter(|p| tys.iter().any(|t| measure::mentions_ty(t, &p.name)))
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect();
        captures.splice(0..0, found);
    }

    /// The facts known where a loop starts that it cannot change, which it
    /// is given as it is given its invariant's, so its body and its own
    /// loops read them without an `invariant` naming them
    /// (docs/language/sequencing-surface-design.md §23.6): a test it runs
    /// under, and a fact in scope (`h: ∥P∥`: a parameter, an outer loop's
    /// invariant, a fact an earlier loop keeps). Each one names no local the
    /// loop assigns, nor one rebound since it became known, and only typed
    /// locals; the receiver of a `mut self` loop only as `r.len()` where its
    /// type carries its length.
    fn free_facts(&self, scope: &[Local], vars: &[&str]) -> Vec<Ty> {
        if !self.free {
            return Vec::new();
        }
        let typed = self.typed(scope);
        let receiver = self.decl.params.iter().find(|p| p.is_self && value_indexed(&p.ty)).map(|p| p.name.clone());
        let held = scope.iter().enumerate().filter_map(|(i, l)| match l.written.as_ref().map(|t| &t.kind) {
            Some(TyKind::Squash(p)) => Some(((**p).clone(), i + 1)),
            _ => None,
        });
        let mut out: Vec<Ty> = Vec::new();
        for (fact, at) in held.chain(self.known.iter().cloned()) {
            let read = match &receiver {
                Some(r) if vars.contains(&r.as_str()) => without_len(&fact, r),
                _ => fact.clone(),
            };
            let mut names: Vec<&str> = typed.iter().map(|b| b.name.as_str()).filter(|n| measure::mentions_ty(&read, n)).collect();
            names.dedup();
            let unchanged = names.iter().all(|n| {
                !vars.contains(n)
                    && !n.starts_with('#')
                    && !scope[at.min(scope.len())..].iter().any(|l| l.name == *n)
                    && typed.iter().rev().find(|b| b.name == *n).is_some_and(|b| b.ty.is_some())
            });
            if unchanged && !out.iter().any(|o| format!("{o:?}") == format!("{fact:?}")) {
                out.push(fact);
            }
        }
        out
    }

    /// The receiver of a `mut self` method when it is among a loop's state
    /// with at most one other local beside it (the position of that local
    /// in `vars`): such a loop is lifted as a `mut self` method of the
    /// receiver's type, which returns the other local
    /// (docs/language/sequencing-surface-design.md §23).
    fn receiver_in(&self, vars: &[&str]) -> Option<(Param, Option<usize>)> {
        if !matches!(&self.decl.result.kind, TyKind::Named { name, .. } if name == heather_syntax::MUTATED_RECORD) {
            return None;
        }
        let r = mut_receiver(self.decl)?;
        let at = vars.iter().position(|v| *v == r.name)?;
        match vars.len() {
            1 => Some((r.clone(), None)),
            2 => Some((r.clone(), Some(1 - at))),
            _ => None,
        }
    }

    /// A loop's body with the loops in it written first, where the loop is
    /// written in place (`Lift::lift_steps_over`): they are lowered under
    /// the enclosing scope and the loop's own counter (`extra`).
    fn nested(&mut self, body: &Block, scope: &[Local], extra: &[(String, Ty)]) -> R<Block> {
        let whole = Expr { kind: ExprKind::Block(Box::new(body.clone())), span: body.span };
        if !contains_loop(&whole) {
            return Ok(body.clone());
        }
        // Each loop's names carry its number once there are two.
        self.loops = self.loops.max(2);
        let mut inner: Vec<Local> = scope.to_vec();
        inner.extend(extra.iter().map(|(n, t)| Local { name: n.clone(), written: Some(t.clone()), value: None }));
        self.block(body.clone(), &mut inner)
    }

    /// The span a `runtime fn` writes among a loop's state: its `mut self`
    /// receiver, a `List<u8>` or a `Bytes(n)`, beside any number of other
    /// locals.
    fn span_receiver(&self, vars: &[&str]) -> Option<Param> {
        if !matches!(&self.decl.result.kind, TyKind::Named { name, .. } if name == heather_syntax::MUTATED_RECORD) {
            return None;
        }
        let r = mut_receiver(self.decl)?;
        (vars.contains(&r.name.as_str()) && (is_span(&r.ty) || is_bytes(&r.ty))).then(|| r.clone())
    }

    /// A `runtime fn`'s loop that reads the span its `mut self` receiver
    /// is but stores nothing into it: the parser has not threaded the span,
    /// so it is a capture. It is carried as the loop's state all the same,
    /// unchanged, so the loop is written in place over `Mutated<span, S>`
    /// (`Lift::lift_steps_over`) and its body runs under its test, as a
    /// loop that stores does; the capture is moved to the state.
    fn adopt_span<'v>(&mut self, vars: &mut Vec<&'v str>, state_tys: &mut Vec<Ty>, captures: &mut Vec<(String, Ty)>)
    where
        'a: 'v,
    {
        let decl: &'a Decl = self.decl;
        let Some(r) = mut_receiver(decl) else { return };
        if self.free || vars.contains(&r.name.as_str()) || !self.solver_params().is_empty() {
            return;
        }
        let Some(at) = captures.iter().position(|(n, _)| *n == r.name) else { return };
        if !matches!(&decl.result.kind, TyKind::Named { name, .. } if name == heather_syntax::MUTATED_RECORD) || !(is_span(&r.ty) || is_bytes(&r.ty)) {
            return;
        }
        // Only where the rest is words, as the loop written in place needs:
        // otherwise the loop is lifted as before, the span a capture.
        let mut kept = captures.clone();
        let (_, t) = kept.remove(at);
        let mut tys = state_tys.clone();
        tys.push(t);
        let mut implied = kept.clone();
        self.implicit_captures(&mut implied, tys.iter());
        if !(state_tys.iter().all(is_u64) && implied.iter().all(|(_, t)| is_u64(t))) {
            return;
        }
        *captures = kept;
        *state_tys = tys;
        vars.push(r.name.as_str());
        self.adopted = Some(r.name.clone());
    }

    /// The name of a loop lifted as a method of the receiver's type,
    /// `T::f_loop`, or `T::f_loop2`, … where `f` has several.
    fn method_name(&self) -> String {
        if self.loops == 1 { format!("{}_loop", self.decl.name) } else { format!("{}_loop{}", self.decl.name, self.next) }
    }

    /// The minted and designed names of the next loop's function (`step`
    /// for a `for`, `run` for a `while`) and state record (§5.4).
    fn names(&mut self, word: &str) -> (String, String, String, String) {
        self.next += 1;
        let (step, state) = if self.loops == 1 {
            (word.to_string(), "State".to_string())
        } else {
            (format!("loop{}_{word}", self.next), format!("loop{}_State", self.next))
        };
        (
            format!("{}#{step}", self.decl.name),
            format!("{}#{state}", self.decl.name),
            // A loop inside a lifted loop's own function (`f#run`) is
            // designed under `f::run`, a name a lookup resolves.
            format!("{}::{step}", self.decl.name.replace('#', "::")),
            format!("{}::{state}", self.decl.name.replace('#', "::")),
        )
    }

    /// One block: its statements in order, with the scope they extend.
    fn block(&mut self, b: Block, scope: &mut Vec<Local>) -> R<Block> {
        self.block_after(b, scope, Vec::new())
    }

    /// [`Self::block`] with the loops before it already lowered: `results`
    /// names them for the `\0proj`s in `b` (the rest of a body after a loop
    /// that may `return`, which the parser nests in `\0after`).
    fn block_after(&mut self, mut b: Block, scope: &mut Vec<Local>, mut results: Vec<(String, Shape)>) -> R<Block> {
        let mut stmts = Vec::with_capacity(b.stmts.len());
        // `results`: a loop's name, whether its state is a single local, for
        // its `\0proj`s. With an early exit, the state is read through
        // `#forN#s := #forN.state(init)`, bound once right after the loop.
        let all = std::mem::take(&mut b.stmts);
        // Whether a loop follows statement `i`, which then needs every local
        // before it typed.
        let later: Vec<bool> = (0..all.len())
            .map(|i| all[i + 1..].iter().any(|s| matches!(s, Stmt::Let { expr, .. } if contains_loop(expr))) || contains_loop(&b.result))
            .collect();
        let after_loop = after_parts(&b.result).map(|(l, _)| l);
        let mut deferred_alias: Option<(String, Expr, Span, Vec<Held>)> = None;
        for (i, s) in all.into_iter().enumerate() {
            match s {
                Stmt::Let { name, ty, expr, span, opaque } => {
                    let mut alias = None;
                    let expr = if let Some(read) = self.proj(&expr, &results) {
                        read
                    } else if loop_parts(&expr).is_some() {
                        let (lowered, shape, exit_init) = self.lift(&expr, scope)?;
                        match exit_init {
                            Some(init) => {
                                let s = format!("{name}#s");
                                results.push((s.clone(), shape));
                                alias = Some((s, init));
                            }
                            None => results.push((name.clone(), shape)),
                        }
                        lowered
                    } else {
                        self.expr(expr, scope)?
                    };
                    scope.push(Local { name: name.clone(), written: ty.clone(), value: Some(expr.clone()) });
                    stmts.push(Stmt::Let { name: name.clone(), ty, expr, span, opaque });
                    // A span the loop carried though it only read it: the
                    // code after it reads the span the loop left.
                    if let Some(r) = self.adopted.take() {
                        let after = Expr {
                            kind: ExprKind::Dot { recv: Box::new(var(&name, span)), name: "after".into(), tyargs: vec![], args: None, named: vec![] },
                            span,
                        };
                        scope.push(Local { name: r.clone(), written: None, value: Some(after.clone()) });
                        stmts.push(Stmt::Let { name: r, ty: None, expr: after, span, opaque: false });
                    }
                    let held_now = std::mem::take(&mut self.held);
                    if let Some((s, init)) = alias {
                        if after_loop.as_deref() == Some(name.as_str()) {
                            // For a loop that may `return`, bind `#forN#s = #forN.state(init)`
                            // (and any invariant facts read off it) inside the `_` arm of
                            // `match #forN { Return(#r) => #r, _ => rest }` so `owned fn`
                            // reflects the loop once at the `match` before `.state(init)`.
                            deferred_alias = Some((s, init, span, held_now));
                        } else {
                            for (k, held) in held_now.into_iter().enumerate() {
                                let opaque = held.reads.is_none();
                                let (fact, proof) = match &held.field {
                                    Some((field, locals)) => {
                                        let pairs: Vec<(&str, &str)> = locals.iter().map(|l| (l.as_str(), l.as_str())).collect();
                                        let read = Expr {
                                            kind: ExprKind::Dot { recv: Box::new(var(&name, span)), name: field.clone(), tyargs: vec![], args: None, named: vec![] },
                                            span,
                                        };
                                        (at_result(&held.fact, &pairs, &|at| var(&name, at)), read)
                                    }
                                    None => match &held.reads {
                                        Some(reads) => (at_value(&held.fact, reads, &|at| var(&name, at)), held.proof),
                                        None => (at_result(&held.fact, &[(&held.receiver, "after"), (&held.local, "value")], &|at| var(&name, at)), held.proof),
                                    },
                                };
                                self.next_if += 1;
                                let local = format!("__held{}_{k}", self.next_if);
                                scope.push(Local { name: local.clone(), written: Some(fact.clone()), value: None });
                                stmts.push(Stmt::Let { name: local, ty: Some(fact), expr: proof, span, opaque });
                            }
                            let read = Expr {
                                kind: ExprKind::Dot { recv: Box::new(var(&name, span)), name: "state".into(), tyargs: vec![], args: Some(vec![init]), named: vec![] },
                                span,
                            };
                            scope.push(Local { name: s.clone(), written: None, value: Some(read.clone()) });
                            stmts.push(Stmt::Let { name: s, ty: None, expr: read, span, opaque: false });
                        }
                    } else {
                        // The loop's invariant, at its result: read by the code
                        // after it as the facts in scope (`s[j] := key` after a
                        // loop that keeps `j <= i`).
                        for (k, held) in held_now.into_iter().enumerate() {
                            // A lifted run's fact is an alias, its proof where it
                            // is read: a prefix generator's reflector reads a
                            // `let`'s value as data, and the run's theorem takes
                            // the fact as a parameter it cannot hold.
                            let opaque = held.reads.is_none();
                            let (fact, proof) = match &held.field {
                                Some((field, locals)) => {
                                    let pairs: Vec<(&str, &str)> = locals.iter().map(|l| (l.as_str(), l.as_str())).collect();
                                    let read = Expr {
                                        kind: ExprKind::Dot { recv: Box::new(var(&name, span)), name: field.clone(), tyargs: vec![], args: None, named: vec![] },
                                        span,
                                    };
                                    (at_result(&held.fact, &pairs, &|at| var(&name, at)), read)
                                }
                                None => match &held.reads {
                                    Some(reads) => (at_value(&held.fact, reads, &|at| var(&name, at)), held.proof),
                                    None => (at_result(&held.fact, &[(&held.receiver, "after"), (&held.local, "value")], &|at| var(&name, at)), held.proof),
                                },
                            };
                            self.next_if += 1;
                            let local = format!("__held{}_{k}", self.next_if);
                            scope.push(Local { name: local.clone(), written: Some(fact.clone()), value: None });
                            stmts.push(Stmt::Let { name: local, ty: Some(fact), expr: proof, span, opaque });
                        }
                    }
                }
                other => {
                    if let Stmt::LetRecord { span, .. } | Stmt::LetCode { span, .. } = &other
                        && later[i]
                    {
                        return err("a `for` after a destructuring `let` is not supported yet: bind the record whole", *span);
                    }
                    stmts.push(other);
                }
            }
        }
        b.stmts = stmts;
        let result = std::mem::replace(&mut *b.result, var("", b.span));
        *b.result = match after_parts(&result) {
            // The loop's `Return` is the function's value; anything else
            // runs the rest of the body.
            Some((l, rest)) => {
                let span = result.span;
                let mut prefix: Vec<Stmt> = Vec::new();
                let mut inner = scope.clone();
                if let Some((s, init, aspan, held_now)) = deferred_alias {
                    let read = Expr {
                        kind: ExprKind::Dot { recv: Box::new(var(&l, aspan)), name: "state".into(), tyargs: vec![], args: Some(vec![init]), named: vec![] },
                        span: aspan,
                    };
                    inner.push(Local { name: s.clone(), written: None, value: Some(read.clone()) });
                    prefix.push(Stmt::Let { name: s.clone(), ty: None, expr: read, span: aspan, opaque: false });
                    for (k, held) in held_now.into_iter().enumerate() {
                        let opaque = held.reads.is_none();
                        let (fact, proof) = match &held.field {
                            Some((field, locals)) => {
                                let pairs: Vec<(&str, &str)> = locals.iter().map(|l| (l.as_str(), l.as_str())).collect();
                                let read = Expr {
                                    kind: ExprKind::Dot { recv: Box::new(var(&s, aspan)), name: field.clone(), tyargs: vec![], args: None, named: vec![] },
                                    span: aspan,
                                };
                                (at_result(&held.fact, &pairs, &|at| var(&s, at)), read)
                            }
                            None => match &held.reads {
                                Some(reads) => (at_value(&held.fact, reads, &|at| var(&s, at)), held.proof),
                                None => (at_result(&held.fact, &[(&held.receiver, "after"), (&held.local, "value")], &|at| var(&s, at)), held.proof),
                            },
                        };
                        self.next_if += 1;
                        let local = format!("__held{}_{k}", self.next_if);
                        inner.push(Local { name: local.clone(), written: Some(fact.clone()), value: None });
                        prefix.push(Stmt::Let { name: local, ty: Some(fact), expr: proof, span: aspan, opaque });
                    }
                }
                let rest = match &rest.kind {
                    ExprKind::Block(rb) => {
                        let mut rb = self.block_after((**rb).clone(), &mut inner, results.clone())?;
                        if !prefix.is_empty() {
                            rb.stmts.splice(0..0, prefix);
                        }
                        Expr { span: rest.span, kind: ExprKind::Block(Box::new(rb)) }
                    }
                    _ => {
                        let res = self.expr(rest.clone(), &mut inner)?;
                        if prefix.is_empty() {
                            res
                        } else {
                            Expr { span: rest.span, kind: ExprKind::Block(Box::new(Block { stmts: prefix, result: Box::new(res), ons: Vec::new(), span: rest.span })) }
                        }
                    }
                };
                Expr {
                    kind: ExprKind::Match {
                        form: MatchForm::Match,
                        generated: true,
                        scrut: Box::new(var(&l, span)),
                        eqbind: None,
                        motive: None,
                        arms: vec![
                            Arm { ctor: "Return".into(), default: false, binders: vec![Pat::Var { name: "#r".into(), span }], body: var("#r", span), span },
                            Arm { ctor: "_".into(), default: true, binders: vec![], body: rest, span },
                        ],
                        test: None,
                    },
                    span,
                }
            }
            None => self.expr(result, scope)?,
        };
        Ok(b)
    }

    /// `\0proj(#forN, v)`: the loop's state, or its field `v`.
    fn proj(&self, e: &Expr, results: &[(String, Shape)]) -> Option<Expr> {
        let ExprKind::App { head, args, .. } = &e.kind else { return None };
        if args.len() != 2 || !matches!(&head.kind, ExprKind::Var(n) if n == heather_syntax::PROJ) {
            return None;
        }
        let (ExprKind::Var(l), ExprKind::Var(v)) = (&args[0].kind, &args[1].kind) else { return None };
        let (found, shape) = results.iter().rev().find(|(n, _)| n == l || *n == format!("{l}#s"))?;
        let state = var(found, e.span);
        let field = |name: &str| Expr {
            kind: ExprKind::Dot { recv: Box::new(state.clone()), name: name.to_string(), tyargs: vec![], args: None, named: vec![] },
            span: e.span,
        };
        Some(match shape {
            Shape::Single => state.clone(),
            Shape::Record => field(v),
            Shape::Mutated { receiver } => field(if v == receiver { "after" } else { "value" }),
            Shape::MutatedRecord { receiver } => {
                if v == receiver {
                    field("after")
                } else {
                    Expr {
                        kind: ExprKind::Dot { recv: Box::new(field("value")), name: v.to_string(), tyargs: vec![], args: None, named: vec![] },
                        span: e.span,
                    }
                }
            }
        })
    }

    /// The forms a loop may sit under: blocks, and the bodies of a
    /// statement form's joins.
    fn expr(&mut self, e: Expr, scope: &mut Vec<Local>) -> R<Expr> {
        if !contains_loop(&e) {
            return Ok(e);
        }
        let span = e.span;
        match e.kind {
            ExprKind::Block(b) => {
                let mut inner = scope.clone();
                Ok(Expr { kind: ExprKind::Block(Box::new(self.block(*b, &mut inner)?)), span })
            }
            ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test } => {
                let mut out: Vec<Arm> = Vec::with_capacity(arms.len());
                for mut arm in arms {
                    // A test's own equation, which a lifted loop's `if` binds
                    // under a private name, is read by no source.
                    let private = eqbind.as_deref().is_some_and(|n| n.starts_with("__"));
                    if contains_loop(&arm.body) && (!arm.binders.is_empty() || (eqbind.is_some() && !private)) {
                        return err(
                            "a `for` under a `match` arm that binds is not supported yet: move the loop \
                             out of the arm, or into a function of its own",
                            arm.body.span,
                        );
                    }
                    let mut inner = scope.clone();
                    // Under a test's `True` arm, its proposition is known.
                    let tested = if arm.ctor == "True" { tested_props(&scrut) } else { vec![] };
                    let depth = self.known.len();
                    self.known.extend(tested.into_iter().map(|p| (p, inner.len())));
                    let body = self.expr(arm.body, &mut inner);
                    self.known.truncate(depth);
                    arm.body = body?;
                    out.push(arm);
                }
                Ok(Expr { kind: ExprKind::Match { form, generated, scrut, eqbind, motive, arms: out, test: test.clone() }, span })
            }
            _ => err("a `for` here is not supported yet: write it as a statement of the function's body", span),
        }
    }

    /// A `while`'s measure, where the parser inferred it
    /// (`\0auto_measure(b - a, v, bounded)`, heather_syntax::loop_measure)
    /// read at the type of the local `v`: `b - a` over `Nat`, `(b - a).toNat()`
    /// over `Int`, and over a word only where no pass steps `v` past the
    /// other side of the test, which would wrap.
    fn inferred_measure(&self, measure: &Expr, scope: &[Local]) -> R<Expr> {
        let ExprKind::App { head, args, .. } = &measure.kind else { return Ok(measure.clone()) };
        if !matches!(&head.kind, ExprKind::Var(n) if n == heather_syntax::loop_measure::AUTO_MEASURE) {
            return Ok(measure.clone());
        }
        let [diff, local, bounded] = args.as_slice() else { return Ok(measure.clone()) };
        let ExprKind::Var(v) = &local.kind else { return Ok(measure.clone()) };
        let bounded = matches!(&bounded.kind, ExprKind::Num(k) if k.as_u64() == Some(1));
        let typed = self.typed(scope);
        let ty = typed.iter().rev().find(|b| b.name == *v).and_then(|b| b.ty.clone());
        let span = measure.span;
        let to_nat = || Expr {
            kind: ExprKind::Dot { recv: Box::new(diff.clone()), name: "toNat".into(), tyargs: vec![], args: Some(vec![]), named: vec![] },
            span,
        };
        let is_int = |t: &Ty| matches!(&t.kind, TyKind::Named { name, args } if args.is_empty() && name.rsplit("::").next() == Some("Int"));
        match ty {
            Some(Ty { kind: TyKind::Nat, .. }) => Ok(diff.clone()),
            Some(t) if is_int(&t) => Ok(to_nat()),
            Some(_) if bounded => Ok(to_nat()),
            Some(_) => err(
                format!(
                    "this `while` has no `decreases`, and the measure inferred from its test, `({}).toNat()`, \
                     falls only while `{v}` stays within the other side of the test, and a pass may move `{v}` \
                     past it (a step by more than 1, or a nested loop that does not keep the test's bound), \
                     which over a word may wrap. Step by 1, or give the loop a measure, `while c decreases m \
                     {{ … }}` (issues/loop-auto-decreases-and-monotonicity.md)",
                    crate::traits::render_expr(diff)
                ),
                span,
            ),
            None => err(
                format!(
                    "this `while` has no `decreases`, and the type of `{v}`, whose measure was inferred from \
                     its test, could not be recovered: annotate it, `let mut {v}: T = …;`, or give the loop a \
                     measure, `while c decreases m {{ … }}`"
                ),
                span,
            ),
        }
    }

    /// Lift one loop (module docs): returns its replacement and whether its
    /// state is a single local.
    fn lift(&mut self, e: &Expr, scope: &[Local]) -> R<(Expr, Shape, Option<Expr>)> {
        let (iter, x, body, vars) = loop_parts(e).expect("a loop");
        if let Some((cond, measure, invariant, kept)) = while_parts(iter) {
            let measure = self.inferred_measure(measure, scope)?;
            return self.lift_while(e, scope, cond, &measure, invariant, kept);
        }
        if let Some((lo, hi)) = range_parts(iter) {
            let typed = self.typed(scope);
            if let Some(word) = self.word_range(&typed, &lo, &hi) {
                return self.lift_counted(e, scope, lo, hi, word);
            }
        }
        let span = e.span;
        let typed = self.typed(scope);
        let ty_of = |n: &str| typed.iter().rev().find(|b| b.name == n);
        // The element type: a `for` iterates a `List` this round.
        let iter_ty = self.infer(&typed, iter);
        let elem = match iter_ty.as_ref().map(|t| &t.kind) {
            Some(TyKind::Named { name, args }) if (name == "List" || name.ends_with("::List")) && args.len() == 1 => {
                args[0].clone()
            }
            Some(_) => {
                return err("a `for` iterates a `List` for now (§5.2's other owners are not built yet)", iter.span);
            }
            None => {
                return err(
                    "the type of this `for`'s list could not be recovered, so its step cannot be named: \
                     annotate the locals it reads (`let xs: List<T> = …;`)",
                    iter.span,
                );
            }
        };
        let mut state_tys = Vec::new();
        for v in &vars {
            match ty_of(v).and_then(|b| b.ty.clone()) {
                Some(t) => state_tys.push(t),
                None => {
                    return err(
                        format!("the type of `{v}`, which this `for` assigns, could not be recovered: annotate \
                                 it, `let mut {v}: T = …;`"),
                        span,
                    );
                }
            }
        }
        // Captures, in scope order: the last binding of each name the body
        // mentions, neither the element nor the state.
        let whole = Expr { kind: ExprKind::Block(Box::new(body.clone())), span: body.span };
        let mut captures: Vec<(String, Ty)> = Vec::new();
        for (i, b) in typed.iter().enumerate() {
            if typed[i + 1..].iter().any(|c| c.name == b.name)
                || b.name == x.name
                || vars.contains(&b.name.as_str())
                || b.name.starts_with('#')
                || !measure::mentions_context(&whole, &b.name)
            {
                continue;
            }
            let Some(t) = b.ty.clone() else {
                return err(
                    format!("the type of `{}`, which this `for` reads, could not be recovered: annotate its \
                             `let`", b.name),
                    span,
                );
            };
            captures.push((b.name.clone(), t));
        }
        self.implicit_captures(&mut captures, state_tys.iter());
        let (step, state, step_designed, state_designed) = self.names("step");
        let tyargs = self.state_tyargs(&state_tys, span);
        let single = vars.len() == 1;
        let state_ty = if single { state_tys[0].clone() } else { named_ty(&state, tyargs.clone(), span) };
        let s = "#s";
        // The step's telescope: the declaration's solver parameters, the
        // captures, the state, the element.
        let mut params: Vec<Param> = self.solver_params();
        params.extend(captures.iter().map(|(n, t)| param(n, t.clone(), span)));
        let mut body = body.clone();
        let end = body.result.span;
        // A body that exits early ends in a tree of `\0next`/`\0brk`/`\0ret`
        // leaves (the parser's tail lowering): the step returns `ForStep`.
        let exits = has_leaf(&body.result, &[heather_syntax::NEXT, heather_syntax::BRK, heather_syntax::RET]);
        let returns = has_leaf(&body.result, &[heather_syntax::RET]);
        // No locals (a stateless search that `return`s): the state is the
        // record with no fields, its one value the constructor itself.
        let state_of = |args: Vec<Expr>, at: Span| if single { args.into_iter().next().expect("one local") } else if args.is_empty() { var(&state, at) } else { call(var(&state, at), args, at) };
        if exits {
            let result = std::mem::replace(&mut *body.result, var("", end));
            *body.result = leaves(result, &|m, args, at| {
                let ctor = match m {
                    _ if m == heather_syntax::NEXT => "ForStep::Next",
                    _ if m == heather_syntax::BRK => "ForStep::Break",
                    _ => return call(var("ForStep::Return", at), args, at),
                };
                call(var(ctor, at), vec![state_of(args, at)], at)
            });
        }
        if single {
            params.push(param(vars[0], state_ty.clone(), span));
            if !exits {
                *body.result = var(vars[0], end);
            }
        } else {
            params.push(param(s, state_ty.clone(), span));
            let reads: Vec<Stmt> = vars
                .iter()
                .map(|v| Stmt::Let {
                    name: v.to_string(),
                    ty: None,
                    expr: Expr {
                        kind: ExprKind::Dot { recv: Box::new(var(s, span)), name: v.to_string(), tyargs: vec![], args: None, named: vec![] },
                        span,
                    },
                    span,
                    opaque: false,
                })
                .collect();
            body.stmts.splice(0..0, reads);
            if !exits {
                *body.result = call(var(&state, end), vars.iter().map(|v| var(v, end)).collect(), end);
            }
            self.push_state(&state, &vars, &state_tys, span);
            self.designations.push((state_designed, state.clone()));
        }
        params.push(param(&x.name, elem.clone(), span));
        // `ForStep<S, R>`: `R` is the function's result where the body may
        // `return`, and otherwise never built, so the state's own type.
        let step_ty = if exits {
            let r = if returns { self.decl.result.clone() } else { state_ty.clone() };
            named_ty("ForStep", vec![state_ty.clone(), r], span)
        } else {
            state_ty.clone()
        };
        self.parts.push(Part::Decl(Decl {
            visibility: heather_syntax::Visibility::Public,
            kind: DeclKind::Fn,
            is_meta: false,
            is_evidence: false,
            is_csimp: false,
            is_interface: false, is_spec: false, partial: None,
            value: false,
            elaborates: None,
            name: step.clone(),
            tyvars: self.decl.tyvars.clone(),
            params,
            result: step_ty,
            return_view: None,
            decreases: None,
            depth: None,
            unfolding: Vec::new(),
            body,
            span,
        }));
        self.designations.push((step_designed, step.clone()));
        // `xs.foldl(λ (#s: S) (x: E) => f#step(c̄, #s, x), init)`.
        let mut args: Vec<Expr> = captures.iter().map(|(n, _)| var(n, span)).collect();
        args.push(var(s, span));
        args.push(var("#x", span));
        let lam = Expr {
            kind: ExprKind::Lam {
                binders: vec![
                    LamBinder { name: s.into(), ty: Some(state_ty.clone()), implicit: false, span },
                    LamBinder { name: "#x".into(), ty: Some(elem), implicit: false, span },
                ],
                body: Box::new(call(var(&step, span), args, span)),
            },
            span,
        };
        let init = state_of(vars.iter().map(|v| var(v, span)).collect(), span);
        let member = if exits { "for_in" } else { "foldl" };
        let fold = Expr {
            kind: ExprKind::Dot { recv: Box::new(iter.clone()), name: member.into(), tyargs: vec![], args: Some(vec![lam, init.clone()]), named: vec![] },
            span,
        };
        Ok((fold, Shape::of(single), exits.then_some(init)))
    }
}

impl Lift<'_> {
    /// Lift one `while c decreases m { body }` (§5.3): the recursive
    /// `f#run(c̄, v̄) → S decreases m { match __while_h: decide_bit<c>() { True =>
    /// { body; f#run(c̄, v̄) }, False => v̄ } }`, the state as separate
    /// parameters so the measure obligation reads them plainly, its result
    /// the state as a `for`'s step returns it. The match's equation is what
    /// the obligation's `omega` reads the condition from.
    fn lift_while(&mut self, e: &Expr, scope: &[Local], cond: &Expr, measure: &Expr, invariant: Option<&Expr>, kept: usize) -> R<(Expr, Shape, Option<Expr>)> {
        let (_, x, body, vars) = loop_parts(e).expect("a loop");
        let span = e.span;
        // A body that `break`s, `continue`s, or `return`s ends in a tree of
        // `\0next`/`\0brk`/`\0ret` leaves (the parser's tail lowering): each
        // `\0next` goes round, each `\0brk` answers the state as it stands
        // there, and when `\0ret` appears the loop returns `ForStep<S, R>`.
        let returns = has_leaf(&body.result, &[heather_syntax::RET]);
        let exits = has_leaf(&body.result, &[heather_syntax::NEXT, heather_syntax::BRK, heather_syntax::RET]);
        let typed = self.typed(scope);
        let ty_of = |n: &str| typed.iter().rev().find(|b| b.name == n);
        let mut state_tys = Vec::new();
        for v in &vars {
            match ty_of(v).and_then(|b| b.ty.clone()) {
                Some(t) => state_tys.push(t),
                None => {
                    return err(
                        format!("the type of `{v}`, which this `while` assigns, could not be recovered: annotate \
                                 it, `let mut {v}: T = …;`"),
                        span,
                    );
                }
            }
        }
        // The facts it cannot change, passed on as its invariant's are.
        let free = self.free_facts(scope, &vars);
        // Under a prefix generator, the facts a nested loop was given for
        // the enclosing loop's decrease (`__startN <= i`, `i <= n`) are not
        // parameters of the loop it compiles, which would be erased ones the
        // generator does not take on a recursion: they are kept by theorems
        // about the loop's result instead (`Lift::keeps_run`,
        // issues/loop-nested-facts-on-lifted-run-path.md). A loop that is a
        // method of its receiver keeps them as before.
        let mut written = invariant_facts(invariant);
        let given: Vec<Ty> = if !self.free && kept > 0 && kept <= written.len() && self.receiver_in(&vars).is_none() {
            written.split_off(written.len() - kept)
        } else {
            Vec::new()
        };
        let reads_invariant = |name: &str| {
            if given.is_empty() { invariant.is_some_and(|p| measure::mentions_context(p, name)) } else { written.iter().any(|t| measure::mentions_ty(t, name)) }
        };
        // Captures: what the body, the condition, the measure or a fact reads.
        let whole = Expr { kind: ExprKind::Block(Box::new(body.clone())), span: body.span };
        let mut captures: Vec<(String, Ty)> = Vec::new();
        for (i, b) in typed.iter().enumerate() {
            if typed[i + 1..].iter().any(|c| c.name == b.name)
                || b.name == x.name
                || vars.contains(&b.name.as_str())
                || b.name.starts_with('#')
                || !(measure::mentions_context(&whole, &b.name)
                    || measure::mentions_context(cond, &b.name)
                    || measure::mentions_context(measure, &b.name)
                    || reads_invariant(&b.name)
                    || free.iter().any(|p| measure::mentions_ty(p, &b.name)))
            {
                continue;
            }
            let Some(t) = b.ty.clone() else {
                return err(
                    format!("the type of `{}`, which this `while` reads, could not be recovered: annotate its \
                             `let`", b.name),
                    span,
                );
            };
            captures.push((b.name.clone(), t));
        }
        let mut vars = vars;
        if invariant.is_none() && measured_word(measure).is_some() {
            self.adopt_span(&mut vars, &mut state_tys, &mut captures);
        }
        self.implicit_captures(&mut captures, state_tys.iter());
        // The invariant's facts: parameters `__invN_k: ∥P_k∥` after the
        // state, each found (`bv_omega`) where the loop starts and where a
        // round recurs, and assumed in the body (a search for a condition
        // releases them). Squashed, so two proofs of one are one, as the
        // companions of a `decreases` function need.
        self.next_if += 1;
        let mut facts: Vec<Param> = written
            .into_iter()
            .enumerate()
            .map(|(k, p)| param(&format!("__inv{}_{k}", self.next_if), Ty { span: p.span, kind: TyKind::Squash(Box::new(p)) }, span))
            .collect();
        // The free facts after the invariant's: kept by the loop with
        // nothing to prove, and known after it already.
        let explicit = facts.len();
        facts.extend(
            free.into_iter()
                .enumerate()
                .map(|(k, p)| param(&format!("__free{}_{k}", self.next_if), Ty { span: p.span, kind: TyKind::Squash(Box::new(p)) }, span)),
        );
        let found = |at: Span| -> Vec<Expr> { facts.iter().map(|_| var("bv_omega", at)).collect() };
        // At a `mut self` receiver with one other local, the loop is a
        // method of the receiver's type returning that local.
        // In a `runtime fn` over a span, a loop whose state is the span and
        // words is the library's `Loop::steps` over `Mutated<span, S>`,
        // written where it stands (`Lift::lift_steps` with the receiver).
        if !self.free
            && !exits
            && facts.is_empty()
            && given.is_empty()
            && measured_word(measure).is_some()
            && captures.iter().all(|(_, t)| is_u64(t))
            && self.solver_params().is_empty()
            && let Some(r) = self.span_receiver(&vars)
        {
            let others: Vec<usize> = (0..vars.len()).filter(|&k| vars[k] != r.name).collect();
            if !others.is_empty() && others.iter().all(|&k| is_u64(&state_tys[k])) {
                let names: Vec<String> = others.iter().map(|&k| vars[k].to_string()).collect();
                let tys: Vec<Ty> = others.iter().map(|&k| state_tys[k].clone()).collect();
                let at: Vec<Expr> = names.iter().map(|v| var(v, span)).collect();
                let word = measured_word(measure).expect("a word's measure").clone();
                let body = self.nested(body, scope, &[])?;
                return self.lift_steps_over(span, &body, &captures, &names, &tys, cond, at.clone(), at, measure, &word, Some((r.name.clone(), r.ty.clone())));
            }
        }
        if let Some((r, Some(k))) = self.receiver_in(&vars) {
            if exits {
                return err("`break` and `continue` in a `while` over a `mut self` receiver are not built yet: end the \
                            loop through its condition", span);
            }
            return self.lift_while_method(span, body, captures, r, (vars[k], state_tys[k].clone()), cond, measure, facts, explicit);
        }
        // Outside a prefix generator, a `while` is the loop combinator
        // (docs/language/loop-combinator-design.md §5). A `runtime fn`'s
        // loops are lifted until its reflector reads the combinator.
        if self.free {
            return self.lift_while_loop(span, body, captures, &vars, &state_tys, cond, measure, facts, explicit, exits, returns);
        }
        // In a `runtime fn`, a loop over words is the library's
        // `Loop::steps` where it stands, which the reflector reads as one
        // node (`Lift::lift_steps`): its locals and captures `u64`s, no
        // stated fact (a fact would be a field the words cannot rebuild)
        // and a word's measure. The rest stay lifted for now
        // (docs/language/loop-combinator-design.md §6.2).
        // A body spread into tail position (a nested loop's facts reaching
        // the decrease, heather_syntax::loop_measure) ends in `\0next`
        // leaves, each a next state of its own; a `break` or `return` stays lifted.
        let words_only = state_tys.iter().all(is_u64) && captures.iter().all(|(_, t)| is_u64(t)) && self.solver_params().is_empty();
        let only_next = !has_tail_leaf(&body.result, &[heather_syntax::BRK, heather_syntax::RET]);
        if words_only && only_next && facts.is_empty() && given.is_empty() && self.receiver_in(&vars).is_none() && measured_word(measure).is_some() {
            let names: Vec<String> = vars.iter().map(|v| v.to_string()).collect();
            let at: Vec<Expr> = vars.iter().map(|v| var(v, span)).collect();
            let word = measured_word(measure).expect("a word's measure").clone();
            // A loop nested in it is lowered where it stands, so what it
            // keeps is in scope at the decrease.
            let body = self.nested(body, scope, &[])?;
            return self.lift_steps(span, &body, &captures, &names, &state_tys, cond, at.clone(), at, measure, &word);
        }
        let (run, state, run_designed, state_designed) = self.names("run");
        let tyargs = self.state_tyargs(&state_tys, span);
        let single = vars.len() == 1;
        let state_ty = if single { state_tys[0].clone() } else { named_ty(&state, tyargs, span) };
        let state_of = |at: Span| {
            let args: Vec<Expr> = vars.iter().map(|v| var(v, at)).collect();
            if single { args.into_iter().next().expect("one local") } else if args.is_empty() { var(&state, at) } else { call(var(&state, at), args, at) }
        };
        if !single {
            self.push_state(&state, &vars, &state_tys, span);
            self.designations.push((state_designed, state.clone()));
        }
        let solvers = self.solver_params();
        if !solvers.is_empty() {
            self.implicit_captures(&mut captures, state_tys.iter().chain(solvers.iter().map(|p| &p.ty)));
        }
        // Captures named by a solver parameter's type (e.g. `op` in
        // `Monoid<T>(op)`) must precede the solver parameters; captures whose
        // types use a solver parameter (e.g. `h: x.to_nat() = 1` under
        // `NatArith<N>`) follow them.
        let mut pre_captures: Vec<(String, Ty)> = Vec::new();
        let mut post_captures: Vec<(String, Ty)> = Vec::new();
        for c in &captures {
            if solvers.iter().any(|s| measure::mentions_ty(&s.ty, &c.0)) {
                pre_captures.push(c.clone());
            } else {
                post_captures.push(c.clone());
            }
        }
        let mut params: Vec<Param> = pre_captures.iter().map(|(n, t)| param(n, t.clone(), span)).collect();
        params.extend(solvers.iter().map(|p| Param { solver: None, implicit: false, ..p.clone() }));
        params.extend(post_captures.iter().map(|(n, t)| param(n, t.clone(), span)));
        params.extend(vars.iter().zip(&state_tys).map(|(v, t)| param(v, t.clone(), span)));
        params.extend(facts.iter().cloned());
        let args = |at: Span| -> Vec<Expr> {
            pre_captures
                .iter()
                .map(|(n, _)| var(n, at))
                .chain(solvers.iter().map(|p| var(&p.name, at)))
                .chain(post_captures.iter().map(|(n, _)| var(n, at)))
                .chain(vars.iter().map(|v| var(v, at)))
                .chain(found(at))
                .collect()
        };
        // The body runs before the condition's match, in SSA form, so the
        // condition placed after its `let`s still reads the parameters (the
        // `decreases` lowering deshadows on its own, `alpha::deshadow`). Hoisted
        // above the match, the lets are what every arm sees; the `False` arm
        // ignores them (the body is pure), and the match's equation is about
        // the parameters, which the obligation compares.
        //
        // Under `DynamicScope::let_redexes` the body goes inside the `True`
        // arm instead: there its `let`s are kernel binders the reflector
        // runs where they stand, and a pass's `io::read` must not run when
        // the test says the loop is done.
        let mut again = body.clone();
        let end = again.result.span;
        // The self-call by its base name: a member recurses under it, and a
        // qualified one is not yet in scope while the member is checked.
        // With exits, each `\0next` leaf is that call and each `\0brk` the
        // state there (the leaves name the locals as they stand).
        let done_of = |at: Span| {
            if returns {
                call(var("list::Next", at), vec![state_of(at)], at)
            } else {
                state_of(at)
            }
        };
        if exits {
            let result = std::mem::replace(&mut *again.result, var("", end));
            *again.result = leaves(result, &|m, ret_args, at| {
                if m == heather_syntax::NEXT {
                    call(var(base_name(&run), at), args(at), at)
                } else if m == heather_syntax::BRK {
                    if returns {
                        call(var("list::Break", at), vec![state_of(at)], at)
                    } else {
                        state_of(at)
                    }
                } else {
                    call(var("list::Return", at), ret_args, at)
                }
            });
        } else {
            *again.result = call(var(base_name(&run), end), args(end), end);
        }
        let telescope: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        crate::alpha::ssa(&mut again, &telescope);
        let again = if self.tested_body {
            let pass = Expr { kind: ExprKind::Block(Box::new(again)), span: body.span };
            let tested = self.tested(cond, pass, &|| done_of(span), span);
            Block { stmts: vec![], result: Box::new(tested), ons: vec![], span }
        } else {
            let next = std::mem::replace(&mut *again.result, var("", end));
            *again.result = self.tested(cond, next, &|| done_of(span), span);
            again
        };
        let run_result = if returns {
            named_ty("list::ForStep", vec![state_ty.clone(), self.decl.result.clone()], span)
        } else {
            state_ty
        };
        self.parts.push(Part::Decl(Decl {
            visibility: heather_syntax::Visibility::Public,
            kind: DeclKind::Fn,
            is_meta: false,
            is_interface: false, is_spec: false, partial: None,
            unfolding: Vec::new(),
            is_evidence: false,
            is_csimp: false,
            value: false,
            elaborates: None,
            name: run.clone(),
            tyvars: self.decl.tyvars.clone(),
            params: params.clone(),
            result: run_result,
            return_view: None,
            decreases: Some(measure.clone()),
            depth: None,
            body: again,
            span,
        }));
        // A prefix generator over the declaration runs over the loop too, so
        // a `runtime fn`'s loop is compiled and its call can be; by its
        // designed name, which a lookup resolves (a minted one has a `#`).
        self.methods.push(run_designed.clone());
        // A `decreases` function's equation, `f#run_unfold`, is a member
        // proofs cite too (§7.3).
        self.designations.push((measure::unfold_name(&run_designed), measure::unfold_name(&run)));
        self.designations.push((run_designed.clone(), run.clone()));
        let entry: Vec<Expr> = pre_captures
            .iter()
            .map(|(n, _)| var(n, span))
            .chain(solvers.iter().map(|p| var(&p.name, span)))
            .chain(post_captures.iter().map(|(n, _)| var(n, span)))
            .chain(vars.iter().map(|v| var(v, span)))
            .chain(facts.iter().map(|f| found_at_entry(f, span)))
            .collect();
        // What the loop keeps, at its result: each invariant fact, by a
        // theorem of its own along the loop, for the code after it and for
        // an enclosing loop's decrease (`__startN <= i` and `i <= n`, which
        // a nested loop is given, issues/loop-nested-facts-on-lifted-run-path.md).
        // A loop whose solver parameters its calls leave to unification is
        // not inducted on.
        if !returns && (explicit > 0 || !given.is_empty()) && self.solver_params().is_empty() {
            let reads: Vec<(String, Option<String>)> =
                vars.iter().map(|v| (v.to_string(), if single { None } else { Some(v.to_string()) })).collect();
            let held_of = |theorem: String, fact: Ty, proof_args: Vec<Expr>| Held {
                fact,
                receiver: String::new(),
                local: String::new(),
                proof: call(var(&theorem, span), proof_args, span),
                field: None,
                reads: Some(reads.clone()),
            };
            // The invariant's, each at the loop's own fact parameter.
            let keeps = self.keeps_run(&run, &params, &params, &reads, &facts[..explicit], "keeps", span);
            let mut held: Vec<Held> = keeps.into_iter().zip(&facts).map(|(t, f)| held_of(t, f.ty.clone(), entry.clone())).collect();
            // The given ones, from where the loop starts: the theorem takes
            // what they read beside the loop's parameters, and each of them
            // at the start, found there as a fact parameter is.
            if !given.is_empty() {
                let mut theorem_params = params.clone();
                let mut extra: Vec<Expr> = Vec::new();
                for (i, b) in typed.iter().enumerate() {
                    if typed[i + 1..].iter().any(|c| c.name == b.name)
                        || theorem_params.iter().any(|p| p.name == b.name)
                        || !given.iter().any(|t| measure::mentions_ty(t, &b.name))
                    {
                        continue;
                    }
                    let Some(t) = b.ty.clone() else { return err(format!("the type of `{}`, which this `while` keeps a fact about, could not be recovered: annotate its `let`", b.name), span) };
                    theorem_params.push(param(&b.name, t, span));
                    extra.push(var(&b.name, span));
                }
                let premises: Vec<Param> = given
                    .iter()
                    .enumerate()
                    .map(|(k, p)| param(&format!("__given{}_{k}", self.next_if), Ty { span: p.span, kind: TyKind::Squash(Box::new(p.clone())) }, span))
                    .collect();
                theorem_params.extend(premises.iter().cloned());
                let keeps = self.keeps_run(&run, &params, &theorem_params, &reads, &premises, "given", span);
                // A snapshot's fact (`__startN <= i`, the snapshot taken
                // just before the loop) holds where it starts as `x <= x`,
                // which `omega` reads over the word's `toNat` as it stands,
                // with no carry for `bv_omega` to rule out (`i + 1`).
                let snapshot = |f: &Param| typed.iter().any(|b| b.name.starts_with("__start") && measure::mentions_ty(&f.ty, &b.name));
                let args: Vec<Expr> = entry
                    .iter()
                    .cloned()
                    .chain(extra)
                    .chain(premises.iter().map(|f| found_at_entry_by(f, if snapshot(f) { "omega" } else { "bv_omega" }, span)))
                    .collect();
                held.extend(keeps.into_iter().zip(&premises).map(|(t, f)| held_of(t, f.ty.clone(), args.clone())));
            }
            self.held = held;
        }
        Ok((call(var(&run, span), entry, span), Shape::of(single), returns.then(|| state_of(span))))
    }

    /// A `while` as the loop combinator (docs/language/loop-combinator-design.md §5):
    ///
    /// ```text
    /// record f#State(c̄ the fields need) { v̄, __invN_k: ∥P_k∥ }
    /// fn f#step(c̄, #s: f#State) → Pass<f#State, f#State>(λ #t => m[#t], #s) {
    ///     let v̄ = #s.v̄; let __invN_k = #s.__invN_k;
    ///     match c { True => { body; Again(Lower(next := f#State(v̄, found), less := found)) }, False => Done(#s) }
    /// }
    /// ```
    ///
    /// and the loop `Loop(measure := λ #t => m[#t], step := λ #t =>
    /// f#step(c̄, #t)).run(f#State(v̄, found))`. The facts are fields of the
    /// state, so the step never meets a state where one fails; each is found
    /// where a pass goes round, under the tests that lead there, as the
    /// decrease is. After the loop each invariant fact is read off its answer.
    ///
    /// The library's names are spelled qualified (`loop::Loop`, `loop::Pass`,
    /// `loop::Again`, …): a module in scope may declare a constructor of the
    /// same base name (`rt`'s `Tm::Loop`, `function_ir`'s `Node::Loop`), and
    /// then `Loop<S, S>(…)` does not infer, so `.run` on it reads as an
    /// ambient `run` (issues/loop-nested-break-in-pure-fn-unbound-run.md).
    #[allow(clippy::too_many_arguments)]
    fn lift_while_loop(
        &mut self,
        span: Span,
        body: &Block,
        captures: Vec<(String, Ty)>,
        vars: &[&str],
        state_tys: &[Ty],
        cond: &Expr,
        measure: &Expr,
        facts: Vec<Param>,
        explicit: usize,
        exits: bool,
        returns: bool,
    ) -> R<(Expr, Shape, Option<Expr>)> {
        let (step, state, step_designed, state_designed) = self.names("step");
        // The state's value parameters: the captures its fields' types name.
        let field_tys: Vec<Ty> = state_tys.iter().cloned().chain(facts.iter().map(|f| f.ty.clone())).collect();
        let valparams: Vec<(String, Ty)> = captures
            .iter()
            .filter(|(n, _)| field_tys.iter().any(|t| measure::mentions_ty(t, n)))
            .cloned()
            .collect();
        let tyargs = self.state_tyargs(&state_tys, span);
        // `f#State<T̄>(c̄)`: a value parameter is applied as `Bytes(n)` is.
        let state_ty = if valparams.is_empty() {
            Ty { kind: TyKind::Named { name: state.clone(), args: tyargs.clone() }, span }
        } else {
            let head = if tyargs.is_empty() {
                var(&state, span)
            } else {
                Expr { kind: ExprKind::TyApp { head: Box::new(var(&state, span)), args: tyargs.clone() }, span }
            };
            Ty { kind: TyKind::OfExpr(Box::new(call(head, valparams.iter().map(|(n, _)| var(n, span)).collect(), span))), span }
        };
        let fields: Vec<String> = vars.iter().map(|v| v.to_string()).chain(facts.iter().map(|f| f.name.clone())).collect();
        self.parts.push(Part::State(InductiveDecl {
            visibility: heather_syntax::Visibility::Public,
            name: state.clone(),
            params: self.decl.tyvars.iter().map(|t| t.name.clone()).collect(),
            valparams: valparams.iter().map(|(n, t)| param(n, t.clone(), span)).collect(),
            varies: None,
            ctors: vec![CtorDecl {
                name: state.clone(),
                fields: fields
                    .iter()
                    .zip(&field_tys)
                    .map(|(v, t)| FieldDecl { name: Some(v.clone()), ty: t.clone(), default: None, span })
                    .collect(),
                result: None,
                span,
            }],
            is_record: true,
            is_codata: false,
            index: None,
            extends: Vec::new(),
            span,
        }));
        self.designations.push((state_designed, state.clone()));
        let field_of = |recv: &str, f: &str, at: Span| Expr {
            kind: ExprKind::Dot { recv: Box::new(var(recv, at)), name: f.to_string(), tyargs: vec![], args: None, named: vec![] },
            span: at,
        };
        // The measure at a state `#t`: each local read off it.
        let measure_at = |recv: &str, at: Span| -> Expr {
            let reads: Vec<(String, Expr)> = vars.iter().map(|v| (v.to_string(), field_of(recv, v, at))).collect();
            let map: Vec<(&str, &Expr)> = reads.iter().map(|(n, e)| (n.as_str(), e)).collect();
            measure::subst(measure, &map, &mut Vec::new())
        };
        let lam = |binder: &str, ty: &Ty, body: Expr, at: Span| Expr {
            kind: ExprKind::Lam {
                binders: vec![LamBinder { name: binder.to_string(), ty: Some(ty.clone()), implicit: false, span: at }],
                body: Box::new(body),
            },
            span: at,
        };
        let measure_fn = |at: Span| lam("__loop_t", &state_ty, measure_at("__loop_t", at), at);
        let found = |ty: &Ty, at: Span| -> Expr {
            // `{ let __found: P = <closer>; squash(__found) }`: the fact
            // stated as written, where the pass's locals are its new
            // values, and proved as a `decreases` obligation is (`omega`,
            // then `bv_omega` over words, which it sees only outside the
            // squash), the facts in scope released.
            let (ty, squash) = match &ty.kind {
                TyKind::Squash(p) => (&**p, true),
                _ => (ty, false),
            };
            let result = if squash { call(var("squash", at), vec![var("__found", at)], at) } else { var("__found", at) };
            Expr {
                kind: ExprKind::Block(Box::new(Block {
                    stmts: vec![Stmt::Let {
                        name: "__found".into(),
                        ty: Some(ty.clone()),
                        expr: var(measure::CLOSER, at),
                        span: at,
                        opaque: true,
                    }],
                    result: Box::new(result),
                    ons: vec![],
                    span: at,
                })),
                span: at,
            }
        };
        let squashed = |t: Ty, at: Span| Ty { kind: TyKind::Squash(Box::new(t)), span: at };
        let lt = |a: Expr, b: Expr, at: Span| Ty {
            kind: TyKind::OfExpr(Box::new(call(var("nat::Nat::Lt", at), vec![a, b], at))),
            span: at,
        };
        // The step: the locals and facts read off the state, then the test.
        let mut stmts: Vec<Stmt> = fields
            .iter()
            .map(|f| Stmt::Let { name: f.clone(), ty: None, expr: field_of("__loop_s", f, span), span, opaque: false })
            .collect();
        let mut again = body.clone();
        let end = again.result.span;
        let next = call(
            var(&state, end),
            vars.iter().map(|v| var(v, end)).chain(facts.iter().map(|f| found(&f.ty, end))).collect(),
            end,
        );
        // At the measure's span, so a refusal names it (`Family::decreases`).
        let at = measure.span;
        let less = found(&squashed(lt(measure.clone(), measure_at("__loop_s", at), at), at), at);
        self.decreases.push((at, crate::traits::render_expr(measure)));
        let lower = Expr {
            kind: ExprKind::App {
                head: Box::new(var("loop::Lower", end)),
                args: vec![],
                named: vec![
                    heather_syntax::NamedArg { name: "next".into(), name_span: end, expr: next.clone(), span: end },
                    heather_syntax::NamedArg { name: "less".into(), name_span: end, expr: less, span: end },
                ],
                explicit: false,
                goal_oriented: false,
            },
            span: end,
        };
        let res_ty = if returns {
            named_ty("list::ForStep", vec![state_ty.clone(), self.decl.result.clone()], span)
        } else {
            state_ty.clone()
        };
        // With exits, each `\0next` leaf goes round, each `\0brk` is `Done`
        // at the state there, and each `\0ret` is `Done(ForStep::Return(e))`.
        if exits {
            let result = std::mem::replace(&mut *again.result, var("", end));
            *again.result = leaves(result, &|m, ret_args, at| {
                if m == heather_syntax::NEXT {
                    call(var("loop::Again", at), vec![lower.clone()], at)
                } else if m == heather_syntax::BRK {
                    let v = if returns { call(var("list::Break", at), vec![next.clone()], at) } else { next.clone() };
                    call(var("loop::Done", at), vec![v], at)
                } else {
                    call(var("loop::Done", at), vec![call(var("list::Return", at), ret_args, at)], at)
                }
            });
        } else {
            *again.result = call(var("loop::Again", end), vec![lower], end);
        }
        let done = || {
            let v = if returns {
                call(var("list::Next", span), vec![var("__loop_s", span)], span)
            } else {
                var("__loop_s", span)
            };
            call(var("loop::Done", span), vec![v], span)
        };
        let tested = self.tested(cond, Expr { kind: ExprKind::Block(Box::new(again)), span: body.span }, &done, span);
        // `Pass<S, R>(measure, #s)`.
        let pass_head = Expr {
            kind: ExprKind::TyApp { head: Box::new(var("loop::Pass", span)), args: vec![state_ty.clone(), res_ty.clone()] },
            span,
        };
        let pass_ty = Ty { kind: TyKind::OfExpr(Box::new(call(pass_head, vec![measure_fn(span), var("__loop_s", span)], span))), span };
        let mut params: Vec<Param> = self.solver_params();
        params.extend(captures.iter().map(|(n, t)| param(n, t.clone(), span)));
        params.push(param("__loop_s", state_ty.clone(), span));
        self.parts.push(Part::Decl(Decl {
            visibility: heather_syntax::Visibility::Public,
            kind: DeclKind::Fn,
            is_meta: false,
            is_interface: false, is_spec: false,
            partial: None,
            unfolding: Vec::new(),
            is_evidence: false,
            is_csimp: false,
            value: false,
            elaborates: None,
            name: step.clone(),
            tyvars: self.decl.tyvars.clone(),
            params,
            result: pass_ty,
            return_view: None,
            decreases: None,
            depth: None,
            body: Block { stmts, result: Box::new(tested), ons: vec![], span },
            span,
        }));
        self.designations.push((step_designed, step.clone()));
        // The loop, from the locals as they are and the facts found here.
        let start = call(
            var(&state, span),
            vars.iter().map(|v| var(v, span)).chain(facts.iter().map(|f| found(&f.ty, span))).collect(),
            span,
        );
        let mut step_head = var(&step, span);
        if !self.decl.tyvars.is_empty() {
            step_head = Expr {
                kind: ExprKind::TyApp {
                    head: Box::new(step_head),
                    args: self.decl.tyvars.iter().map(|t| named_ty(&t.name, vec![], span)).collect(),
                },
                span,
            };
        }
        let step_args: Vec<Expr> = self
            .solver_params()
            .iter()
            .map(|p| var(&p.name, span))
            .chain(captures.iter().map(|(n, _)| var(n, span)))
            .chain(std::iter::once(var("__loop_t", span)))
            .collect();
        let step_fn = lam("__loop_t", &state_ty, call(step_head, step_args, span), span);
        let looped = Expr {
            kind: ExprKind::App {
                head: Box::new(Expr {
                    kind: ExprKind::TyApp { head: Box::new(var("loop::Loop", span)), args: vec![state_ty.clone(), res_ty] },
                    span,
                }),
                args: vec![],
                named: vec![
                    heather_syntax::NamedArg { name: "measure".into(), name_span: span, expr: measure_fn(span), span },
                    heather_syntax::NamedArg { name: "step".into(), name_span: span, expr: step_fn, span },
                ],
                explicit: false,
                goal_oriented: false,
            },
            span,
        };
        let run = Expr {
            kind: ExprKind::Dot { recv: Box::new(looped), name: "run".into(), tyargs: vec![], args: Some(vec![start.clone()]), named: vec![] },
            span,
        };
        // Each invariant fact, read off the answer after the loop.
        self.held = facts[..explicit]
            .iter()
            .map(|f| Held {
                fact: f.ty.clone(),
                receiver: String::new(),
                local: String::new(),
                proof: var("", span),
                field: Some((f.name.clone(), vars.iter().map(|v| v.to_string()).collect())),
                reads: None,
            })
            .collect();
        Ok((run, Shape::Record, returns.then_some(start)))
    }

    /// A `runtime fn`'s loop over words as the library's `Loop::steps`
    /// (docs/language/loop-combinator-design.md §6.2), written where the
    /// loop stood:
    ///
    /// ```text
    /// loop::Loop::steps(loop::Loop::passes(), λ (#t: S) =>
    ///     loop::Step::turn({ let v̄ = #t.v̄; c }, λ #h => { let v̄ = #t.v̄; body; S(v̄′) }, #t),
    ///   S(v̄₀))
    /// ```
    ///
    /// `S` is the one local's own type, or `f#State` with a field per
    /// local (a `for`'s count among them). The reflector reads this as one
    /// `Iterate` node, its test and next state each a block under the
    /// state; the passes are the most a 64-bit count reaches, which every
    /// measure that is a word's `toNat` is at most, so the loop is
    /// `Loop::run` of its step (`Loop::steps_stays`).
    #[allow(clippy::too_many_arguments)]
    fn lift_steps(
        &mut self,
        span: Span,
        body: &Block,
        captures: &[(String, Ty)],
        vars: &[String],
        state_tys: &[Ty],
        cond: &Expr,
        next: Vec<Expr>,
        init: Vec<Expr>,
        measure: &Expr,
        word: &Expr,
    ) -> R<(Expr, Shape, Option<Expr>)> {
        self.lift_steps_over(span, body, captures, vars, state_tys, cond, next, init, measure, word, None)
    }

    /// `lift_steps`, where `receiver` is the span a `runtime fn` writes,
    /// threaded through the state: the state is `Mutated<span, S>`, and a
    /// pass reads it through `loop::Loop::after(t, λ span v => …)`, as
    /// `FTm::turn` does (rt_file), so the body's span is a local of its
    /// own and the reflector reads the loop as one `FTm::Loop`.
    #[allow(clippy::too_many_arguments)]
    fn lift_steps_over(
        &mut self,
        span: Span,
        body: &Block,
        captures: &[(String, Ty)],
        vars: &[String],
        state_tys: &[Ty],
        cond: &Expr,
        next: Vec<Expr>,
        init: Vec<Expr>,
        measure: &Expr,
        word: &Expr,
        receiver: Option<(String, Ty)>,
    ) -> R<(Expr, Shape, Option<Expr>)> {
        let single = vars.len() == 1;
        // `\0next` leaves (no receiver): each is the next state.
        let exits = receiver.is_none() && has_tail_leaf(&body.result, &[heather_syntax::NEXT]);
        let (looped, state, looped_designed, state_designed) = self.names("loop");
        let tyargs = self.state_tyargs(&state_tys, span);
        let words_ty = if single { state_tys[0].clone() } else { named_ty(&state, tyargs, span) };
        let state_ty = match &receiver {
            None => words_ty.clone(),
            Some((_, rty)) => Ty { kind: TyKind::Named { name: heather_syntax::MUTATED_RECORD.into(), args: vec![rty.clone(), words_ty.clone()] }, span },
        };
        // The pass's view of the words: read off `__loop_v` under
        // `Loop::after` where there is a receiver.
        const VALUE: &str = "__loop_v";
        if !single {
            let names: Vec<&str> = vars.iter().map(|v| v.as_str()).collect();
            self.push_state(&state, &names, state_tys, span);
            self.designations.push((state_designed, state.clone()));
        }
        let field_of = |recv: &str, f: &str, at: Span| Expr {
            kind: ExprKind::Dot { recv: Box::new(var(recv, at)), name: f.to_string(), tyargs: vec![], args: None, named: vec![] },
            span: at,
        };
        // The locals read off a state `t`, ahead of a block: none where the
        // state is the one local and `t` names it already.
        // The words read off a words state `t`.
        let reads_words = |t: &str, at: Span| -> Vec<Stmt> {
            vars.iter()
                .filter(|v| !(single && v.as_str() == t))
                .map(|v| Stmt::Let {
                    name: v.clone(),
                    ty: None,
                    expr: if single { var(t, at) } else { field_of(t, v, at) },
                    span: at,
                    opaque: false,
                })
                .collect()
        };
        // The locals read off a whole state `t`: with a receiver, the span
        // its `after` and the words its `value`.
        let reads = |t: &str, at: Span| -> Vec<Stmt> {
            match &receiver {
                None => reads_words(t, at),
                Some((r, _)) => {
                    let mut out = vec![
                        Stmt::Let { name: r.clone(), ty: None, expr: field_of(t, "after", at), span: at, opaque: false },
                        Stmt::Let { name: VALUE.into(), ty: None, expr: field_of(t, "value", at), span: at, opaque: false },
                    ];
                    out.extend(reads_words(VALUE, at));
                    out
                }
            }
        };
        let words_of = |args: Vec<Expr>, at: Span| if single { args.into_iter().next().expect("one local") } else { call(var(&state, at), args, at) };
        let state_of = |args: Vec<Expr>, at: Span| match &receiver {
            None => words_of(args, at),
            // Typed in full: a count's start is a numeral, which names no
            // width of its own.
            Some((r, rty)) => call(
                Expr { kind: ExprKind::TyApp { head: Box::new(var(heather_syntax::MUTATED_RECORD, at)), args: vec![rty.clone(), words_ty.clone()] }, span: at },
                vec![var(r, at), words_of(args, at)],
                at,
            ),
        };
        let block = |stmts: Vec<Stmt>, result: Expr, at: Span| Expr {
            kind: ExprKind::Block(Box::new(Block { stmts, result: Box::new(result), ons: vec![], span: at })),
            span: at,
        };
        let lam = |binder: &str, ty: Option<Ty>, body: Expr, at: Span| Expr {
            kind: ExprKind::Lam { binders: vec![LamBinder { name: binder.to_string(), ty, implicit: false, span: at }], body: Box::new(body) },
            span: at,
        };
        let decl = |kind: DeclKind, name: &str, params: Vec<Param>, result: Ty, body: Expr| Decl {
            visibility: heather_syntax::Visibility::Public,
            kind,
            is_meta: false,
            is_interface: false, is_spec: false,
            partial: None,
            unfolding: Vec::new(),
            is_evidence: false,
            is_csimp: false,
            value: false,
            elaborates: None,
            name: name.to_string(),
            tyvars: self.decl.tyvars.clone(),
            params,
            result,
            return_view: None,
            decreases: None,
            depth: None,
            body: Block { stmts: vec![], result: Box::new(body), ons: vec![], span },
            span,
        };
        // The test as one bit: its conjuncts joined by `&&`, each the test a
        // `match h:` of the step below splits on.
        let tests = tests_of(cond);
        let joined = tests.iter().skip(1).fold(tests[0].clone(), |acc, t| op("&&", vec![acc, t.clone()], cond.span));
        // `λ (t: S) => Step::turn({ let v̄ = t.v̄; c }, λ h => { let v̄ = t.v̄; body; S(v̄′) }, t)`.
        // The body with the receiver's claimed method calls spelled as the
        // `let`s they amount to.
        let stmts = match &receiver {
            None => body.stmts.clone(),
            Some(_) => measure::rebind_marked(&body.stmts, body.result.span, false).map_err(|m| crate::ElabError::Elab { msg: m, span })?,
        };
        // A pass whose span goes through a statement `if`/`match` that
        // joins: the rest of the pass, down to its next state, is written
        // into each arm, so each ends in its own state (`tail_into_join`).
        // `split` is the pass up to the join, and the join ending in the
        // next state.
        let split: Option<(Vec<Stmt>, Expr)> = receiver
            .as_ref()
            .and_then(|_| tail_into_join(&stmts, &state_of(next.clone(), body.result.span)));
        // The test and next state, reading the words off `w` (the state, or
        // `__loop_v` under `Loop::after`).
        let turn_args = |w: &str, t: &str| -> Vec<Expr> {
            // Over a span with several words, the test reads the state's
            // fields where it names a word: bound by `let`s of its own,
            // its `i` would be another local than the body's, and the
            // body's searches (`s[i]`'s `i < s.len()`) could not read the
            // test's equation.
            // So too without a span where the pass was spread into leaves,
            // whose nested loops' facts are found under the test
            // (issues/loop-nested-facts-on-lifted-run-path.md).
            let tested = if (receiver.is_some() || exits) && !single {
                let fields: Vec<(String, Expr)> = vars.iter().map(|v| (v.clone(), field_of(w, v, cond.span))).collect();
                let map: Vec<(&str, &Expr)> = fields.iter().map(|(n, e)| (n.as_str(), e)).collect();
                measure::subst(&joined, &map, &mut Vec::new())
            } else {
                block(reads_words(w, cond.span), joined.clone(), cond.span)
            };
            let mut round = body.clone();
            let end = round.result.span;
            match &split {
                None if exits => {
                    round.stmts = stmts.iter().filter(|st| !is_held(st)).cloned().collect();
                    let result = std::mem::replace(&mut *round.result, var("", end));
                    *round.result = leaves(without_held(result), &|_, _, at| state_of(next.clone(), at));
                }
                None => {
                    round.stmts = stmts.clone();
                    *round.result = state_of(next.clone(), end);
                }
                Some((before, joined)) => {
                    round.stmts = before.clone();
                    *round.result = joined.clone();
                }
            }
            round.stmts.splice(0..0, reads_words(w, body.span));
            vec![tested, lam("__loop_h", None, Expr { kind: ExprKind::Block(Box::new(round)), span: body.span }, body.span), var(t, span)]
        };
        let turn_body = |t: &str| -> Expr {
            match &receiver {
                None => call(var("loop::Step::turn", span), turn_args(t, t), span),
                Some((r, _)) => {
                    let k = Expr {
                        kind: ExprKind::Lam {
                            binders: vec![
                                LamBinder { name: r.clone(), ty: None, implicit: false, span },
                                LamBinder { name: VALUE.into(), ty: None, implicit: false, span },
                            ],
                            body: Box::new(call(var("loop::Step::turn", span), turn_args(VALUE, t), span)),
                        },
                        span,
                    };
                    // Its type arguments written: `T`, the pass's
                    // `Step<S>`, is not determined by the state, and a
                    // body's method call (`s[i].zero_extend(56)`) is not
                    // resolved under an open result.
                    let rty = receiver.as_ref().expect("a receiver").1.clone();
                    let after = Expr {
                        kind: ExprKind::TyApp {
                            head: Box::new(var("loop::Loop::after", span)),
                            args: vec![rty, words_ty.clone(), named_ty("loop::Step", vec![state_ty.clone()], span)],
                        },
                        span,
                    };
                    call(after, vec![var(t, span), k], span)
                }
            }
        };
        let turn_at = |t: &str| -> Expr { lam(t, Some(state_ty.clone()), turn_body(t), span) };
        let t = if single && receiver.is_none() { vars[0].clone() } else { "__loop_t".to_string() };
        let passes = || call(var("loop::Loop::passes", span), vec![], span);
        let steps = call(var("loop::Loop::steps", span), vec![passes(), turn_at(&t), state_of(init, span)], span);

        // What reasoning reads the loop by (§6.2): the loop as `Loop(m,
        // step)` of its measure, whose step finds each decrease where it
        // goes round, and `f#loop#runs`, the loop the function runs is
        // that loop's `run`.
        let kept: Vec<Param> = captures.iter().map(|(n, t)| param(n, t.clone(), span)).collect();
        let kept_args = |at: Span| -> Vec<Expr> { captures.iter().map(|(n, _)| var(n, at)).collect() };
        let with = |head: &str, more: Vec<Expr>, at: Span| -> Expr { call(var(head, at), kept_args(at).into_iter().chain(more).collect(), at) };
        let s = "__loop_s";
        let mut at_state = kept.clone();
        at_state.push(param(s, state_ty.clone(), span));
        let count = format!("{looped}#count");
        let measured = format!("{looped}#measure");
        let step = format!("{looped}#step");
        let of = format!("{looped}#of");
        let same = format!("{looped}#same");
        let runs = format!("{looped}#runs");
        let u64_ty = named_ty("u64", vec![], word.span);
        self.parts.push(Part::Decl(decl(DeclKind::Fn, &count, at_state.clone(), u64_ty, block(reads(s, span), word.clone(), word.span))));
        let to_nat = Expr {
            kind: ExprKind::Dot { recv: Box::new(with(&count, vec![var(s, span)], span)), name: "toNat".into(), tyargs: vec![], args: Some(vec![]), named: vec![] },
            span,
        };
        self.parts.push(Part::Decl(decl(DeclKind::Fn, &measured, at_state.clone(), Ty { kind: TyKind::Nat, span }, to_nat)));
        let measure_fn = |at: Span| lam("__loop_m", Some(state_ty.clone()), with(&measured, vec![var("__loop_m", at)], at), at);
        // The step: the same tests, each split by a `match h:`, and the
        // decrease found under them.
        let found = |ty: &Ty, at: Span| -> Expr {
            block(
                vec![Stmt::Let { name: "__found".into(), ty: Some(ty.clone()), expr: var(measure::CLOSER, at), span: at, opaque: true }],
                call(var("squash", at), vec![var("__found", at)], at),
                at,
            )
        };
        let at = measure.span;
        // Through a join, each word of the next state is read off the join
        // itself, so the decrease names the arms' states, which the closer
        // splits.
        let next_of: Vec<(String, Expr)> = match &split {
            None => vars.iter().cloned().zip(next.iter().cloned()).collect(),
            Some((_, joined)) => {
                let value = field_of_expr(joined.clone(), "value", at);
                vars.iter().map(|v| (v.clone(), if single { value.clone() } else { field_of_expr(value.clone(), v, at) })).collect()
            }
        };
        let next_map: Vec<(&str, &Expr)> = next_of.iter().map(|(n, e)| (n.as_str(), e)).collect();
        let now_of: Vec<(String, Expr)> = vars
            .iter()
            .map(|v| {
                let now = match &receiver {
                    None => if single { var(s, at) } else { field_of(s, v, at) },
                    Some(_) => {
                        let value = field_of(s, "value", at);
                        if single {
                            value
                        } else {
                            Expr { kind: ExprKind::Dot { recv: Box::new(value), name: v.clone(), tyargs: vec![], args: None, named: vec![] }, span: at }
                        }
                    }
                };
                (v.clone(), now)
            })
            .collect();
        let now_map: Vec<(&str, &Expr)> = now_of.iter().map(|(n, e)| (n.as_str(), e)).collect();
        let lt = Ty {
            kind: TyKind::OfExpr(Box::new(call(
                var("nat::Nat::Lt", at),
                vec![measure::subst(measure, &next_map, &mut Vec::new()), measure::subst(measure, &now_map, &mut Vec::new())],
                at,
            ))),
            span: at,
        };
        self.decreases.push((at, crate::traits::render_expr(measure)));
        let mut again = body.clone();
        again.stmts = match &split { None => stmts.clone(), Some((before, _)) => before.clone() };
        let end = again.result.span;
        // A pass spread into leaves: its next state is the tree of the
        // leaves' states, as the turn writes it, and its decrease the same
        // tree of tests with each leaf's own decrease, found where the
        // arm's `let`s (a nested loop's kept facts) are in scope; each
        // test binds its equation, so an arm's goal is its own leaf's.
        let next_state = match &split {
            None if exits => leaves(without_held((*body.result).clone()), &|_, _, at| state_of(next.clone(), at)),
            None => state_of(next.clone(), end),
            Some((_, joined)) => joined.clone(),
        };
        let less = if exits {
            let mut k = 0;
            leaves(with_equations((*body.result).clone(), &mut k), &|_, _, _| found(&lt, at))
        } else {
            found(&lt, at)
        };
        let lower = Expr {
            kind: ExprKind::App {
                head: Box::new(var("loop::Lower", end)),
                args: vec![],
                named: vec![
                    heather_syntax::NamedArg { name: "next".into(), name_span: end, expr: next_state, span: end },
                    heather_syntax::NamedArg { name: "less".into(), name_span: end, expr: less, span: end },
                ],
                explicit: false,
                goal_oriented: false,
            },
            span: end,
        };
        // Over a span, the pass is `Pass::of_turn` of the loop's one test,
        // so that its equation with the turn is one lemma
        // (`Pass::step_of_turn`): the body's found proofs read the test's
        // equation, which a split of the goal cannot abstract.
        // So is a pass spread into leaves, each its own `Lower`: the test's
        // equation is what the facts its nested loops keep are found under.
        let over_turn = (receiver.is_some() || exits).then(|| {
            let mut next_block = again.clone();
            *next_block.result = lower.clone();
            let go = block(vec![], joined.clone(), cond.span);
            let next = lam("__loop_h", None, Expr { kind: ExprKind::Block(Box::new(next_block)), span: body.span }, body.span);
            (go, next)
        });
        let of_turn = |m: Expr, at: Span| -> Expr {
            let (go, next) = over_turn.clone().expect("a span loop");
            call(var("loop::Pass::of_turn", at), vec![m, var(s, at), go, next], at)
        };
        *again.result = call(var("loop::Again", end), vec![lower], end);
        let done = || call(var("loop::Done", span), vec![var(s, span)], span);
        let tested = match &over_turn {
            None => self.tested(cond, Expr { kind: ExprKind::Block(Box::new(again)), span: body.span }, &done, span),
            Some(_) => of_turn(measure_fn(span), span),
        };
        let pass_head = Expr { kind: ExprKind::TyApp { head: Box::new(var("loop::Pass", span)), args: vec![state_ty.clone(), state_ty.clone()] }, span };
        let pass_ty = Ty { kind: TyKind::OfExpr(Box::new(call(pass_head, vec![measure_fn(span), var(s, span)], span))), span };
        self.parts.push(Part::Decl(decl(DeclKind::Fn, &step, at_state.clone(), pass_ty, block(reads(s, span), tested, span))));
        let combinator = Expr {
            kind: ExprKind::App {
                head: Box::new(Expr { kind: ExprKind::TyApp { head: Box::new(var("loop::Loop", span)), args: vec![state_ty.clone(), state_ty.clone()] }, span }),
                args: vec![],
                named: vec![
                    heather_syntax::NamedArg { name: "measure".into(), name_span: span, expr: measure_fn(span), span },
                    heather_syntax::NamedArg {
                        name: "step".into(),
                        name_span: span,
                        expr: lam("__loop_m", Some(state_ty.clone()), with(&step, vec![var("__loop_m", span)], span), span),
                        span,
                    },
                ],
                explicit: false,
                goal_oriented: false,
            },
            span,
        };
        let loop_ty = Ty { kind: TyKind::Named { name: "loop::Loop".into(), args: vec![state_ty.clone(), state_ty.clone()] }, span };
        self.parts.push(Part::Decl(decl(DeclKind::Fn, &of, kept.clone(), loop_ty, combinator)));
        // Each pass of the loop's step, read without its proofs, is the
        // function's pass: both split on the same tests.
        let pass_step = call(
            var("loop::Pass::step", span),
            vec![measure_fn(span), var(s, span), with(&step, vec![var(s, span)], span)],
            span,
        );
        let split = Expr {
            kind: ExprKind::App {
                head: Box::new(var(heather_syntax::ast::SPLIT_ALL_GOALS, span)),
                args: vec![block(vec![], Expr { kind: ExprKind::Refl, span }, span)],
                named: Vec::new(),
                explicit: false,
                goal_oriented: false,
            },
            span,
        };
        let turned_at_s = call(turn_at(&t), vec![var(s, span)], span);
        let same_proof = match &over_turn {
            None => split,
            Some((go, next)) => block(
                reads(s, span),
                call(var("loop::Pass::step_of_turn", span), vec![measure_fn(span), var(s, span), go.clone(), next.clone()], span),
                span,
            ),
        };
        self.parts.push(Part::Decl(decl(
            DeclKind::Theorem,
            &same,
            at_state.clone(),
            Ty { kind: TyKind::Eq(Box::new(pass_step), Box::new(turned_at_s)), span },
            same_proof,
        )));
        // The loop the function runs is the loop's `run`: a pass stops where
        // it is, and a word's measure is within the passes.
        let of_call = with(&of, vec![], span);
        let lhs = call(var("loop::Loop::steps", span), vec![passes(), turn_at(&t), var(s, span)], span);
        let rhs = Expr { kind: ExprKind::Dot { recv: Box::new(of_call.clone()), name: "run".into(), tyargs: vec![], args: Some(vec![var(s, span)]), named: vec![] }, span };
        let stays = match &receiver {
            None => lam(&t, Some(state_ty.clone()), call(var("loop::Step::turn_stays", span), turn_args(&t, &t), span), span),
            Some((r, _)) => lam(
                &t,
                Some(state_ty.clone()),
                block(
                    vec![
                        Stmt::Let { name: r.clone(), ty: None, expr: field_of(&t, "after", span), span, opaque: false },
                        Stmt::Let { name: VALUE.into(), ty: None, expr: field_of(&t, "value", span), span, opaque: false },
                    ],
                    call(var("loop::Step::turn_stays", span), turn_args(VALUE, &t), span),
                    span,
                ),
                span,
            ),
        };
        let same_fn = lam("__loop_m", Some(state_ty.clone()), with(&same, vec![var("__loop_m", span)], span), span);
        let bound = call(var("rt::Tm::word_within", span), vec![with(&count, vec![var(s, span)], span)], span);
        let proof = call(var("loop::Loop::steps_stays", span), vec![of_call, turn_at(&t), same_fn, stays, passes(), var(s, span), bound], span);
        self.parts.push(Part::Decl(decl(DeclKind::Theorem, &runs, at_state, Ty { kind: TyKind::Eq(Box::new(lhs), Box::new(rhs)), span }, proof)));
        for part in ["count", "measure", "step", "of", "same", "runs"] {
            self.designations.push((format!("{looped_designed}::{part}"), format!("{looped}#{part}")));
        }
        let shape = match &receiver {
            None => Shape::of(single),
            Some((r, _)) => if single { Shape::Mutated { receiver: r.clone() } } else { Shape::MutatedRecord { receiver: r.clone() } },
        };
        Ok((steps, shape, None))
    }

    /// A `while` whose state is the receiver `r` of a `mut self` method and
    /// one other local `o`: the method `T::f_loop(mut self r, c̄, o) →
    /// Mutated<T, O> decreases m { if c { body; r.f_loop(c̄, o′) } else {
    /// Mutated(r, o) } }`, the body under the test (not hoisted above it,
    /// as a pure `while`'s is: a store into the receiver may not run where
    /// the condition fails), and the loop the `Mutated` its call returns.
    /// The test is spelled as a `for` over words spells its own, so a search
    /// in the body reads the condition.
    #[allow(clippy::too_many_arguments)]
    fn lift_while_method(
        &mut self,
        span: Span,
        body: &Block,
        mut captures: Vec<(String, Ty)>,
        r: Param,
        (o, o_ty): (&str, Ty),
        cond: &Expr,
        measure: &Expr,
        facts: Vec<Param>,
        explicit: usize,
    ) -> R<(Expr, Shape, Option<Expr>)> {
        let _ = self.names("run");
        let run = self.method_name();
        let method = run.rsplit("::").next().unwrap_or(&run).to_string();
        let mut params: Vec<Param> = self.solver_params();
        // The receiver first, as a function over a span takes its span,
        // after only the captures its type names (`n` of `Bytes(n)`).
        let named = named_first(&mut captures, &r.ty);
        params.extend(captures[..named].iter().map(|(n, t)| param(n, t.clone(), span)));
        params.push(Param { is_self: true, mode: heather_syntax::ParamMode::Write, ..param(&r.name, r.ty.clone(), span) });
        params.extend(captures[named..].iter().map(|(n, t)| param(n, t.clone(), span)));
        params.push(param(o, o_ty.clone(), span));
        params.extend(facts.iter().cloned());
        let dot = |args: Vec<Expr>, at: Span| Expr {
            kind: ExprKind::Dot { recv: Box::new(var(&r.name, at)), name: method.clone(), tyargs: vec![], args: Some(args), named: vec![] },
            span: at,
        };
        let args = |at: Span| -> Vec<Expr> {
            captures
                .iter()
                .map(|(n, _)| var(n, at))
                .chain(std::iter::once(var(o, at)))
                .chain(facts.iter().map(|f| found_at_entry(f, at)))
                .collect()
        };
        // At the recursion, each invariant fact is a `let` of its own at the
        // end of the body, proved once there and passed by name: a search
        // left in the call's arguments runs again at each of the call's
        // elaborations.
        // A free fact that does not name the receiver is passed on as it was
        // given, as it names no local the body assigns; one that reads the
        // receiver's length is found again, as an invariant's fact is.
        let passed = |k: usize| k >= explicit && !measure::mentions_ty(&facts[k].ty, &r.name);
        let next_facts: Vec<String> = (0..facts.len())
            .map(|k| if passed(k) { facts[k].name.clone() } else { format!("__inv_next{}_{k}", self.next_if) })
            .collect();
        let recur_args = |at: Span| -> Vec<Expr> {
            captures
                .iter()
                .map(|(n, _)| var(n, at))
                .chain(std::iter::once(var(o, at)))
                .chain(next_facts.iter().map(|f| var(f, at)))
                .collect()
        };
        let mut again = body.clone();
        let end = again.result.span;
        *again.result = marked(heather_syntax::MUTATED_WHOLE, dot(recur_args(end), end), end);
        // The body's claimed method calls on the receiver rebind it as plain
        // `let`s, and every rebinding gets a fresh name (SSA): the
        // condition's equation, which reads the receiver the method is
        // called with, then names no binder the body shadows.
        again.stmts = measure::rebind_marked(&again.stmts, end, false).map_err(|m| crate::ElabError::Elab { msg: m, span })?;
        let telescope: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        let bound_at: Vec<(usize, String)> = again
            .stmts
            .iter()
            .enumerate()
            .filter_map(|(i, st)| match st {
                Stmt::Let { name, .. } if name == &r.name || name == o => Some((i, name.clone())),
                _ => None,
            })
            .collect();
        crate::alpha::ssa(&mut again, &telescope);
        // The state's names at the end of the body, after SSA.
        let mut latest: Vec<(String, String)> = vec![(r.name.clone(), r.name.clone()), (o.to_string(), o.to_string())];
        for (i, was) in bound_at {
            if let Stmt::Let { name, .. } = &again.stmts[i]
                && let Some(entry) = latest.iter_mut().find(|(w, _)| *w == was)
            {
                entry.1 = name.clone();
            }
        }
        for (k, (fact, next)) in facts.iter().zip(&next_facts).enumerate() {
            if passed(k) {
                continue;
            }
            let ty = latest.iter().fold(fact.ty.clone(), |t, (was, now)| {
                if was == now { t } else { measure::subst_surface_ty(&t, was, &var(now, end)) }
            });
            let inner = match &ty.kind { TyKind::Squash(p) => (**p).clone(), _ => ty.clone() };
            let head = Expr { kind: ExprKind::TyApp { head: Box::new(var("bitvec_omega::found_fact", end)), args: vec![inner] }, span: end };
            let found = call(head, vec![], end);
            again.stmts.push(Stmt::Let { name: next.clone(), ty: Some(ty), expr: found, span: end, opaque: false });
        }
        let done = || call(var(heather_syntax::MUTATED_RECORD, span), vec![var(&r.name, span), var(o, span)], span);
        let branch = self.tested(cond, Expr { kind: ExprKind::Block(Box::new(again)), span: body.span }, &done, span);
        let result = Ty { kind: TyKind::Named { name: heather_syntax::MUTATED_RECORD.into(), args: vec![r.ty.clone(), o_ty] }, span };
        self.parts.push(Part::Decl(Decl {
            visibility: heather_syntax::Visibility::Public,
            kind: DeclKind::Fn,
            is_meta: false,
            is_interface: false, is_spec: false,
            partial: None,
            unfolding: Vec::new(),
            is_evidence: false,
            is_csimp: false,
            value: false,
            elaborates: None,
            name: run.clone(),
            tyvars: self.decl.tyvars.clone(),
            params: params.clone(),
            result,
            return_view: None,
            decreases: Some(measure.clone()),
            depth: None,
            body: Block { stmts: vec![], result: Box::new(branch), ons: vec![], span },
            span,
        }));
        let keeps = self.keeps(&run, &params, &r, o, cond, &facts[..explicit], span);
        // The theorems take the method's parameters in order, the receiver
        // among them; the facts are found at the entry, as the loop's are.
        let entry: Vec<Expr> = params
            .iter()
            .map(|p| if facts.iter().any(|f| f.name == p.name) { var("bv_omega", span) } else { var(&p.name, span) })
            .collect();
        self.held = keeps
            .into_iter()
            .zip(&facts)
            .map(|(theorem, fact)| Held {
                fact: fact.ty.clone(),
                receiver: r.name.clone(),
                local: o.to_string(),
                proof: call(var(&theorem, span), entry.clone(), span),
                field: None,
                reads: None,
            })
            .collect();
        self.methods.push(run);
        Ok((marked(heather_syntax::MUTATED_WHOLE, dot(args(span), span), span), Shape::Mutated { receiver: r.name.clone() }, None))
    }

    /// `match __while_hN: c₁ { True => match … cₖ { True => then, False
    /// => otherwise }, False => otherwise }`: a `while`'s condition tested
    /// conjunct by conjunct ([`tests_of`]), each match's equation in scope
    /// for the tests after it and for the body.
    /// `theorem T::f_loop#keepsK(p̄, r, c̄, o, h̄): ∥Pₖ[r, o := the
    /// loop's result]∥`, one per invariant fact, by induction along the
    /// loop (`induct T::f_loop(…)`): where the loop stops, the result is
    /// the state it was given, and the fact is found from its own `hₖ`
    /// (`bv_omega`, so a fact about words); where it recurs, the induction
    /// hypothesis (the case's default, `known`).
    #[allow(clippy::too_many_arguments)]
    fn keeps(&mut self, run: &str, params: &[Param], r: &Param, o: &str, cond: &Expr, facts: &[Param], span: Span) -> Vec<String> {
        let at: Vec<Expr> = params.iter().map(|p| var(&p.name, span)).collect();
        let result = call(var(run, span), at, span);
        let tests = tests_of(cond).len();
        let theorem_params: Vec<Param> = params.iter().map(|p| Param { is_self: false, mode: Default::default(), ..p.clone() }).collect();
        facts
            .iter()
            .enumerate()
            .map(|(k, fact)| {
                let name = format!("{run}#keeps{k}");
                let stated = at_result(&fact.ty, &[(&r.name, "after"), (o, "value")], &|at| {
                    call(var(run, at), params.iter().map(|p| var(&p.name, at)).collect(), at)
                });
                // The cases where the loop stops: its `t`-th test false
                // after `t` true ones (`False`, `True::False`, …).
                let arms: Vec<Arm> = (0..tests)
                    .map(|t| Arm {
                        ctor: (0..t).map(|_| "True").chain(std::iter::once("False")).collect::<Vec<_>>().join("::"),
                        default: false,
                        binders: vec![],
                        body: var("bv_omega", span),
                        span,
                    })
                    .collect();
                let cases = Expr {
                    kind: ExprKind::Match {
                        form: MatchForm::Match,
                        generated: true,
                        scrut: Box::new(result.clone()),
                        eqbind: None,
                        motive: None,
                        arms,
                        test: None,
                    },
                    span,
                };
                let proof = call(var(heather_syntax::INDUCT_CASES, span), vec![cases], span);
                self.parts.push(Part::Decl(Decl {
                    visibility: heather_syntax::Visibility::Public,
                    kind: DeclKind::Theorem,
                    is_meta: false,
                    is_interface: false, is_spec: false,
                    partial: None,
                    unfolding: Vec::new(),
                    is_evidence: false,
            is_csimp: false,
                    value: false,
                    elaborates: None,
                    name: name.clone(),
                    tyvars: self.decl.tyvars.clone(),
                    params: theorem_params.clone(),
                    result: stated,
                    return_view: None,
                    decreases: None,
                    depth: None,
                    body: Block { stmts: vec![], result: Box::new(proof), ons: vec![], span },
                    span,
                }));
                name
            })
            .collect()
    }

    /// `theorem f#run#{word}K(c̄, v̄, …): ∥Pₖ[v̄ := f#run(c̄, v̄, …)]∥`, one
    /// per fact of a lifted `while` (`Lift::lift_while`'s generic arm), by
    /// induction along the loop (`induct f#run(…); all_goals { known }`):
    /// where it stops, through its test or a `break`, the result is the
    /// state there, and the fact is found from what the loop is given and
    /// the tests on the way; where it recurs, from the induction
    /// hypothesis, whose premises are the fact at the next state. `keeps`
    /// facts are the run's own parameters; `given` ones are premises
    /// (`theorem_params`), facts about the start the run is not passed.
    #[allow(clippy::too_many_arguments)]
    fn keeps_run(&mut self, run: &str, params: &[Param], theorem_params: &[Param], reads: &[(String, Option<String>)], facts: &[Param], word: &str, span: Span) -> Vec<String> {
        let at = |at: Span| call(var(run, at), params.iter().map(|p| var(&p.name, at)).collect(), at);
        facts
            .iter()
            .enumerate()
            .map(|(k, fact)| {
                let name = format!("{run}#{word}{k}");
                let stated = at_value(&fact.ty, reads, &|s| call(var(run, s), params.iter().map(|p| var(&p.name, s)).collect(), s));
                let goals = Expr { kind: ExprKind::Block(Box::new(Block { stmts: vec![], result: Box::new(var(crate::tested::KNOWN_GENERATED, span)), ons: vec![], span })), span };
                let proof = call(var(heather_syntax::INDUCT_ALL_GOALS, span), vec![at(span), goals], span);
                self.parts.push(Part::Decl(Decl {
                    visibility: heather_syntax::Visibility::Public,
                    kind: DeclKind::Theorem,
                    is_meta: false,
                    is_interface: false, is_spec: false,
                    partial: None,
                    unfolding: Vec::new(),
                    is_evidence: false,
            is_csimp: false,
                    value: false,
                    elaborates: None,
                    name: name.clone(),
                    tyvars: self.decl.tyvars.clone(),
                    params: theorem_params.to_vec(),
                    result: stated,
                    return_view: None,
                    decreases: None,
                    depth: None,
                    body: Block { stmts: vec![], result: Box::new(proof), ons: vec![], span },
                    span,
                }));
                name
            })
            .collect()
    }

    fn tested(&mut self, cond: &Expr, then: Expr, otherwise: &dyn Fn() -> Expr, span: Span) -> Expr {
        let mut out = then;
        for mut test in tests_of(cond).into_iter().rev() {
            // An element read in the test (`key < s[j - 1]`) is bound by a
            // `let` just before it: in the proposition it would be part of
            // a type, whose found proof every copy of that type searches
            // for again.
            let mut reads = Vec::new();
            if let ExprKind::App { head, .. } = &mut test.kind
                && let ExprKind::TyApp { head: bit, args: tys } = &mut head.kind
            {
                if let ExprKind::Var(n) = &mut bit.kind
                    && n == "decide_bit"
                {
                    *n = "bool::decide_bit".into();
                }
                if let [Ty { kind: TyKind::OfExpr(prop), .. }] = tys.as_mut_slice() {
                    crate::alpha::walk_expr_mut(prop, &mut |x| {
                        if !matches!(x.kind, ExprKind::Index { .. }) {
                            return false;
                        }
                        self.next_if += 1;
                        let name = format!("__while_read{}", self.next_if);
                        let read = std::mem::replace(x, var(&name, x.span));
                        reads.push(Stmt::Let { name, ty: None, expr: read, span, opaque: false });
                        true
                    });
                }
            }
            self.next_if += 1;
            out = Expr {
                kind: ExprKind::Match {
                    form: MatchForm::Match,
                    generated: true,
                    scrut: Box::new(test),
                    eqbind: Some(format!("__while_h{}", self.next_if)),
                    motive: None,
                    arms: vec![
                        Arm { ctor: "True".into(), default: false, binders: vec![], body: out, span },
                        Arm { ctor: "False".into(), default: false, binders: vec![], body: otherwise(), span },
                    ],
                    test: None,
                },
                span,
            };
            if !reads.is_empty() {
                out = Expr { kind: ExprKind::Block(Box::new(Block { stmts: reads, result: Box::new(out), ons: vec![], span })), span };
            }
        }
        out
    }

    /// Type parameters actually mentioned in a lifted loop state's fields:
    /// omitting unused enclosing `tyvars` avoids phantom record parameters
    /// that `display_targs` cannot recover from the `Σ` encoding.
    fn state_tyvars(&self, tys: &[Ty]) -> Vec<String> {
        self.decl
            .tyvars
            .iter()
            .filter(|tv| tys.iter().any(|t| measure::mentions_ty(t, &tv.name)))
            .map(|t| t.name.clone())
            .collect()
    }

    fn state_tyargs(&self, tys: &[Ty], span: Span) -> Vec<Ty> {
        self.state_tyvars(tys).into_iter().map(|n| named_ty(&n, vec![], span)).collect()
    }

    /// `record f#State { v₁: T₁, … }`, the state of a loop with several locals.
    fn push_state(&mut self, state: &str, vars: &[&str], tys: &[Ty], span: Span) {
        self.parts.push(Part::State(InductiveDecl {
            visibility: heather_syntax::Visibility::Public,
            name: state.to_string(),
            params: self.state_tyvars(tys),
            valparams: vec![],
            varies: None,
            ctors: vec![CtorDecl {
                name: state.to_string(),
                fields: vars
                    .iter()
                    .zip(tys)
                    .map(|(v, t)| FieldDecl { name: Some(v.to_string()), ty: t.clone(), default: None, span })
                    .collect(),
                result: None,
                span,
            }],
            is_record: true,
            is_codata: false,
            index: None,
            extends: Vec::new(),
            span,
        }));
    }
}

/// How a `for` over a range of numerals, `for i in 0..n`, counts: through
/// a list of `Nat`s (§17), or as a word (§21). A range whose bounds are
/// words counts words either way.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Ranges {
    Lists,
    Words,
    /// A range whose bound is a `Nat` (`0..xs.len()`) counts `Nat`s as a
    /// recursion under the test `i < hi`, as a range of words does, so the
    /// body reads the bound as a fact (`xs.at(i)`'s `i < xs.len()`). Tried
    /// only where reading it as a list is refused.
    Counted,
}

/// `a..b` as the parser writes it in a `for` header (§17): `List::range(b)`
/// for `0..b`, `List::range_from(a, b - a)` otherwise. The bounds.
fn range_parts(e: &Expr) -> Option<(Expr, Expr)> {
    let ExprKind::App { head, args, named, .. } = &e.kind else { return None };
    let ExprKind::Var(f) = &head.kind else { return None };
    if !named.is_empty() {
        return None;
    }
    match (f.as_str(), args.as_slice()) {
        ("List::range", [hi]) => Some((Expr { kind: ExprKind::Num(heather_numeral::Numeral::ZERO), span: e.span }, hi.clone())),
        ("List::range_from", [lo, len]) => {
            let ExprKind::App { head: minus, args: diff, .. } = &len.kind else { return None };
            if !matches!(&minus.kind, ExprKind::OpSymbol { symbol, .. } if symbol == "-") {
                return None;
            }
            match diff.as_slice() {
                [hi, lo2] if lo2.span == lo.span && format!("{lo2:?}") == format!("{lo:?}") => Some((lo.clone(), hi.clone())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Is `t` a fixed-width word, `u64` or `BitVec(w)`?
pub(crate) fn is_word_ty(t: &Ty) -> bool {
    match &t.kind {
        TyKind::Named { name, args } => {
            let base = name.rsplit("::").next().unwrap_or(name);
            (args.is_empty() && matches!(base, "u8" | "u16" | "u32" | "u64")) || base == "BitVec"
        }
        TyKind::OfExpr(e) => match &e.kind {
            ExprKind::App { head, .. } => matches!(&head.kind, ExprKind::Var(n) if n.rsplit("::").next() == Some("BitVec")),
            ExprKind::Var(n) => matches!(n.rsplit("::").next(), Some("u8" | "u16" | "u32" | "u64")),
            _ => false,
        },
        _ => false,
    }
}

fn field_of_expr(recv: Expr, name: &str, at: Span) -> Expr {
    Expr { kind: ExprKind::Dot { recv: Box::new(recv), name: name.to_string(), tyargs: vec![], args: None, named: vec![] }, span: at }
}

/// Whether `e` is a statement form's join (`crates/syntax/src/imperative.rs`,
/// `join`): a `match` whose arms are blocks, each ending in the state it
/// leaves, a local or `Mutated(v₁, Mutated(v₂, …))` of locals.
fn is_join(e: &Expr) -> bool {
    let ExprKind::Match { arms, .. } = &e.kind else { return false };
    !arms.is_empty() && arms.iter().all(|a| matches!(&a.body.kind, ExprKind::Block(b) if is_state(&b.result)))
}

fn is_state(x: &Expr) -> bool {
    match &x.kind {
        ExprKind::Var(_) => true,
        ExprKind::App { head, args, named, .. } if named.is_empty() && matches!(&head.kind, ExprKind::Var(h) if h == heather_syntax::MUTATED_RECORD) => {
            args.len() == 2 && args.iter().all(is_state)
        }
        _ => false,
    }
}

/// A loop's pass `stmts; result` that goes through a statement `if`/`match`
/// that joins again: the statements before the first such join, and the
/// join with the rest of the pass (the statements after it
/// and `result`, the next state) written into each arm, after the arm's
/// own `let` of the join's name. A join inside an arm is written the same
/// way. The span reflector reads a branch whose arms each end in their own
/// result; one that joins again it cannot name (`rt_file_reflect.hthr`),
/// whether the span or only words go through it. The rest is copied once
/// per arm; in a pass it is the code down to the next state.
fn tail_into_join(stmts: &[Stmt], result: &Expr) -> Option<(Vec<Stmt>, Expr)> {
    let j = stmts.iter().position(|s| matches!(s, Stmt::Let { expr, .. } if is_join(expr)))?;
    let Stmt::Let { name, ty, expr, span, opaque } = &stmts[j] else { return None };
    let ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test } = &expr.kind else { return None };
    let tail = &stmts[j + 1..];
    let arms: Vec<Arm> = arms
        .iter()
        .map(|arm| {
            let ExprKind::Block(b) = &arm.body.kind else { unreachable!("a join's arm is a block (`is_join`)") };
            let mut inner: Vec<Stmt> = b.stmts.clone();
            // The arm's state is a literal `Mutated(v₁, …)`: each local
            // the join's reads take out of it (`#stage.after`,
            // `#stage.value.after`, …) is read off it here, so the span
            // after the arm is the arm's own, not a field of a record.
            let read = |e: &Expr| read_off(e, name, &b.result);
            let reads_all = tail.iter().take_while(|t| matches!(t, Stmt::Let { expr, .. } if read(expr).is_some())).count();
            if reads_all == 0 || !name.starts_with('#') {
                inner.push(Stmt::Let { name: name.clone(), ty: ty.clone(), expr: (*b.result).clone(), span: *span, opaque: *opaque });
                inner.extend(tail.iter().cloned());
            } else {
                for t in &tail[..reads_all] {
                    let Stmt::Let { name: v, ty, expr, span, opaque } = t else { unreachable!("a read (`take_while`)") };
                    inner.push(Stmt::Let { name: v.clone(), ty: ty.clone(), expr: read(expr).expect("a read"), span: *span, opaque: *opaque });
                }
                inner.extend(tail[reads_all..].iter().cloned());
            }
            let (stmts, result) = tail_into_join(&inner, result).unwrap_or((inner, result.clone()));
            let block = Block { stmts, result: Box::new(result), ons: b.ons.clone(), span: b.span };
            Arm { body: Expr { kind: ExprKind::Block(Box::new(block)), span: arm.body.span }, ..arm.clone() }
        })
        .collect();
    let joined = Expr {
        kind: ExprKind::Match {
            form: form.clone(),
            generated: *generated,
            scrut: scrut.clone(),
            eqbind: eqbind.clone(),
            motive: motive.clone(),
            arms,
            test: test.clone(),
        },
        span: expr.span,
    };
    Some((stmts[..j].to_vec(), joined))
}

/// `e`, a read of the state named `name` (`name`, `name.after`,
/// `name.value.after`, …), taken out of the literal state `state` it is
/// bound to: `None` where `e` is not such a read or `state` is not literal
/// down to it.
fn read_off(e: &Expr, name: &str, state: &Expr) -> Option<Expr> {
    match &e.kind {
        ExprKind::Var(n) if n == name => Some(state.clone()),
        ExprKind::Dot { recv, name: field, args: None, .. } if field == "after" || field == "value" => {
            let whole = read_off(recv, name, state)?;
            match &whole.kind {
                ExprKind::App { head, args, named, .. }
                    if named.is_empty() && args.len() == 2 && matches!(&head.kind, ExprKind::Var(h) if h == heather_syntax::MUTATED_RECORD) =>
                {
                    Some(args[if field == "after" { 0 } else { 1 }].clone())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn op(sym: &str, args: Vec<Expr>, span: Span) -> Expr {
    Expr {
        kind: ExprKind::App {
            head: Box::new(Expr { kind: ExprKind::OpSymbol { symbol: sym.into(), fixity: heather_syntax::OpFixity::Infix }, span }),
            args,
            named: vec![],
            explicit: false,
            goal_oriented: false,
        },
        span,
    }
}

/// `List<u8>` (or `List<BitVec(8)>`): a span a `runtime fn` writes.
fn is_span(t: &Ty) -> bool {
    match &t.kind {
        TyKind::Named { name, args } => {
            name.rsplit("::").next() == Some("List")
                && match args.as_slice() {
                    [a] => match &a.kind {
                        TyKind::Named { name, args } => args.is_empty() && name.rsplit("::").next() == Some("u8"),
                        TyKind::OfExpr(e) => matches!(&e.kind, ExprKind::App { head, args, .. }
                            if matches!(&head.kind, ExprKind::Var(n) if n.rsplit("::").next() == Some("BitVec"))
                                && matches!(args.as_slice(), [Expr { kind: ExprKind::Num(k), .. }] if k.as_u64() == Some(8))),
                        _ => false,
                    },
                    _ => false,
                }
        }
        _ => false,
    }
}

/// `Bytes(n)`: a span that carries its length (lib/native/runtime/bytes.hthr).
fn is_bytes(t: &Ty) -> bool {
    match &t.kind {
        TyKind::Named { name, args } => args.len() == 1 && name.rsplit("::").next() == Some("Bytes"),
        TyKind::OfExpr(e) => matches!(&e.kind, ExprKind::App { head, args, .. }
            if args.len() == 1 && matches!(&head.kind, ExprKind::Var(n) if n.rsplit("::").next() == Some("Bytes"))),
        _ => false,
    }
}

/// Whether a type is spelled as a 64-bit word.
fn is_nat_ty(t: &Ty) -> bool {
    match &t.kind {
        TyKind::Nat => true,
        TyKind::Named { name, args } => args.is_empty() && name.rsplit("::").next() == Some("Nat"),
        _ => false,
    }
}

fn is_u64(t: &Ty) -> bool {
    match &t.kind {
        TyKind::Named { name, args } => args.is_empty() && name.rsplit("::").next() == Some("u64"),
        TyKind::OfExpr(e) => matches!(&e.kind, ExprKind::App { head, args, .. }
            if matches!(&head.kind, ExprKind::Var(n) if n.rsplit("::").next() == Some("BitVec"))
                && matches!(args.as_slice(), [Expr { kind: ExprKind::Num(k), .. }] if k.as_u64() == Some(64))),
        _ => false,
    }
}

/// The word a measure is the `toNat` of (`w.toNat()`), which a `runtime
/// fn`'s loop needs: its loop is given `2^64 - 1` passes.
fn measured_word(measure: &Expr) -> Option<&Expr> {
    match &measure.kind {
        ExprKind::Dot { recv, name, args, .. } if name == "toNat" && args.as_ref().is_none_or(|a| a.is_empty()) => Some(recv),
        _ => None,
    }
}

fn num(n: u64, span: Span) -> Expr { Expr { kind: ExprKind::Num(heather_numeral::Numeral::from_u64(n)), span } }

fn marked(marker: &str, e: Expr, span: Span) -> Expr { call(var(marker, span), vec![e], span) }

impl Lift<'_> {
    /// The word type a range over `lo..hi` counts, if it counts one: a
    /// bound's own type where it is a word, and `u64` for numerals under
    /// [`Ranges::Words`].
    fn word_range(&self, typed: &[Binder], lo: &Expr, hi: &Expr) -> Option<Ty> {
        let numeral = |e: &Expr| matches!(e.kind, ExprKind::Num(_));
        let mut found: Option<Ty> = None;
        for b in [lo, hi] {
            if numeral(b) {
                continue;
            }
            let t = self.infer(typed, b)?;
            if !(is_word_ty(&t) || (self.ranges == Ranges::Counted && is_nat_ty(&t))) {
                return None;
            }
            found.get_or_insert(t);
        }
        match found {
            Some(t) => Some(t),
            None if self.ranges == Ranges::Words => Some(named_ty("u64", vec![], lo.span)),
            None => None,
        }
    }

    /// Lift one `for i in lo..hi` over words (§21): a recursion that counts
    /// `i` from `lo` up to `hi`, its body under the test `i < hi`, so a proof
    /// the body needs about `i` (an index inside an array) is found from it.
    ///
    /// Where the loop's state is the receiver of a `mut self` method, the
    /// recursion is a `mut self` method of the receiver's type,
    /// `T::f#run(mut self x: T, c̄, i: W) → W decreases (hi - i).toNat() {
    /// if i < hi { body; x.f#run(c̄, i + 1) } else { i } }`, the shape a
    /// `runtime fn` of a laid record compiles as a loop; otherwise
    /// `f#run(c̄, v̄, i: W) → S`, returning the state.
    fn lift_counted(&mut self, e: &Expr, scope: &[Local], lo: Expr, hi: Expr, word: Ty) -> R<(Expr, Shape, Option<Expr>)> {
        let (_, x, body, vars) = loop_parts(e).expect("a loop");
        let span = e.span;
        // A `break` or `continue` ends the body in a tree of `\0next`/`\0brk`
        // leaves (the parser's tail lowering): lifted as `f#run`, each
        // `\0next` goes round and each `\0brk` answers the state there.
        if has_leaf(&body.result, &[heather_syntax::RET]) {
            return err("a `for` over words has no `return` yet: `break` out of it, then return after the loop", span);
        }
        let exits = has_leaf(&body.result, &[heather_syntax::NEXT, heather_syntax::BRK]);
        let typed = self.typed(scope);
        // A discarded counter (`for _ in 0..n`): give the lifted counter a
        // fresh name, because `_` is a hole in expressions and cannot be
        // referenced in `i < hi`, `hi - i`, `i + 1`, or as a state field.
        let counter = if x.name == "_" {
            let mut k = self.next_if + 1;
            while typed.iter().any(|b| b.name == format!("__for_i{k}")) {
                k += 1;
            }
            self.next_if = k;
            format!("__for_i{k}")
        } else {
            x.name.clone()
        };
        let ty_of = |n: &str| typed.iter().rev().find(|b| b.name == n);
        let mut state_tys = Vec::new();
        for v in &vars {
            match ty_of(v).and_then(|b| b.ty.clone()) {
                Some(t) => state_tys.push(t),
                None => {
                    return err(
                        format!("the type of `{v}`, which this `for` assigns, could not be recovered: annotate \
                                 it, `let mut {v}: T = …;`"),
                        span,
                    );
                }
            }
        }
        // The facts it cannot change, which its body reads as its own.
        let free = self.free_facts(scope, &vars);
        // Captures: what the body, the upper bound or a fact reads.
        let whole = Expr { kind: ExprKind::Block(Box::new(body.clone())), span: body.span };
        let mut captures: Vec<(String, Ty)> = Vec::new();
        for (i, b) in typed.iter().enumerate() {
            if typed[i + 1..].iter().any(|c| c.name == b.name)
                || b.name == x.name
                || b.name == counter
                || vars.contains(&b.name.as_str())
                || b.name.starts_with('#')
                || !(measure::mentions_context(&whole, &b.name)
                    || measure::mentions_context(&hi, &b.name)
                    || free.iter().any(|p| measure::mentions_ty(p, &b.name)))
            {
                continue;
            }
            let Some(t) = b.ty.clone() else {
                return err(
                    format!("the type of `{}`, which this `for` reads, could not be recovered: annotate its \
                             `let`", b.name),
                    span,
                );
            };
            captures.push((b.name.clone(), t));
        }
        let mut vars = vars;
        if free.is_empty() && is_u64(&word) {
            self.adopt_span(&mut vars, &mut state_tys, &mut captures);
        }
        self.implicit_captures(&mut captures, state_tys.iter());
        // In a `runtime fn`, a count over words whose state and captures
        // are words is the library's `Loop::steps`, the count a field of
        // its state (`Lift::lift_steps`); with the span the function writes
        // among them, over `Mutated<span, S>` (`Lift::lift_steps_over`).
        let span_receiver = self.span_receiver(&vars);
        let words: Vec<usize> = (0..vars.len()).filter(|&k| span_receiver.as_ref().is_none_or(|r| vars[k] != r.name)).collect();
        if !self.free
            && !exits
            && free.is_empty()
            && (span_receiver.is_some() || self.receiver_in(&vars).is_none())
            && is_u64(&word)
            && words.iter().all(|&k| is_u64(&state_tys[k]))
            && captures.iter().all(|(_, t)| is_u64(t))
            && self.solver_params().is_empty()
        {
            let mut names: Vec<String> = words.iter().map(|&k| vars[k].to_string()).collect();
            names.push(counter.clone());
            let mut tys: Vec<Ty> = words.iter().map(|&k| state_tys[k].clone()).collect();
            tys.push(word.clone());
            let i = var(&counter, span);
            let test = op("<", vec![i.clone(), hi.clone()], span);
            let bit = call(
                Expr { kind: ExprKind::TyApp { head: Box::new(var("bool::decide_bit", span)), args: vec![Ty { kind: TyKind::OfExpr(Box::new(test)), span }] }, span },
                vec![],
                span,
            );
            let end = body.result.span;
            let mut next: Vec<Expr> = words.iter().map(|&k| var(vars[k], end)).collect();
            next.push(op("+", vec![var(&counter, end), num(1, end)], end));
            let mut init: Vec<Expr> = words.iter().map(|&k| var(vars[k], span)).collect();
            init.push(lo.clone());
            let gap = op("-", vec![hi.clone(), i.clone()], span);
            let counted = Expr { kind: ExprKind::Dot { recv: Box::new(gap.clone()), name: "toNat".into(), tyargs: vec![], args: Some(vec![]), named: vec![] }, span };
            if let Some(r) = span_receiver {
                let body = self.nested(body, scope, &[(counter.clone(), word.clone())])?;
                return self.lift_steps_over(span, &body, &captures, &names, &tys, &bit, next, init, &counted, &gap, Some((r.name.clone(), r.ty.clone())));
            }
            // A loop inside is written first, as for the span's loop above.
            let body = self.nested(body, scope, &[(counter.clone(), word.clone())])?;
            let lowered = self.lift_steps(span, &body, &captures, &names, &tys, &bit, next, init, &counted, &gap)?;
            // The state's fields are read back by name; with no local but
            // the count, nothing reads it.
            return Ok((lowered.0, if vars.is_empty() { Shape::Single } else { Shape::Record }, None));
        }
        // The receiver of a `mut self` method among the state, with at most
        // one other local beside it.
        let receiver = self.receiver_in(&vars);
        if exits && receiver.is_some() {
            return err("`break` and `continue` in a `for` over a `mut self` receiver are not built yet", span);
        }
        let named = match &receiver {
            Some((r, _)) => named_first(&mut captures, &r.ty),
            None => 0,
        };
        let (mut run, state, run_designed, state_designed) = self.names("run");
        // A method of the receiver's type is a member under a name of its
        // own, `T::f_loop` (`T::f_loop2` for a second loop): a generator
        // over it, and a proof about it, name it as they name `T::f`.
        if receiver.is_some() {
            run = self.method_name();
        }
        let tyargs = self.state_tyargs(&state_tys, span);
        let single = vars.len() == 1;
        let state_ty = if single { state_tys[0].clone() } else { named_ty(&state, tyargs, span) };
        if !single && receiver.is_none() {
            self.push_state(&state, &vars, &state_tys, span);
            self.designations.push((state_designed, state.clone()));
        }
        let i = var(&counter, span);
        let mut params: Vec<Param> = self.solver_params();
        let mut again = body.clone();
        let end = again.result.span;
        let next = op("+", vec![i.clone(), num(1, end)], end);
        let capture_args = |at: Span| -> Vec<Expr> { captures.iter().map(|(n, _)| var(n, at)).collect() };
        let (result, mut recur, done, mut entry, shape) = match &receiver {
            Some((r, other)) => {
                // The receiver first, after only the captures its type names.
                params.extend(captures[..named].iter().map(|(n, t)| param(n, t.clone(), span)));
                params.push(Param { is_self: true, mode: heather_syntax::ParamMode::Write, ..param(&r.name, r.ty.clone(), span) });
                params.extend(captures[named..].iter().map(|(n, t)| param(n, t.clone(), span)));
                let other = other.map(|k| (vars[k], state_tys[k].clone()));
                if let Some((o, t)) = &other {
                    params.push(param(o, t.clone(), span));
                }
                params.push(param(&counter, word.clone(), span));
                // `x.f#run(c̄, o, i + 1)`, as a `mut self` method's own call
                // that ends its body (§19.3).
                let method = run.rsplit("::").next().unwrap_or(&run).to_string();
                let dot = |args: Vec<Expr>, at: Span| Expr {
                    kind: ExprKind::Dot { recv: Box::new(var(&r.name, at)), name: method.clone(), tyargs: vec![], args: Some(args), named: vec![] },
                    span: at,
                };
                let mut on = capture_args(end);
                on.extend(other.iter().map(|(o, _)| var(o, end)));
                on.push(next);
                let recur = marked(heather_syntax::MUTATED_WHOLE, dot(on, end), end);
                // The loop's value: the other local where there is one,
                // otherwise the count where it stopped.
                let (value, value_ty) = match &other {
                    Some((o, t)) => (var(o, span), t.clone()),
                    None => (i.clone(), word.clone()),
                };
                let done = call(var(heather_syntax::MUTATED_RECORD, span), vec![var(&r.name, span), value], span);
                let mut first = capture_args(span);
                first.extend(other.iter().map(|(o, _)| var(o, span)));
                first.push(lo.clone());
                // With the receiver alone, the loop is the receiver after
                // the call; with another local, the `Mutated` the call
                // returns, read back by its fields.
                let (entry, shape) = match &other {
                    None => (marked(heather_syntax::MUTATED_AFTER, dot(first, span), span), Shape::Single),
                    Some(_) => (marked(heather_syntax::MUTATED_WHOLE, dot(first, span), span), Shape::Mutated { receiver: r.name.clone() }),
                };
                let result = Ty { kind: TyKind::Named { name: heather_syntax::MUTATED_RECORD.into(), args: vec![r.ty.clone(), value_ty] }, span };
                self.methods.push(run.clone());
                (result, recur, done, entry, shape)
            }
            None => {
                params.extend(captures.iter().map(|(n, t)| param(n, t.clone(), span)));
                params.extend(vars.iter().zip(&state_tys).map(|(v, t)| param(v, t.clone(), span)));
                params.push(param(&counter, word.clone(), span));
                let state_of = |at: Span| {
                    let args: Vec<Expr> = vars.iter().map(|v| var(v, at)).collect();
                    if single { args.into_iter().next().expect("one local") } else { call(var(&state, at), args, at) }
                };
                let mut on = capture_args(end);
                on.extend(vars.iter().map(|v| var(v, end)));
                on.push(next);
                let recur = call(var(base_name(&run), end), on, end);
                let mut first = capture_args(span);
                first.extend(vars.iter().map(|v| var(v, span)));
                first.push(lo.clone());
                self.methods.push(run_designed.clone());
                (state_ty.clone(), recur, state_of(span), call(var(&run, span), first, span), Shape::of(single))
            }
        };
        // The facts after the count: found where the loop starts, and passed
        // on at each round, by name where they do not read the receiver,
        // otherwise found again (its length, which its type fixes) by a
        // `let` at the body's end, a search the call's elaborations share.
        self.next_if += 1;
        let facts: Vec<Param> = free
            .into_iter()
            .enumerate()
            .map(|(k, p)| param(&format!("__free{}_{k}", self.next_if), Ty { span: p.span, kind: TyKind::Squash(Box::new(p)) }, span))
            .collect();
        let receiver_name = receiver.as_ref().map(|(r, _)| r.name.clone());
        let mut passed: Vec<Expr> = Vec::new();
        for (k, fact) in facts.iter().enumerate() {
            match &receiver_name {
                Some(r) if measure::mentions_ty(&fact.ty, r) => {
                    let name = format!("__free_next{}_{k}", self.next_if);
                    let inner = match &fact.ty.kind { TyKind::Squash(p) => (**p).clone(), _ => fact.ty.clone() };
                    let head = Expr { kind: ExprKind::TyApp { head: Box::new(var("bitvec_omega::found_fact", end)), args: vec![inner] }, span: end };
                    again.stmts.push(Stmt::Let { name: name.clone(), ty: Some(fact.ty.clone()), expr: call(head, vec![], end), span: end, opaque: false });
                    passed.push(var(&name, end));
                }
                _ => passed.push(var(&fact.name, end)),
            }
        }
        if !facts.is_empty() {
            params.extend(facts.iter().cloned());
            add_args(&mut recur, passed);
            add_args(&mut entry, facts.iter().map(|f| found_at_entry(f, span)).collect());
        }
        if exits {
            let result = std::mem::replace(&mut *again.result, var("", end));
            *again.result = leaves(result, &|m, _, _| if m == heather_syntax::NEXT { recur.clone() } else { done.clone() });
        } else {
            *again.result = recur;
        }
        // `if i < hi { body; again } else { done }`, spelled as the parser
        // spells an `if` whose branches do not name its evidence: a match on
        // the comparison's bit with the bit's equation bound, which a search
        // in the body reads as the test (an index inside an array).
        let test = op("<", vec![i.clone(), hi.clone()], span);
        let proposition = Ty { kind: TyKind::OfExpr(Box::new(test.clone())), span };
        let bit = Expr {
            kind: ExprKind::App {
                head: Box::new(Expr {
                    kind: ExprKind::TyApp { head: Box::new(var("bool::decide_bit", span)), args: vec![proposition] },
                    span,
                }),
                args: vec![],
                named: vec![],
                explicit: false,
                goal_oriented: false,
            },
            span,
        };
        self.next_if += 1;
        let branch = Expr {
            kind: ExprKind::Match {
                form: MatchForm::If,
                generated: true,
                scrut: Box::new(bit),
                eqbind: Some(format!("__if_bit_for{}", self.next_if)),
                motive: None,
                arms: vec![
                    Arm { ctor: "True".into(), default: false, binders: vec![], body: Expr { kind: ExprKind::Block(Box::new(again)), span: body.span }, span },
                    Arm { ctor: "False".into(), default: false, binders: vec![], body: done, span },
                ],
                test: None,
            },
            span,
        };
        let gap = op("-", vec![hi.clone(), i.clone()], span);
        let measure = match is_nat_ty(&word) {
            true => gap,
            false => Expr { kind: ExprKind::Dot { recv: Box::new(gap), name: "toNat".into(), tyargs: vec![], args: Some(vec![]), named: vec![] }, span },
        };
        self.parts.push(Part::Decl(Decl {
            visibility: heather_syntax::Visibility::Public,
            kind: DeclKind::Fn,
            is_meta: false,
            is_interface: false, is_spec: false,
            partial: None,
            unfolding: Vec::new(),
            is_evidence: false,
            is_csimp: false,
            value: false,
            elaborates: None,
            name: run.clone(),
            tyvars: self.decl.tyvars.clone(),
            params,
            result,
            return_view: None,
            decreases: Some(measure),
            depth: None,
            body: Block { stmts: vec![], result: Box::new(branch), ons: vec![], span },
            span,
        }));
        if receiver.is_none() {
            self.designations.push((measure::unfold_name(&run_designed), measure::unfold_name(&run)));
            self.designations.push((run_designed, run.clone()));
        }
        Ok((entry, shape, None))
    }
}

/// `\0while(cond, measure)`: a `while`'s header in a loop marker's list.
/// `\0while(c, m[, P[, k]])`: the test, the measure, the invariant, and how
/// many of the invariant's last conjuncts the loop was given rather than
/// written with (`heather_syntax::loop_measure`'s kept facts).
fn while_parts(e: &Expr) -> Option<(&Expr, &Expr, Option<&Expr>, usize)> {
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    if !(2..=4).contains(&args.len()) || !matches!(&head.kind, ExprKind::Var(n) if n == heather_syntax::WHILE) {
        return None;
    }
    let kept = match args.get(3).map(|k| &k.kind) {
        Some(ExprKind::Num(k)) => k.as_u64().unwrap_or(0) as usize,
        _ => 0,
    };
    Some((&args[0], &args[1], args.get(2), kept))
}

/// Moves the captures `ty` names to the front, keeping each group's order,
/// and answers how many there are.
fn named_first(captures: &mut Vec<(String, Ty)>, ty: &Ty) -> usize {
    let (mut named, rest): (Vec<_>, Vec<_>) = std::mem::take(captures).into_iter().partition(|(n, _)| measure::mentions_ty(ty, n));
    let count = named.len();
    named.extend(rest);
    *captures = named;
    count
}

/// The conjuncts of a proposition `P ∧ (Q ∧ …)`, each its own.
fn conjuncts(t: &Ty) -> Vec<Ty> {
    match &t.kind {
        TyKind::Named { name, args } if args.len() == 2 && name.rsplit("::").next() == Some("And") => {
            let mut out = conjuncts(&args[0]);
            out.extend(conjuncts(&args[1]));
            out
        }
        _ => vec![t.clone()],
    }
}

/// A condition `decide_bit<P ∧ Q>()` as its tests in order,
/// `[decide_bit<P>(), decide_bit<Q>()]`: tested one after the other, each
/// under the ones before, so `0 < j ∧ s[j - 1] < key` reads `s[j - 1]`
/// where `0 < j` is known (Rust's `&&`). Any other condition is one test.
fn tests_of(cond: &Expr) -> Vec<Expr> {
    if let ExprKind::App { head, args, .. } = &cond.kind
        && args.is_empty()
        && let ExprKind::TyApp { head: bit, args: tys } = &head.kind
        && matches!(&bit.kind, ExprKind::Var(n) if n == "decide_bit" || n == "bool::decide_bit")
        && let [t] = tys.as_slice()
    {
        // `a && b` (a `Bool`, its relations already decided): each operand
        // its own test, the first `&&` operand first.
        if let TyKind::OfExpr(inner) = &t.kind
            && let ExprKind::App { head: op, args: sides, .. } = &inner.kind
            && matches!(&op.kind, ExprKind::OpSymbol { symbol, .. } if symbol == "&&")
            && sides.len() == 2
        {
            return sides.iter().flat_map(|side| tests_of(side)).collect();
        }
        let parts = conjuncts(t);
        if parts.len() > 1 {
            return parts
                .into_iter()
                .map(|p| Expr {
                    kind: ExprKind::App {
                        head: Box::new(Expr { kind: ExprKind::TyApp { head: bit.clone(), args: vec![p] }, span: head.span }),
                        args: vec![],
                        named: vec![],
                        explicit: false,
                        goal_oriented: false,
                    },
                    span: cond.span,
                })
                .collect();
        }
    }
    vec![cond.clone()]
}

/// `call` with `more` after its arguments: a function's application, a
/// method's call, or either under a marker (`\0mutated_whole(…)`).
fn add_args(call: &mut Expr, more: Vec<Expr>) {
    match &mut call.kind {
        ExprKind::App { head, args, .. } => {
            if let [inner] = args.as_mut_slice()
                && matches!(&head.kind, ExprKind::Var(n) if n.starts_with('\0'))
            {
                return add_args(inner, more);
            }
            args.extend(more);
        }
        ExprKind::Dot { args: Some(args), .. } => args.extend(more),
        _ => {}
    }
}

/// The propositions a test `decide_bit<P>()` decides, conjunct by conjunct
/// as [`tests_of`] splits it; none for anything else.
fn tested_props(scrut: &Expr) -> Vec<Ty> {
    tests_of(scrut)
        .iter()
        .filter_map(|t| match &t.kind {
            ExprKind::App { head, args, .. } if args.is_empty() => match &head.kind {
                ExprKind::TyApp { head: bit, args: tys } if matches!(&bit.kind, ExprKind::Var(n) if n == "decide_bit" || n == "bool::decide_bit") && tys.len() == 1 => {
                    Some(tys[0].clone())
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// Whether a type takes a value as an index (`Bytes(n)`), not only types
/// (`List<u8>`).
fn value_indexed(t: &Ty) -> bool {
    match &t.kind {
        TyKind::OfExpr(e) => matches!(&e.kind, ExprKind::App { args, .. } if !args.is_empty()),
        TyKind::Named { args, .. } => args.iter().any(|a| matches!(a.kind, TyKind::OfExpr(_))),
        _ => false,
    }
}

/// `fact` with each `r.len()` read as a name of its own: the length of a
/// receiver whose type carries it (`Bytes(n)`) is that index, which no
/// store into the receiver changes, as the receiver keeps its type.
fn without_len(fact: &Ty, r: &str) -> Ty {
    let mut out = fact.clone();
    if let TyKind::OfExpr(e) = &mut out.kind {
        crate::alpha::walk_expr_mut(e, &mut |x| match &x.kind {
            ExprKind::Dot { recv, name, args: Some(args), .. }
                if name == "len" && args.is_empty() && matches!(&recv.kind, ExprKind::Var(n) if n == r) =>
            {
                *x = var("#len", x.span);
                true
            }
            _ => false,
        });
    }
    out
}

/// The invariant's facts, one squashed parameter each.
fn invariant_facts(invariant: Option<&Expr>) -> Vec<Ty> {
    match invariant.map(|e| &e.kind) {
        Some(ExprKind::TyLit(t)) => conjuncts(t),
        _ => vec![],
    }
}

/// `\0after(#forN, rest)`: the loop's name and the rest of the body.
fn after_parts(e: &Expr) -> Option<(String, &Expr)> {
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    if args.len() != 2 || !matches!(&head.kind, ExprKind::Var(n) if n == heather_syntax::AFTER) {
        return None;
    }
    let ExprKind::Var(l) = &args[0].kind else { return None };
    Some((l.clone(), &args[1]))
}

/// The marker of a leaf call `\0next(…)` and the like.
fn leaf_of<'e>(e: &'e Expr, markers: &[&str]) -> Option<(&'e str, &'e [Expr])> {
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    let ExprKind::Var(n) = &head.kind else { return None };
    markers.contains(&n.as_str()).then_some((n.as_str(), args.as_slice()))
}

fn has_leaf(e: &Expr, markers: &[&str]) -> bool {
    let mut found = false;
    crate::surface::walk_expr(e, &mut |x| found |= leaf_of(x, markers).is_some());
    found
}

/// Whether a statement binds a nested loop's kept fact (`__heldN_k`).
fn is_held(st: &Stmt) -> bool { matches!(st, Stmt::Let { name, .. } if name.starts_with("__held")) }

/// A tail-lowered body's tree of tests without its kept facts' `let`s: the
/// state a pass goes on to reads none of them, and their proofs read the
/// loop's test, which the turn's next state is read without.
fn without_held(e: Expr) -> Expr {
    let span = e.span;
    match e.kind {
        ExprKind::Block(mut b) => {
            b.stmts.retain(|st| !is_held(st));
            let r = std::mem::replace(&mut *b.result, var("", span));
            *b.result = without_held(r);
            Expr { kind: ExprKind::Block(b), span }
        }
        ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test } => {
            let arms = arms.into_iter().map(|mut a| { a.body = without_held(a.body); a }).collect();
            Expr { kind: ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test }, span }
        }
        kind => Expr { kind, span },
    }
}

/// A tail-lowered body's tests, each binding its equation (`__less_hK`)
/// where it binds none: a proof by the same tests then has, in each arm,
/// the goal at that arm (a convoy match).
fn with_equations(e: Expr, k: &mut usize) -> Expr {
    let span = e.span;
    match e.kind {
        ExprKind::Block(mut b) => {
            let r = std::mem::replace(&mut *b.result, var("", span));
            *b.result = with_equations(r, k);
            Expr { kind: ExprKind::Block(b), span }
        }
        ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test } => {
            let eqbind = eqbind.or_else(|| {
                *k += 1;
                Some(format!("__less_h{k}"))
            });
            let arms = arms.into_iter().map(|mut a| { a.body = with_equations(a.body, k); a }).collect();
            Expr { kind: ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test }, span }
        }
        kind => Expr { kind, span },
    }
}

/// Whether a tail-lowered body has a leaf among `markers` where [`leaves`]
/// finds them: not inside a loop nested in it, whose own leaves they are.
fn has_tail_leaf(e: &Expr, markers: &[&str]) -> bool {
    if leaf_of(e, markers).is_some() {
        return true;
    }
    match &e.kind {
        ExprKind::Block(b) => has_tail_leaf(&b.result, markers),
        ExprKind::Match { arms, .. } => arms.iter().any(|a| has_tail_leaf(&a.body, markers)),
        _ => false,
    }
}

/// Rewrite the leaves of a tail-lowered body: they sit in the result of a
/// block or of a `match` arm, and nowhere else.
fn leaves(e: Expr, f: &dyn Fn(&str, Vec<Expr>, Span) -> Expr) -> Expr {
    let markers = [heather_syntax::NEXT, heather_syntax::BRK, heather_syntax::RET];
    if let Some((m, args)) = leaf_of(&e, &markers) {
        return f(m, args.to_vec(), e.span);
    }
    let span = e.span;
    match e.kind {
        ExprKind::Block(mut b) => {
            let r = std::mem::replace(&mut *b.result, var("", span));
            *b.result = leaves(r, f);
            Expr { kind: ExprKind::Block(b), span }
        }
        ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test } => {
            let arms = arms.into_iter().map(|mut a| { a.body = leaves(a.body, f); a }).collect();
            Expr { kind: ExprKind::Match { form, generated, scrut, eqbind, motive, arms, test: test.clone() }, span }
        }
        kind => Expr { kind, span },
    }
}

fn contains_loop(e: &Expr) -> bool {
    let mut found = false;
    crate::surface::walk_expr(e, &mut |x| found |= loop_parts(x).is_some());
    found
}

/// Lower a declaration whose body holds loops (module docs).
/// `free`: whether a loop is given the facts it cannot change
/// ([`Lift::free_facts`]); not under a prefix generator, which reflects the
/// lifted loops as programs and has no parameter that is a proof yet.
///
/// `tested_body`: whether a `while`'s body goes inside its test
/// ([`Lift::tested_body`]).
pub(crate) fn lower(decl: &Decl, tys: &dyn BinderTys, ranges: Ranges, free: bool, tested_body: bool) -> R<Family> {
    // A `decreases` function's loops are lifted as any are (a loop nested
    // in a loop is one, in the function the outer loop lifts to); its
    // equation is the measure lowering's own `f_unfold`, not §7.1's.
    let measured = decl.decreases.is_some();
    let mut lift = Lift {
        adopted: None,
        decl,
        tys,
        ranges,
        methods: Vec::new(),
        next_if: 0,
        tested_body,
        loops: count_loops(&decl.body),
        next: 0,
        parts: Vec::new(),
        designations: Vec::new(),
        held: Vec::new(),
        known: Vec::new(),
        free,
        decreases: Vec::new(),
    };
    let mut scope: Vec<Local> =
        decl.params.iter().map(|p| Local { name: p.name.clone(), written: Some(p.ty.clone()), value: None }).collect();
    let body = lift.block(decl.body.clone(), &mut scope)?;
    let mut parts = std::mem::take(&mut lift.parts);
    let span = decl.span;
    let mut head = var(&decl.name, span);
    if !decl.tyvars.is_empty() {
        head = Expr {
            kind: ExprKind::TyApp {
                head: Box::new(head),
                args: decl.tyvars.iter().map(|t| named_ty(&t.name, vec![], span)).collect(),
            },
            span,
        };
    }
    let lhs = Expr {
        kind: ExprKind::App {
            head: Box::new(head),
            args: decl.params.iter().map(|p| var(&p.name, span)).collect(),
            named: vec![],
            explicit: true,
            goal_oriented: false,
        },
        span,
    };
    let rhs = Expr { kind: ExprKind::Block(Box::new(body.clone())), span: body.span };
    let unfold = Decl {
        visibility: heather_syntax::Visibility::Public,
        kind: DeclKind::Theorem,
        is_meta: false,
        is_evidence: false,
            is_csimp: false,
        is_interface: false, is_spec: false, partial: None,
        value: false,
        elaborates: None,
        name: measure::unfold_name(&decl.name),
        tyvars: decl.tyvars.clone(),
        params: decl.params.clone(),
        result: Ty { kind: TyKind::Eq(Box::new(lhs), Box::new(rhs)), span },
        return_view: None,
        decreases: None,
        depth: None,
        unfolding: Vec::new(),
        body: Block { stmts: vec![], result: Box::new(Expr { kind: ExprKind::Refl, span }), ons: vec![], span },
        span,
    };
    parts.push(Part::Decl(Decl { body, ..decl.clone() }));
    Ok(Family { parts, methods: lift.methods, unfold: (!measured).then_some(unfold), designations: lift.designations, decreases: lift.decreases })
}
