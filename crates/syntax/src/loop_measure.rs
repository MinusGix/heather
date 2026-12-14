//! A `while` with no `decreases`: its measure inferred from its condition
//! and the way each pass moves the locals the condition compares, and the
//! facts an enclosing loop needs about a loop inside it
//! (issues/loop-auto-decreases-and-monotonicity.md,
//! docs/language/sequencing-surface-design.md §5.3.1).
//!
//! The analysis reads a loop body **as lowered** ([`crate::imperative`]):
//! straight `let`s in SSA order, a statement form's join (`let #stageN =
//! match c { … Mutated(v₁, …) }` and its reads `.after`/`.value`), a nested
//! loop `let #forN = \0loop(…)` and its reads `\0proj(#forN, v)`, and, where
//! the body exits early or was spread (below), a tree of `\0next(v̄)`/`\0brk(v̄)`
//! leaves. It follows one local `v` at a time, as a [`Delta`] from its value
//! where the pass began.
//!
//! - **Inference.** `while a < b` (any conjunct of the condition) where `a`
//!   rises on every pass that goes round and `b` stays (or `b` falls and `a`
//!   stays): the measure is `b - a` — `k` itself for `0 < k` — written
//!   `\0auto_measure(b - a, v, bounded)`. The elaborator reads it at `v`'s
//!   type: `b - a` over `Nat`, `(b - a).toNat()` otherwise; over a word only
//!   where `bounded` says no pass steps past the other side (`i := i + 1`
//!   under `i < n` keeps `i <= n`, `i := i + 2` may wrap).
//! - **Monotone nested loops.** A loop inside one whose measure reads `v`, that
//!   assigns `v` and only ever raises it (or only lowers it), is given the
//!   invariant `v₀ <= v` (`v <= v₀`) over a snapshot `let __startN = v;`
//!   taken just before it, and `v <= b` (`a <= v`) where its own condition is
//!   `v < b` (`a < v`) over the enclosing loop's other side and that holds
//!   where it starts. The invariant is the loop's to keep (`bv_omega` at each
//!   round, §23.4), and after it the facts are in scope for the enclosing
//!   loop's decrease (`Checking::release_squashed_facts`).
//! - **Spreading.** A statement form whose arms hold such a loop would hide
//!   those facts behind its join: the enclosing loop's body is lowered in
//!   tail position there ([`crate::imperative`]'s `tail`), the rest of the
//!   pass copied into each arm, so the decrease is found where the facts are.
use crate::ast::*;

/// `\0auto_measure(b - a, v, bounded)`: an inferred measure, read by the
/// elaborator at the type of the local `v` (module docs).
pub const AUTO_MEASURE: &str = "\0auto_measure";

/// How a local stands against its value where the pass began.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Delta {
    Same,
    /// At least its start (`strict`: above it); `bounded`: still within
    /// the other side of the comparison the analysis follows.
    Up { strict: bool, bounded: bool },
    Down { strict: bool, bounded: bool },
    Unknown,
}

impl Delta {
    fn meet(self, other: Delta) -> Delta {
        use Delta::*;
        match (self, other) {
            (Same, Same) => Same,
            (Same, Up { bounded, .. }) | (Up { bounded, .. }, Same) => Up { strict: false, bounded },
            (Same, Down { bounded, .. }) | (Down { bounded, .. }, Same) => Down { strict: false, bounded },
            (Up { strict: s, bounded: b }, Up { strict: t, bounded: c }) => Up { strict: s && t, bounded: b && c },
            (Down { strict: s, bounded: b }, Down { strict: t, bounded: c }) => Down { strict: s && t, bounded: b && c },
            _ => Unknown,
        }
    }
}

/// A value the analysis reads: a delta of the followed local, a join's
/// state, or a nested loop's effect on the local.
#[derive(Clone, Debug)]
enum Abs {
    D(Delta),
    Tuple(Vec<Abs>),
    Other,
}

/// Which side of the comparison the followed local is on, and the other
/// side: `v < other` (`Lo`) or `other < v` (`Hi`).
#[derive(Clone, Debug)]
enum Role {
    Lo(Expr),
    Hi(Expr),
    None,
}

/// A loop nested in the analysed body that the enclosing loop needs facts
/// about: the span of its `\0loop` call, the local, which way it moves it
/// and, where the loop keeps it within the enclosing comparison, the
/// fact's other side.
#[derive(Clone, Debug)]
struct Kept {
    at: Span,
    var: String,
    up: bool,
    bound: Option<Expr>,
}

fn var(name: &str, span: Span) -> Expr { Expr { kind: ExprKind::Var(name.into()), span } }

fn op(sym: &str, args: Vec<Expr>, span: Span) -> Expr {
    Expr {
        kind: ExprKind::App {
            head: Box::new(Expr { kind: ExprKind::OpSymbol { symbol: sym.into(), fixity: OpFixity::Infix }, span }),
            args,
            named: Vec::new(),
            explicit: false,
            goal_oriented: false,
        },
        span,
    }
}

fn binary<'e>(e: &'e Expr, sym: &str) -> Option<(&'e Expr, &'e Expr)> {
    match &e.kind {
        ExprKind::App { head, args, named, .. } if named.is_empty() && args.len() == 2 => match &head.kind {
            ExprKind::OpSymbol { symbol, fixity: OpFixity::Infix } if symbol == sym => Some((&args[0], &args[1])),
            _ => None,
        },
        _ => None,
    }
}

fn numeral(e: &Expr) -> Option<u64> {
    match &e.kind {
        ExprKind::Num(n) => n.as_u64(),
        _ => None,
    }
}

fn name_of(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        _ => None,
    }
}

fn head_is<'e>(e: &'e Expr, marker: &str) -> Option<&'e [Expr]> {
    match &e.kind {
        ExprKind::App { head, args, .. } if matches!(&head.kind, ExprKind::Var(n) if n == marker) => Some(args),
        _ => None,
    }
}

fn mentions(e: &Expr, name: &str) -> bool {
    let mut found = false;
    walk(e, &mut |x| found |= matches!(&x.kind, ExprKind::Var(n) if n == name));
    found
}

fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    crate::try_lower::visit_children(e, &mut |x| walk(x, f));
}

/// The comparisons `a < b` a `while`'s test `decide_bit<c>()` holds while
/// it goes round: `c` itself, or any conjunct of `c₁ ∧ c₂` / `c₁ && c₂`.
pub(crate) fn guards(scrut: &Expr) -> Vec<(Expr, Expr)> {
    fn of_ty(t: &Ty, out: &mut Vec<(Expr, Expr)>) {
        match &t.kind {
            TyKind::Named { name, args } if args.len() == 2 && name.rsplit("::").next() == Some("And") => {
                of_ty(&args[0], out);
                of_ty(&args[1], out);
            }
            TyKind::OfExpr(e) => of_expr(e, out),
            _ => {}
        }
    }
    fn of_expr(e: &Expr, out: &mut Vec<(Expr, Expr)>) {
        if let Some((a, b)) = binary(e, "<") {
            out.push((a.clone(), b.clone()));
        } else if let Some((l, r)) = binary(e, "&&") {
            of_expr(l, out);
            of_expr(r, out);
        } else if let Some(t) = decided(e) {
            of_ty(t, out);
        } else if let ExprKind::TyApp { head, args } = &e.kind
            && matches!(&head.kind, ExprKind::Var(n) if n.rsplit("::").next() == Some("And"))
            && args.len() == 2
        {
            of_ty(&args[0], out);
            of_ty(&args[1], out);
        }
    }
    let mut out = Vec::new();
    if let Some(t) = decided(scrut) {
        of_ty(t, &mut out);
    }
    out
}

/// `decide_bit<T>()`'s `T`.
fn decided(e: &Expr) -> Option<&Ty> {
    let ExprKind::App { head, args, .. } = &e.kind else { return None };
    let ExprKind::TyApp { head: bit, args: tys } = &head.kind else { return None };
    (args.is_empty() && matches!(&bit.kind, ExprKind::Var(n) if n == "decide_bit") && tys.len() == 1).then(|| &tys[0])
}

/// The analysis of one body for one local.
struct Follow<'a> {
    v: &'a str,
    role: Role,
    /// The loop's own locals, in its state's order (a leaf's arguments).
    vars: &'a [String],
    kept: Vec<Kept>,
    /// The paths [`Follow::block_paths`] has forked into so far.
    forks: usize,
}

/// The most paths a body's joins fork the analysis into.
const FORKS: usize = 64;

impl Follow<'_> {
    fn eval(&mut self, e: &Expr, env: &mut Vec<(String, Abs)>) -> Abs {
        let lookup = |env: &Vec<(String, Abs)>, n: &str| env.iter().rev().find(|(m, _)| m == n).map(|(_, a)| a.clone());
        if let Some(n) = name_of(e) {
            return lookup(env, n).unwrap_or(Abs::Other);
        }
        if let Some((x, k)) = binary(e, "+").and_then(|(x, k)| numeral(k).map(|k| (x, k))).or_else(|| binary(e, "+").and_then(|(k, x)| numeral(k).map(|k| (x, k))))
            && k >= 1
        {
            return Abs::D(match self.eval(x, env) {
                Abs::D(Delta::Same) => Delta::Up { strict: true, bounded: k == 1 && matches!(self.role, Role::Lo(_)) },
                Abs::D(Delta::Up { .. }) => Delta::Up { strict: true, bounded: false },
                _ => Delta::Unknown,
            });
        }
        if let Some((x, k)) = binary(e, "-").and_then(|(x, k)| numeral(k).map(|k| (x, k)))
            && k >= 1
        {
            return Abs::D(match self.eval(x, env) {
                Abs::D(Delta::Same) => Delta::Down { strict: true, bounded: k == 1 && matches!(self.role, Role::Hi(_)) },
                Abs::D(Delta::Down { .. }) => Delta::Down { strict: true, bounded: false },
                _ => Delta::Unknown,
            });
        }
        match &e.kind {
            ExprKind::Ascribe { expr, .. } => self.eval(expr, env),
            ExprKind::Block(b) => {
                let mut inner = env.clone();
                self.stmts(&b.stmts, &mut inner);
                self.eval(&b.result, &mut inner)
            }
            ExprKind::Match { arms, .. } => {
                let mut out: Option<Abs> = None;
                for arm in arms {
                    let mut inner = env.clone();
                    let a = self.eval(&arm.body, &mut inner);
                    out = Some(match out {
                        None => a,
                        Some(b) => join(b, a),
                    });
                }
                out.unwrap_or(Abs::Other)
            }
            ExprKind::App { head, args, .. } if args.len() == 2 && matches!(&head.kind, ExprKind::Var(n) if n == "Mutated") => {
                Abs::Tuple(vec![self.eval(&args[0], env), self.eval(&args[1], env)])
            }
            ExprKind::Dot { recv, name, args: None, .. } if name == "after" || name == "value" => match self.eval(recv, env) {
                Abs::Tuple(mut parts) if parts.len() == 2 => parts.swap_remove(if name == "after" { 0 } else { 1 }),
                _ => Abs::Other,
            },
            _ => match head_is(e, crate::imperative::PROJ) {
                Some([l, w]) if name_of(w) == Some(self.v) => name_of(l).and_then(|l| lookup(env, l)).unwrap_or(Abs::Other),
                _ => Abs::Other,
            },
        }
    }

    fn stmts(&mut self, stmts: &[Stmt], env: &mut Vec<(String, Abs)>) {
        for s in stmts {
            let Stmt::Let { name, expr, .. } = s else { continue };
            let value = if head_is(expr, crate::imperative::LOOP).is_some() {
                // A nested loop: its effect on the local, composed with
                // where the local stands as it starts, read back by its
                // `\0proj`.
                let start = match self.eval(&var(self.v, expr.span), env) {
                    Abs::D(d) => d,
                    _ => Delta::Unknown,
                };
                Abs::D(self.nested(expr, start))
            } else {
                self.eval(expr, env)
            };
            env.push((name.clone(), value));
        }
    }

    /// A nested `\0loop(header, λ x => body, v̄)`'s effect on the local,
    /// from `start`, recording what the enclosing loop needs it to keep.
    fn nested(&mut self, e: &Expr, start: Delta) -> Delta {
        let Some(args) = head_is(e, crate::imperative::LOOP) else { return Delta::Unknown };
        let inner_vars: Vec<String> = args[2..].iter().filter_map(|a| name_of(a).map(str::to_string)).collect();
        if !inner_vars.iter().any(|n| n == self.v) {
            return start;
        }
        // Only a `while` is followed: a `for`'s count is its own.
        let Some(header) = head_is(&args[0], crate::imperative::WHILE) else { return Delta::Unknown };
        let ExprKind::Lam { body, .. } = &args[1].kind else { return Delta::Unknown };
        // The nested loop's own comparison over the local, if it is the
        // enclosing one's (`i < n` inside `i < n`): then it keeps the bound.
        let same_side = |other: &Expr, inner: &Expr| same(other, inner);
        let inner_role = guards(&header[0]).into_iter().find_map(|(a, b)| {
            if name_of(&a) == Some(self.v) && matches!(&self.role, Role::Lo(o) if same_side(o, &b)) && !assigned_in(&b, &inner_vars) {
                Some(Role::Lo(b))
            } else if name_of(&b) == Some(self.v) && matches!(&self.role, Role::Hi(o) if same_side(o, &a)) && !assigned_in(&a, &inner_vars) {
                Some(Role::Hi(a))
            } else {
                None
            }
        });
        let mut inner = Follow { v: self.v, role: inner_role.clone().unwrap_or(Role::None), vars: &inner_vars, kept: Vec::new(), forks: 0 };
        let paths = inner.paths(body, &mut vec![(self.v.to_string(), Abs::D(Delta::Same))]);
        let effect = paths.iter().fold(Delta::Same, |acc, (_, d)| acc.meet(*d));
        let (up, keeps_bound) = match effect {
            Delta::Same => return start,
            Delta::Up { bounded, .. } => (true, bounded && matches!(inner_role, Some(Role::Lo(_)))),
            Delta::Down { bounded, .. } => (false, bounded && matches!(inner_role, Some(Role::Hi(_)))),
            Delta::Unknown => return Delta::Unknown,
        };
        // Within the bound where it starts: the loop may keep it.
        let starts_bounded = matches!(start, Delta::Same | Delta::Up { bounded: true, .. } | Delta::Down { bounded: true, .. });
        let bounded = keeps_bound && starts_bounded;
        let bound = bounded.then(|| match &self.role {
            Role::Lo(o) | Role::Hi(o) => o.clone(),
            Role::None => unreachable!("a kept bound has a side"),
        });
        self.kept.push(Kept { at: e.span, var: self.v.to_string(), up, bound });
        match (start, up) {
            (Delta::Same, true) => Delta::Up { strict: false, bounded },
            (Delta::Same, false) => Delta::Down { strict: false, bounded },
            (Delta::Up { strict, .. }, true) => Delta::Up { strict, bounded },
            (Delta::Down { strict, .. }, false) => Delta::Down { strict, bounded },
            _ => Delta::Unknown,
        }
    }

    /// A block's paths. A join (`let #stageN = match c { … }`) forks them,
    /// one per arm, so that two locals moved in different arms (`lo` in one,
    /// `hi` in the other) are read together; past [`FORKS`] paths a join is
    /// read as the meet of its arms.
    fn block_paths(&mut self, stmts: &[Stmt], result: &Expr, env: &mut Vec<(String, Abs)>) -> Vec<(bool, Delta)> {
        for (k, s) in stmts.iter().enumerate() {
            let Stmt::Let { name, expr, .. } = s else { continue };
            if let ExprKind::Match { arms, .. } = &expr.kind
                && arms.len() > 1
                && self.forks + arms.len() <= FORKS
            {
                self.forks += arms.len() - 1;
                let mut out = Vec::new();
                for arm in arms {
                    let mut inner = env.clone();
                    let value = self.eval(&arm.body, &mut inner.clone());
                    inner.push((name.clone(), value));
                    out.extend(self.block_paths(&stmts[k + 1..], result, &mut inner));
                }
                return out;
            }
            self.stmts(std::slice::from_ref(s), env);
        }
        self.paths(result, env)
    }

    /// Every way a pass ends: whether it goes round, and the local there.
    fn paths(&mut self, e: &Expr, env: &mut Vec<(String, Abs)>) -> Vec<(bool, Delta)> {
        let delta = |a: Abs| match a {
            Abs::D(d) => d,
            _ => Delta::Unknown,
        };
        match &e.kind {
            ExprKind::Block(b) => {
                let mut inner = env.clone();
                return self.block_paths(&b.stmts, &b.result, &mut inner);
            }
            ExprKind::Match { arms, .. } => {
                let mut out = Vec::new();
                for arm in arms {
                    let mut inner = env.clone();
                    out.extend(self.paths(&arm.body, &mut inner));
                }
                return out;
            }
            _ => {}
        }
        let leaf = |this: &mut Self, args: &[Expr], env: &mut Vec<(String, Abs)>| -> Delta {
            match this.vars.iter().position(|n| n == this.v).and_then(|k| args.get(k)) {
                Some(a) => delta(this.eval(a, env)),
                None => Delta::Unknown,
            }
        };
        if let Some(args) = head_is(e, crate::imperative::NEXT).or_else(|| head_is(e, crate::imperative::STATE)) {
            return vec![(true, leaf(self, args, env))];
        }
        if let Some(args) = head_is(e, crate::imperative::BRK) {
            return vec![(false, leaf(self, args, env))];
        }
        if head_is(e, crate::imperative::RET).is_some() {
            return vec![(false, Delta::Same)];
        }
        // A carrier loop's step: `Pointed::ret(Step::Continue(state))`.
        if let Some([inner]) = head_is(e, crate::try_lower::POINTED_RET) {
            return self.paths(inner, env);
        }
        if let Some([state]) = head_is(e, "Step::Continue") {
            let parts = flatten_state(state, self.vars.len());
            return vec![(true, leaf(self, &parts, env))];
        }
        vec![(true, Delta::Unknown)]
    }
}

/// A carrier loop's state, `v` or `Mutated(v₁, Mutated(v₂, …))`, as its
/// parts in order.
fn flatten_state(e: &Expr, n: usize) -> Vec<Expr> {
    if n <= 1 {
        return vec![e.clone()];
    }
    match head_is(e, "Mutated") {
        Some([a, rest]) => {
            let mut out = vec![a.clone()];
            out.extend(flatten_state(rest, n - 1));
            out
        }
        _ => vec![],
    }
}

fn join(a: Abs, b: Abs) -> Abs {
    match (a, b) {
        (Abs::D(x), Abs::D(y)) => Abs::D(x.meet(y)),
        (Abs::Tuple(xs), Abs::Tuple(ys)) if xs.len() == ys.len() => Abs::Tuple(xs.into_iter().zip(ys).map(|(x, y)| join(x, y)).collect()),
        (Abs::Other, Abs::Other) => Abs::Other,
        _ => Abs::D(Delta::Unknown),
    }
}

/// The same expression, spans aside: a name, a numeral, or a field, call
/// or operation over such (`n`, `xs.len()`, `n - 1`).
fn same(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Var(x), ExprKind::Var(y)) => x == y,
        (ExprKind::Num(x), ExprKind::Num(y)) => x == y,
        (ExprKind::OpSymbol { symbol: x, .. }, ExprKind::OpSymbol { symbol: y, .. }) => x == y,
        (ExprKind::Dot { recv: r, name: n, args: xs, tyargs: t, named: m }, ExprKind::Dot { recv: q, name: o, args: ys, tyargs: u, named: k }) => {
            n == o && t.is_empty() && u.is_empty() && m.is_empty() && k.is_empty() && same(r, q)
                && match (xs, ys) {
                    (None, None) => true,
                    (Some(xs), Some(ys)) => xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y)),
                    _ => false,
                }
        }
        (ExprKind::App { head: h, args: xs, named: m, .. }, ExprKind::App { head: g, args: ys, named: k, .. }) => {
            m.is_empty() && k.is_empty() && same(h, g) && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y))
        }
        _ => false,
    }
}

fn assigned_in(e: &Expr, vars: &[String]) -> bool { vars.iter().any(|v| mentions(e, v)) }

/// What inference found: the measure, or why there is none.
pub(crate) enum Inferred {
    Measure(Expr),
    Not(String),
}

/// The locals a `while`'s test compares (inference follows them).
pub(crate) fn compared(scrut: &Expr, vars: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for (a, b) in guards(scrut) {
        for side in [a, b] {
            if let Some(n) = name_of(&side)
                && vars.iter().any(|v| v == n)
                && !out.iter().any(|o| o == n)
            {
                out.push(n.to_string());
            }
        }
    }
    out
}

/// The measure of a `while` with test `scrut` (`decide_bit<c>()`) over
/// the lowered `body` (module docs), its locals `vars`.
pub(crate) fn infer(scrut: &Expr, body: &Expr, vars: &[String]) -> Inferred {
    let comparisons = guards(scrut);
    if comparisons.is_empty() {
        return Inferred::Not(
            "its condition compares nothing with `<`: a measure is inferred from a condition \
             `i < n`, `0 < k` or `lo < hi` (or a conjunct of one)"
                .into(),
        );
    }
    let is_local = |e: &Expr| name_of(e).is_some_and(|n| vars.iter().any(|v| v == n));
    let mut why: Option<String> = None;
    for (a, b) in &comparisons {
        let span = a.span.join(b.span);
        // Each side a local the loop follows, or one it does not assign.
        let follow = |side: &Expr, role: Role| -> Option<Vec<(bool, Delta)>> {
            let n = name_of(side)?;
            let mut f = Follow { v: n, role, vars, kept: Vec::new(), forks: 0 };
            Some(f.paths(body, &mut vec![(n.to_string(), Abs::D(Delta::Same))]))
        };
        if !is_local(a) && !is_local(b) {
            why.get_or_insert_with(|| "neither side of its `<` is a local the loop assigns".into());
            continue;
        }
        if (!is_local(a) && assigned_in(a, vars)) || (!is_local(b) && assigned_in(b, vars)) {
            why.get_or_insert_with(|| "a side of its `<` reads a local the loop assigns, through an expression".into());
            continue;
        }
        let lo = if is_local(a) { follow(a, Role::Lo(b.clone())) } else { None };
        let hi = if is_local(b) { follow(b, Role::Hi(a.clone())) } else { None };
        let count = lo.as_ref().or(hi.as_ref()).map_or(0, |p| p.len());
        let mut ok = true;
        let mut bounded = true;
        for k in 0..count {
            let (goes, dl) = lo.as_ref().map_or((true, Delta::Same), |p| p[k]);
            let dh = hi.as_ref().map_or(Delta::Same, |p| p[k].1);
            if !goes {
                continue;
            }
            match (dl, dh) {
                (Delta::Up { strict: true, bounded: b }, Delta::Same) | (Delta::Same, Delta::Down { strict: true, bounded: b }) => bounded &= b,
                _ => ok = false,
            }
        }
        if ok && count > 0 {
            let lhs = name_of(a).map(str::to_string);
            let rhs = name_of(b).map(str::to_string);
            let measure = if numeral(a) == Some(0) { b.clone() } else { op("-", vec![b.clone(), a.clone()], span) };
            let local = if lo.is_some() { lhs } else { rhs }.expect("a followed side");
            let flag = Expr { kind: ExprKind::Num(heather_numeral::Numeral::from_u64(bounded as u64)), span };
            return Inferred::Measure(Expr {
                kind: ExprKind::App {
                    head: Box::new(var(AUTO_MEASURE, span)),
                    args: vec![measure, var(&local, span), flag],
                    named: Vec::new(),
                    explicit: false,
                    goal_oriented: false,
                },
                span,
            });
        }
        let moved = if lo.is_some() && hi.is_some() {
            format!("neither `{}` rises nor `{}` falls", name_of(a).unwrap_or("?"), name_of(b).unwrap_or("?"))
        } else if lo.is_some() {
            format!("`{0}` does not rise (`{0} := {0} + 1`)", name_of(a).unwrap_or("?"))
        } else {
            format!("`{0}` does not fall (`{0} := {0} - 1`)", name_of(b).unwrap_or("?"))
        };
        why.get_or_insert_with(|| format!("{moved} on every pass that goes round, with the other side of `<` unchanged"));
    }
    Inferred::Not(why.unwrap_or_else(|| "no comparison of its condition fits".into()))
}

/// Does `stmts` (a loop body as written) hold a statement form with a
/// nested `while` that assigns one of `vars`? Then the body is lowered in
/// tail position (module docs: spreading).
pub(crate) fn spreads(s: &Stmt, vars: &[String]) -> bool {
    let Stmt::Let { expr, .. } = s else { return false };
    let Some(form) = head_is(expr, crate::imperative::STMT).and_then(|a| a.first()) else { return false };
    let mut found = false;
    walk(form, &mut |x| {
        if let Some(args) = head_is(x, crate::imperative::LOOP)
            && head_is(&args[0], crate::imperative::WHILE).is_some()
            && args[2..].iter().any(|a| name_of(a).is_some_and(|n| vars.iter().any(|v| v == n)))
        {
            found = true;
        }
    });
    found
}

/// The locals among `vars` that a measure reads.
pub(crate) fn measured(measure: &Expr, vars: &[String]) -> Vec<String> {
    vars.iter().filter(|v| mentions(measure, v)).cloned().collect()
}

/// Give the loops nested in a lowered `body` the invariants the enclosing
/// loop (test `scrut`, measure reading `measured`) needs (module docs).
pub(crate) fn keep_nested(scrut: &Expr, body: &mut Expr, vars: &[String], measured: &[String], next: &mut usize) {
    let comparisons = guards(scrut);
    let mut kept: Vec<Kept> = Vec::new();
    for v in measured {
        let role = comparisons
            .iter()
            .find_map(|(a, b)| {
                if name_of(a) == Some(v) && !assigned_in(b, vars) {
                    Some(Role::Lo(b.clone()))
                } else if name_of(b) == Some(v) && !assigned_in(a, vars) {
                    Some(Role::Hi(a.clone()))
                } else {
                    None
                }
            })
            .unwrap_or(Role::None);
        let mut f = Follow { v, role, vars, kept: Vec::new(), forks: 0 };
        f.paths(body, &mut vec![(v.clone(), Abs::D(Delta::Same))]);
        kept.extend(f.kept);
    }
    // One loop is met once per forked path: it keeps a fact where every
    // path agrees on it.
    let mut merged: Vec<Kept> = Vec::new();
    for k in kept {
        match merged.iter_mut().find(|m| m.at == k.at && m.var == k.var) {
            Some(m) if m.up != k.up => m.var.clear(),
            Some(m) => {
                if k.bound.is_none() {
                    m.bound = None;
                }
            }
            None => merged.push(k),
        }
    }
    merged.retain(|k| !k.var.is_empty());
    if !merged.is_empty() {
        insert_kept(body, &merged, next);
    }
}

fn insert_kept(e: &mut Expr, kept: &[Kept], next: &mut usize) {
    match &mut e.kind {
        ExprKind::Block(b) => {
            let mut stmts = Vec::with_capacity(b.stmts.len());
            for mut s in std::mem::take(&mut b.stmts) {
                if let Stmt::Let { expr, .. } = &mut s {
                    let at = expr.span;
                    let mine: Vec<&Kept> = kept.iter().filter(|k| k.at == at).collect();
                    if !mine.is_empty() && head_is(expr, crate::imperative::LOOP).is_some() {
                        for k in mine {
                            let snapshot = format!("__start{}", *next);
                            *next += 1;
                            stmts.push(Stmt::Let {
                                name: snapshot.clone(),
                                ty: Some(Ty { kind: TyKind::TypeOf(Box::new(var(&k.var, at))), span: at }),
                                expr: var(&k.var, at),
                                span: at,
                                opaque: false,
                            });
                            add_invariant(expr, k, &snapshot);
                        }
                    } else {
                        insert_kept(expr, kept, next);
                    }
                }
                stmts.push(s);
            }
            b.stmts = stmts;
            insert_kept(&mut b.result, kept, next);
        }
        ExprKind::Match { arms, .. } => {
            for arm in arms {
                insert_kept(&mut arm.body, kept, next);
            }
        }
        _ => {}
    }
}

/// The nested loop's header `\0while(c, m[, P])` with `P` conjoined with
/// what it keeps: `v₀ <= v` (or `v <= v₀`), and its bound.
fn add_invariant(e: &mut Expr, k: &Kept, snapshot: &str) {
    let ExprKind::App { args, .. } = &mut e.kind else { return };
    let ExprKind::App { args: header, .. } = &mut args[0].kind else { return };
    let at = header[0].span;
    let fact = |a: Expr, b: Expr| Ty { kind: TyKind::OfExpr(Box::new(op("<=", vec![a, b], at))), span: at };
    let mut facts = vec![if k.up { fact(var(snapshot, at), var(&k.var, at)) } else { fact(var(&k.var, at), var(snapshot, at)) }];
    if let Some(other) = &k.bound {
        facts.push(if k.up { fact(var(&k.var, at), other.clone()) } else { fact(other.clone(), var(&k.var, at)) });
    }
    // How many of the invariant's last conjuncts the loop is given rather
    // than written with (`\0while(c, m, P, k)`): under a prefix generator the
    // elaborator keeps them by theorems about the loop's result rather than
    // as parameters of the loop it compiles
    // (issues/loop-nested-facts-on-lifted-run-path.md).
    let earlier = match header.get(3).map(|x| &x.kind) {
        Some(ExprKind::Num(k)) => k.as_u64().unwrap_or(0) as usize,
        _ => 0,
    };
    let kept = facts.len() + earlier;
    if let Some(ExprKind::TyLit(existing)) = header.get(2).map(|x| &x.kind) {
        facts.insert(0, (**existing).clone());
    }
    let conj = facts
        .into_iter()
        .rev()
        .reduce(|acc, f| Ty { kind: TyKind::Named { name: "And".into(), args: vec![f, acc] }, span: at })
        .expect("a kept fact");
    let lit = Expr { kind: ExprKind::TyLit(Box::new(conj)), span: at };
    if header.len() > 2 {
        header[2] = lit;
    } else {
        header.push(lit);
    }
    let count = Expr { kind: ExprKind::Num(heather_numeral::Numeral::from_u64(kept as u64)), span: at };
    if header.len() > 3 {
        header[3] = count;
    } else {
        header.push(count);
    }
}

/// Why no measure was inferred for a `while` with no `decreases` that was
/// lowered as a carrier's loop, read off its step `λ #s => { let v̄ = #s…;
/// match decide_bit<c>() { True => { body; … }, … } }`: for the refusal in
/// pure code, which then names what was missing.
pub fn why_not_inferred(step: &Expr) -> Option<String> {
    let ExprKind::Lam { body, .. } = &step.kind else { return None };
    let ExprKind::Block(b) = &body.kind else { return None };
    let vars: Vec<String> = b
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Let { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();
    let ExprKind::Match { scrut, arms, .. } = &b.result.kind else { return None };
    let arm = arms.iter().find(|a| a.ctor == "True")?;
    match infer(scrut, &arm.body, &vars) {
        Inferred::Not(why) => Some(why),
        Inferred::Measure(_) => None,
    }
}
