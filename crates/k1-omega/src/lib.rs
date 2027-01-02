#![forbid(unsafe_code)]
//! Proof-producing Fourier–Motzkin elimination for linear Nat arithmetic.
//!
//! A problem is a k1 telescope and a goal in its scope. Terms use Zero,
//! NatLit, Succ, Nat variables, addition and multiplication by a closed
//! constant. [nat_sub] supports up to four distinct truncated differences
//! per problem. Pair projections, beta redexes and Nat matches on known
//! constructors reduce before extraction. Relations are Id Nat, Le, Lt and
//! their negations into Empty 0.
//! Use Empty 0 as the goal for contradiction.
//!
//! Strict bounds use successors. If rational elimination leaves a
//! fractional witness, retry with checked GCD cuts on input and projected
//! rows, then split at one fractional bound. This remains incomplete
//! for general integer linear arithmetic.
//! Replay uses NatLit factors and inductive scaling lemmas. Kernel
//! conversion of closed arithmetic can still take linear time.
//! Limits include 128 binders, 8192 projected rows per stage, 32 cuts,
//! 256 refutation nodes per proof, disequality depth up to 24,
//! 64 distinct variables per normalized sum and replay literals up to
//! 1,000,000. Search spends at most ten million fuel units even when
//! given a larger budget. Resource exhaustion returns [OmegaError::Fuel].
//!
//! ```
//! use heather_k1_omega::{NatPrelude, prove_and_add};
//! use k1::{Env, Node::*};
//! let mut env = Env::default();
//! let laws = NatPrelude::install(&mut env).unwrap();
//! let x = Var(0).expr();
//! let goal = Const(laws.lt, vec![]).expr().apps([x.clone(), Succ(x).expr()]);
//! prove_and_add(&laws, &mut env, &[Nat.expr()], &goal, 1_000_000).unwrap();
//! ```
use k1::{Decl, Draft, Env, Expr, LevelExpr, Node::*};
use k1_nat::{Aux, Within};
pub mod arena;
pub mod cutsat;
mod dag;
pub mod int;
mod int_cases;
mod lower;
mod replay;
mod solver;

use OmegaError::*;
pub use arena::{TermArena, TermView};
pub use cutsat::cutsat;
pub use int_cases::prove_i_le;
pub use k1_nat::{NatArithIds, NatPrelude, nat_sub};
use k1::hash::HashMap;
use std::collections::BTreeMap;

// k1 computes closed Nat operations by successor reduction.
const COUNTED: u64 = 1_000_000;

fn literal(k: i128) -> Result<Expr> { literal_to(k, COUNTED) }
fn literal_to(k: i128, most: u64) -> Result<Expr> {
    let k = u128::try_from(k).map_err(|_| Overflow)?;
    Ok(match u64::try_from(k) {
        Ok(k) if k <= most => NatLit(k),
        Err(_) if most == u64::MAX => NatBig(vec![k as u64, (k >> 64) as u64]),
        _ => return Err(Fuel),
    }.expr())
}
fn n() -> Expr { Nat.expr() }
fn z() -> Expr { Zero.expr() }
fn s(x: Expr) -> Expr { Succ(x).expr() }
fn v(i: u32) -> Expr { Var(i).expr() }
fn c(i: u32) -> Expr { Const(i, vec![]).expr() }
fn bot() -> Expr { Empty(LevelExpr::zero()).expr() }
fn eq(x: Expr, y: Expr) -> Expr { Id(n(), x, y).expr() }
#[cfg(test)]
use k1_nat::rec;
fn pi(a: Expr, b: Expr) -> Expr { Pi(a, b).expr() }
fn lam(a: Expr, b: Expr) -> Expr { Lam(a, b).expr() }
fn bind(ctx: &[Expr], body: Expr, f: fn(Expr, Expr) -> Expr) -> Expr {
    ctx.iter().rev().fold(body, |b, t| f(t.clone(), b))
}
fn split(t: &Expr) -> Option<(u32, &Expr, &Expr)> {
    if let App(h, b) = &**t
        && let App(g, a) = &**h
        && let Const(i, u) = &**g
        && u.is_empty()
    {
        Some((*i, a, b))
    } else {
        None
    }
}

#[inline]
fn number_in<A: TermArena>(a: &A, id: A::Id) -> Option<i128> {
    match a.view(id) {
        TermView::NatLit(k) => Some(k.into()),
        TermView::NatBig128(k) => i128::try_from(k).ok(),
        TermView::Zero => Some(0),
        _ => None,
    }
}

#[inline]
fn split_in<A: TermArena>(a: &A, id: A::Id) -> Option<(u32, A::Id, A::Id)> {
    if let TermView::App(h, b) = a.view(id)
        && let TermView::App(g, lhs) = a.view(h)
        && let TermView::Const0(i) = a.view(g)
    {
        Some((i, lhs, b))
    } else {
        None
    }
}

fn could_be_relation_in<A: TermArena>(a: &A, t: A::Id, le: u32, lt: u32) -> bool {
    match a.view(t) {
        TermView::Id(k, _, _) => matches!(a.view(k), TermView::Nat),
        TermView::Pi(d, e) => {
            matches!(a.view(e), TermView::Empty0)
                && (matches!(a.view(d), TermView::Id(k, _, _) if matches!(a.view(k), TermView::Nat))
                    || split_in(a, d).is_some_and(|(i, _, _)| i == le || i == lt))
        }
        TermView::Empty0 => true,
        TermView::Fst(_) | TermView::Snd(_) | TermView::ElimNat(..) => true,
        TermView::App(..) => {
            let mut h = t;
            while let TermView::App(f, _) = a.view(h) {
                h = f;
            }
            match a.view(h) {
                TermView::Const0(i) => i == le || i == lt,
                TermView::Lam(..) | TermView::Fst(_) | TermView::Snd(_) | TermView::ElimNat(..) => true,
                _ => false,
            }
        }
        _ => false,
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum OmegaError {
    Unsupported,
    Nonlinear,
    Overflow,
    Fuel,
    Kernel(k1::Error),
    /// A counterexample indexed by de Bruijn variable in the original context.
    /// None means no model is available in the caller’s original variables.
    Unproved(Option<BTreeMap<u32, i128>>),
}
impl From<k1::Error> for OmegaError {
    fn from(e: k1::Error) -> Self {
        match e {
            k1::Error::Fuel | k1::Error::Depth => Fuel,
            k1::Error::Overflow => Overflow,
            _ => Kernel(e),
        }
    }
}
pub type Result<T> = std::result::Result<T, OmegaError>;
// Shared by both directions of equality and every disequality branch.
const MAX_REFUTATIONS: usize = 256;

struct Work<'a, A: TermArena> {
    a: &'a mut A,
    largest: u64,
    l: &'a Within,
    raw_mul: Option<u32>,
    ctx: &'a [A::Id],
    // Truncated differences d = a - b, each after those inside it.
    diffs: Vec<(A::Id, A::Id, A::Id)>,
    local_nats: Vec<u32>,
    /// The normal forms of variables, which most sums need many times.
    variables: BTreeMap<u32, replay::Path<A::Id>>,
    /// DAG memo for `lower`.
    lowered: HashMap<A::Id, A::Id>,
    /// Cached `(motive, base, step)` of `nat_sub` inside `self.a`.
    nat_sub_tpl: Option<(A::Id, A::Id, A::Id)>,
    f: k1::Fuel,
    remaining: usize,
}

#[derive(Clone, Copy)]
struct Bound<Id: Copy> {
    a: Id,
    b: Id,
    p: Id,
}

enum Relation<Id: Copy> {
    Le(Id, Id),
    Eq(Id, Id),
    Ne(Id, Id),
    NotLe(Id, Id),
    NotLt(Id, Id),
    False,
}
use Relation::*;

impl<A: TermArena> Work<'_, A> {
    fn literal(&mut self, k: i128) -> Result<A::Id> {
        let k = u128::try_from(k).map_err(|_| Overflow)?;
        match u64::try_from(k) {
            Ok(k) if k <= self.largest => self.a.nat_lit(k),
            Err(_) if self.largest == u64::MAX => self.a.nat_big128(k),
            _ => Err(Fuel),
        }
    }

    #[inline]
    fn aux(&mut self, law: Aux) -> Result<A::Id> {
        let id = self.l.aux_id(law)?;
        self.a.const0(id)
    }

    fn relation(&mut self, t: A::Id) -> Result<Relation<A::Id>> {
        let t = self.lower(t, 0)?;
        match self.a.view(t) {
            TermView::Id(k, a, b) if matches!(self.a.view(k), TermView::Nat) => Ok(Eq(a, b)),
            TermView::Pi(d, e)
                if matches!(self.a.view(e), TermView::Empty0)
                    && let TermView::Id(k, a, b) = self.a.view(d)
                    && matches!(self.a.view(k), TermView::Nat) =>
            {
                Ok(Ne(a, b))
            }
            TermView::Pi(d, e) if matches!(self.a.view(e), TermView::Empty0) => {
                match split_in(self.a, d) {
                    Some((i, a, b)) if i == self.l.le => Ok(NotLe(a, b)),
                    Some((i, a, b)) if i == self.l.lt => Ok(NotLt(a, b)),
                    _ => Err(Unsupported),
                }
            }
            TermView::Empty0 => Ok(False),
            _ => match split_in(self.a, t) {
                Some((i, a, b)) if i == self.l.le => Ok(Le(a, b)),
                Some((i, a, b)) if i == self.l.lt => Ok(Le(self.a.succ(a)?, b)),
                _ => Err(Unsupported),
            },
        }
    }

    // Order is decidable, so a refuted bound is the opposite one.
    fn reversed(&mut self, a: A::Id, b: A::Id, p: A::Id) -> Result<Bound<A::Id>> {
        let sa = self.a.succ(a)?;
        let sb = self.a.succ(b)?;
        let le_c = self.a.const0(self.l.le)?;
        let nat = self.a.nat()?;
        let v0 = self.a.var(0)?;
        let v1 = self.a.var(1)?;
        let v2 = self.a.var(2)?;
        let sv1 = self.a.succ(v1)?;
        let sv0 = self.a.succ(v0)?;
        let le_s = self.a.apps(le_c, [sv1, sv0])?;
        let ctx = [nat, nat, le_s];
        let goal = self.a.apps(le_c, [v2, v1])?;
        let mut lowered = prove_within_in(self.a, self.l, None, &ctx, goal, 100_000, 8, self.largest)?;
        for &dom in ctx.iter().rev() {
            lowered = self.a.lam(dom, lowered)?;
        }
        let up_p = self.a.shift(p, 1, 0, &mut self.f)?;
        let up_a = self.a.shift(a, 1, 0, &mut self.f)?;
        let up_b = self.a.shift(b, 1, 0, &mut self.f)?;
        let applied = self.a.apps(lowered, [up_a, up_b, v0])?;
        let h = self.a.app(up_p, applied)?;
        let dom = self.a.apps(le_c, [sa, sb])?;
        let lam_h = self.a.lam(dom, h)?;
        let total = self.a.const0(self.l.total)?;
        let proof = self.a.apps(total, [a, sb, lam_h])?;
        Ok(Bound { a: sb, b: a, p: proof })
    }

    fn equality(&mut self, a: A::Id, b: A::Id, p: A::Id) -> Result<[Bound<A::Id>; 2]> {
        let sym = self.a.const0(self.l.sym)?;
        let of_eq = self.a.const0(self.l.of_eq)?;
        let q = self.a.apps(sym, [a, b, p])?;
        let p1 = self.a.apps(of_eq, [a, b, p])?;
        let p2 = self.a.apps(of_eq, [b, a, q])?;
        Ok([
            Bound { a, b, p: p1 },
            Bound { a: b, b: a, p: p2 },
        ])
    }

    fn under(&mut self, bs: &[Bound<A::Id>]) -> Result<Vec<Bound<A::Id>>> {
        let mut out = Vec::with_capacity(bs.len());
        for &b in bs {
            out.push(Bound {
                a: self.a.shift(b.a, 1, 0, &mut self.f)?,
                b: self.a.shift(b.b, 1, 0, &mut self.f)?,
                p: self.a.shift(b.p, 1, 0, &mut self.f)?,
            });
        }
        Ok(out)
    }

    // Refute b < a to establish a <= b constructively. A disequality
    // hypothesis closes a branch when both strict alternatives are impossible.
    fn le(&mut self, bs: &[Bound<A::Id>], ne: &[Bound<A::Id>], a: A::Id, b: A::Id, depth: u32) -> Result<A::Id> {
        let mut next = self.under(bs)?;
        let rest = self.under(ne)?;
        let sb_up = self.a.shift(b, 1, 0, &mut self.f)?;
        let sa_up = self.a.succ(sb_up)?;
        let a_up = self.a.shift(a, 1, 0, &mut self.f)?;
        let v0 = self.a.var(0)?;
        next.push(Bound { a: sa_up, b: a_up, p: v0 });
        let p = self.refute(&next, &rest, depth + 1)?;
        let sb = self.a.succ(b)?;
        let le_c = self.a.const0(self.l.le)?;
        let dom = self.a.apps(le_c, [sb, a])?;
        let lam_p = self.a.lam(dom, p)?;
        let total = self.a.const0(self.l.total)?;
        self.a.apps(total, [b, a, lam_p])
    }

    fn equal(&mut self, bs: &[Bound<A::Id>], ne: &[Bound<A::Id>], a: A::Id, b: A::Id, depth: u32) -> Result<A::Id> {
        let ab = self.le(bs, ne, a, b, depth)?;
        let ba = self.le(bs, ne, b, a, depth)?;
        let antisymm = self.a.const0(self.l.antisymm)?;
        self.a.apps(antisymm, [a, b, ab, ba])
    }

    fn refute(&mut self, bs: &[Bound<A::Id>], ne: &[Bound<A::Id>], depth: u32) -> Result<A::Id> {
        if depth > 24 {
            return Err(Fuel);
        }
        self.remaining = self.remaining.checked_sub(1).ok_or(Fuel)?;
        if let Some((d, a, b)) = self.diffs.pop() {
            let term = self.a.shift(d, depth, 0, &mut self.f)?;
            let x = self.a.shift(a, depth, 0, &mut self.f)?;
            let y = self.a.shift(b, depth, 0, &mut self.f)?;
            let result = self.cases(bs, ne, depth, term, x, y);
            self.diffs.push((d, a, b));
            return result;
        }
        // Try the linear solver, including its integer retries, before
        // committing to either strict alternative. Only a concrete model
        // establishes satisfiability. Preserve an unresolved integer gap.
        match (self.solve(bs, depth), ne.split_first()) {
            (Err(Unproved(Some(_))), Some((h, rest))) => {
                let eq_proof = self.equal(bs, rest, h.a, h.b, depth)?;
                self.a.app(h.p, eq_proof)
            }
            (result, _) => result,
        }
    }
}

/// Check the installed block against the destination before search, then
/// submit the proof and return its ID. Missing or substituted entries
/// (including same-type axioms) return [OmegaError::Kernel]. Search
/// and kernel checking each receive the specified fuel allowance.
pub fn prove_and_add(
    laws: &NatPrelude,
    env: &mut Env,
    ctx: &[Expr],
    goal: &Expr,
    fuel: u64,
) -> Result<u32> {
    laws.verify(env)?;
    let decl = prove(laws, ctx, goal, fuel)?;
    Ok(env.add(&decl, fuel)?.start)
}

/// Produce a closed definition over an outermost-first telescope of Nat
/// variables and arithmetic hypotheses using the immutable installed IDs.
/// This method has no destination environment. Submit the result to [Env::add]
/// only where the block was installed or replayed at the same IDs. Use
/// [prove_and_add] to check the destination automatically.
pub fn prove(laws: &NatPrelude, ctx: &[Expr], goal: &Expr, fuel: u64) -> Result<Decl> {
    prove_with_limit(laws, ctx, goal, fuel, MAX_REFUTATIONS, COUNTED)
}

/// Like [prove], with constants of any size, for a kernel that
/// doesn't count up to them.
pub fn prove_large(laws: &NatPrelude, ctx: &[Expr], goal: &Expr, fuel: u64) -> Result<Decl> {
    prove_with_limit(laws, ctx, goal, fuel, MAX_REFUTATIONS, u64::MAX)
}

/// Prove `goal` under outermost-first telescope `ctx` directly inside an
/// arena implementing [`TermArena`], returning the open proof body under `ctx`
/// without allocating intermediate `k1::Expr` trees.
pub fn prove_in<A: TermArena>(
    arena: &mut A,
    laws: &NatPrelude,
    ctx: &[A::Id],
    goal: A::Id,
    fuel: u64,
) -> Result<A::Id> {
    prove_with_limit_in(arena, laws, ctx, goal, fuel, MAX_REFUTATIONS, COUNTED)
}

/// Like [`prove_in`], allowing arbitrary 128-bit constants.
pub fn prove_large_in<A: TermArena>(
    arena: &mut A,
    laws: &NatPrelude,
    ctx: &[A::Id],
    goal: A::Id,
    fuel: u64,
) -> Result<A::Id> {
    prove_with_limit_in(arena, laws, ctx, goal, fuel, MAX_REFUTATIONS, u64::MAX)
}

fn prove_with_limit(
    laws: &NatPrelude,
    ctx: &[Expr],
    goal: &Expr,
    fuel: u64,
    remaining: usize,
    largest: u64,
) -> Result<Decl> {
    let mut flat = arena::FlatArena::new();
    let mut memo = HashMap::default();
    let mut ctx_ids = Vec::with_capacity(ctx.len());
    for t in ctx {
        ctx_ids.push(flat.import(t, &mut memo)?);
    }
    let goal_id = flat.import(goal, &mut memo)?;
    let body_id = prove_with_limit_in(&mut flat, laws, &ctx_ids, goal_id, fuel, remaining, largest)?;
    let body = flat.export(body_id);
    Ok(Decl::Def {
        univ_params: 0,
        ty: bind(ctx, goal.clone(), pi),
        body: bind(ctx, body, lam),
        reducible: false,
    })
}

fn prove_with_limit_in<A: TermArena>(
    arena: &mut A,
    laws: &NatPrelude,
    ctx: &[A::Id],
    goal: A::Id,
    fuel: u64,
    remaining: usize,
    largest: u64,
) -> Result<A::Id> {
    let within = laws.within();
    let raw_mul = (laws.mul != within.mul).then_some(laws.mul);
    let mut body = prove_within_in(arena, within, raw_mul, ctx, goal, fuel, remaining, largest)?;
    let n = ctx.len();
    // Carry over what the proof uses, so that it mentions nothing else.
    let mut used = vec![false; n];
    arena.mentions(body, &mut used);
    let mul_in = arena.const0(within.mul)?;
    let mut sealed_ctx: Vec<Option<A::Id>> = vec![None; n];
    let mut over = Vec::new();
    if raw_mul.is_some() {
        for j in 0..n {
            if used[n - 1 - j] {
                let s = arena.replace_const(ctx[j], laws.mul, mul_in)?;
                if !arena.term_eq(s, ctx[j]) {
                    sealed_ctx[j] = Some(s);
                    over.push(j);
                }
            }
        }
    }
    let claim = if raw_mul.is_some() {
        arena.replace_const(goal, laws.mul, mul_in)?
    } else {
        goal
    };
    if !over.is_empty() || !arena.term_eq(claim, goal) {
        let mut f = k1::Fuel::new(fuel.min(10_000_000));
        let mut at = Vec::with_capacity(n);
        for j in 0..n {
            at.push(arena.var((over.len() + n - 1 - j) as u32)?);
        }
        for (l, &j) in over.iter().enumerate() {
            at[j] = arena.var((over.len() - 1 - l) as u32)?;
        }
        let mut proof = arena.replace(body, &at, 0, &mut f)?;
        let mut ty = arena.shift(goal, over.len() as u32, 0, &mut f)?;
        for (l, &j) in over.iter().enumerate().rev() {
            let inside_j = sealed_ctx[j].expect("sealed");
            let by = (n - j + l) as u32;
            let ty_dom = arena.shift(ctx[j], by, 0, &mut f)?;
            let pr_dom = arena.shift(inside_j, by, 0, &mut f)?;
            ty = arena.pi(ty_dom, ty)?;
            proof = arena.lam(pr_dom, proof)?;
        }
        let ty_up = arena.shift(ty, 2, 0, &mut f)?;
        let nat = arena.nat()?;
        let nn = arena.pi(nat, nat)?;
        let op = arena.pi(nat, nn)?;
        let family = arena.abstract_const_under_j(ty_up, laws.mul)?;
        let v0 = arena.var(0)?;
        let eq_op = arena.id_ty(op, mul_in, v0)?;
        let inner_lam = arena.lam(eq_op, family)?;
        let motive = arena.lam(op, inner_lam)?;
        let path = arena.const0(within.path_id())?;
        let carried = arena.j(motive, proof, path)?;
        let mut given = Vec::with_capacity(over.len());
        for &j in &over {
            given.push(arena.var((n - 1 - j) as u32)?);
        }
        body = arena.apps(carried, given)?;
    }
    Ok(body)
}

#[allow(clippy::too_many_arguments)]
fn prove_within_in<A: TermArena>(
    arena: &mut A,
    within: &Within,
    raw_mul: Option<u32>,
    ctx: &[A::Id],
    goal: A::Id,
    fuel: u64,
    remaining: usize,
    largest: u64,
) -> Result<A::Id> {
    let mut w = Work {
        a: arena,
        l: within,
        raw_mul,
        largest,
        remaining,
        ctx,
        diffs: vec![],
        local_nats: vec![],
        variables: BTreeMap::new(),
        lowered: HashMap::default(),
        nat_sub_tpl: None,
        f: k1::Fuel::new(fuel.min(10_000_000)),
    };
    if ctx.len() > if largest == COUNTED { 128 } else { 512 } {
        return Err(Fuel);
    }
    w.f.charge(ctx.len() + 1)?;
    if !could_be_relation_in(w.a, goal, within.le, within.lt) {
        return Err(Unsupported);
    }
    let target = w.relation(goal)?;
    let mut bs = Vec::new();
    let mut ne = Vec::new();
    for (i, &t) in ctx.iter().rev().enumerate() {
        if matches!(w.a.view(t), TermView::Nat) {
            continue;
        }
        w.f.tick()?;
        if !could_be_relation_in(w.a, t, within.le, within.lt) {
            return Err(Unsupported);
        }
        let p = w.a.var(i as u32)?;
        let shifted = w.a.shift(t, (i + 1) as u32, 0, &mut w.f)?;
        match w.relation(shifted)? {
            Le(a, b) => bs.push(Bound { a, b, p }),
            Eq(a, b) => bs.extend(w.equality(a, b, p)?),
            Ne(a, b) => ne.push(Bound { a, b, p }),
            NotLe(a, b) => bs.push(w.reversed(a, b, p)?),
            NotLt(a, b) => {
                let total = w.a.const0(w.l.total)?;
                let p = w.a.apps(total, [a, b, p])?;
                bs.push(Bound { a: b, b: a, p });
            }
            False => return Err(Unsupported),
        }
    }
    w.lowered.clear();
    let proof = match target {
        Le(a, b) => w.le(&bs, &ne, a, b, 0)?,
        Eq(a, b) => w.equal(&bs, &ne, a, b, 0)?,
        Ne(a, b) => {
            let mut next = w.under(&bs)?;
            let rest = w.under(&ne)?;
            let x = w.a.shift(a, 1, 0, &mut w.f)?;
            let y = w.a.shift(b, 1, 0, &mut w.f)?;
            let v0 = w.a.var(0)?;
            next.extend(w.equality(x, y, v0)?);
            let dom = w.a.eq_nat(a, b)?;
            let body = w.refute(&next, &rest, 1)?;
            w.a.lam(dom, body)?
        }
        r @ (NotLe(..) | NotLt(..)) => {
            let (i, a, b, low) = match r {
                NotLe(a, b) => (w.l.le, a, b, a),
                NotLt(a, b) => (w.l.lt, a, b, w.a.succ(a)?),
                _ => unreachable!(),
            };
            let mut next = w.under(&bs)?;
            let rest = w.under(&ne)?;
            let low_up = w.a.shift(low, 1, 0, &mut w.f)?;
            let b_up = w.a.shift(b, 1, 0, &mut w.f)?;
            let v0 = w.a.var(0)?;
            next.push(Bound { a: low_up, b: b_up, p: v0 });
            let ci = w.a.const0(i)?;
            let dom = w.a.apps(ci, [a, b])?;
            let body = w.refute(&next, &rest, 1)?;
            w.a.lam(dom, body)?
        }
        False => w.refute(&bs, &ne, 0)?,
    };
    Ok(proof)
}

#[cfg(test)]
mod tests;
