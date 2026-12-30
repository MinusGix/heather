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
use k1_nat::{Aux, Within, rec};
pub mod cutsat;
mod dag;
pub mod int;
mod int_cases;
mod lower;
mod replay;
mod solver;

use OmegaError::*;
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
/// The value of a literal.
fn number(t: &Expr) -> Option<i128> {
    match &**t {
        NatLit(k) => Some((*k).into()),
        NatBig(k) if let [low, high] = k[..] => i128::try_from(u128::from(high) << 64 | u128::from(low)).ok(),
        Zero => Some(0),
        _ => None,
    }
}
fn n() -> Expr {
    Nat.expr()
}
fn z() -> Expr {
    Zero.expr()
}
fn s(x: Expr) -> Expr {
    Succ(x).expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn bot() -> Expr {
    Empty(LevelExpr::zero()).expr()
}
fn eq(x: Expr, y: Expr) -> Expr {
    Id(n(), x, y).expr()
}
fn refl(x: Expr) -> Expr {
    Refl(n(), x).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn bind(ctx: &[Expr], body: Expr, f: fn(Expr, Expr) -> Expr) -> Expr {
    ctx.iter().rev().fold(body, |b, t| f(t.clone(), b))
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
type Result<T> = std::result::Result<T, OmegaError>;
// Shared by both directions of equality and every disequality branch.
const MAX_REFUTATIONS: usize = 256;
struct Work<'a> {
    largest: u64,
    l: &'a Within,
    raw_mul: Option<u32>,
    ctx: &'a [Expr],
    // Truncated differences d = a - b, each after those inside it.
    diffs: Vec<(Expr, Expr, Expr)>,
    local_nats: Vec<u32>,
    /// The normal forms of variables, which most sums need many times.
    variables: BTreeMap<u32, replay::Path>,
    /// DAG memo for `lower`, pinning keys alongside values to prevent address reuse.
    lowered: HashMap<usize, (Expr, Expr)>,
    f: k1::Fuel,
    remaining: usize,
}
#[derive(Clone)]
struct Bound {
    a: Expr,
    b: Expr,
    p: Expr,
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
fn could_be_relation(t: &Expr, le: u32, lt: u32) -> bool {
    match &**t {
        Id(k, _, _) => matches!(**k, Nat),
        Pi(d, e) => {
            *e == bot()
                && (matches!(&**d, Id(k, _, _) if matches!(**k, Nat))
                    || split(d).is_some_and(|(i, _, _)| i == le || i == lt))
        }
        Empty(_) => *t == bot(),
        Fst(_) | Snd(_) | ElimNat(..) => true,
        App(..) => {
            let mut h = t;
            while let App(f, _) = &**h {
                h = f;
            }
            match &**h {
                Const(i, u) => u.is_empty() && (*i == le || *i == lt),
                Lam(..) | Fst(_) | Snd(_) | ElimNat(..) => true,
                _ => false,
            }
        }
        _ => false,
    }
}
enum Relation {
    Le(Expr, Expr),
    Eq(Expr, Expr),
    Ne(Expr, Expr),
    NotLe(Expr, Expr),
    NotLt(Expr, Expr),
    False,
}
use Relation::*;

impl Work<'_> {
    fn literal(&self, k: i128) -> Result<Expr> { literal_to(k, self.largest) }

    fn relation(&mut self, t: &Expr) -> Result<Relation> {
        let reduced = self.lower(t, 0)?;
        let t = &reduced;
        match &**t {
            Id(k, a, b) if matches!(**k, Nat) => Ok(Eq(a.clone(), b.clone())),
            Pi(d, e)
                if *e == bot()
                    && let Id(k, a, b) = &**d
                    && matches!(**k, Nat) =>
            {
                Ok(Ne(a.clone(), b.clone()))
            }
            Pi(d, e) if *e == bot() => match split(d) {
                Some((i, a, b)) if i == self.l.le => Ok(NotLe(a.clone(), b.clone())),
                Some((i, a, b)) if i == self.l.lt => Ok(NotLt(a.clone(), b.clone())),
                _ => Err(Unsupported),
            },
            _ if *t == bot() => Ok(False),
            _ => match split(t) {
                Some((i, a, b)) if i == self.l.le => Ok(Le(a.clone(), b.clone())),
                Some((i, a, b)) if i == self.l.lt => Ok(Le(s(a.clone()), b.clone())),
                _ => Err(Unsupported),
            },
        }
    }
    // Order is decidable, so a refuted bound is the opposite one.
    fn reversed(&mut self, a: Expr, b: Expr, p: Expr) -> Result<Bound> {
        let (sa, sb) = (s(a.clone()), s(b.clone()));
        let le = |x, y| c(self.l.le).apps([x, y]);
        // x, y, S x <= S y
        let ctx = [n(), n(), le(s(v(1)), s(v(0)))];
        let lowered = prove_within(self.l, None, &ctx, &le(v(2), v(1)), 100_000, 8, self.largest)?;
        let Decl::Def { body: lowered, .. } = lowered else { unreachable!() };
        let mut up = |t: &Expr| dag::shift(&mut self.f, t, 1, 0);
        let h = up(&p)?.app(lowered.apps([up(&a)?, up(&b)?, v(0)]));
        let p = c(self.l.total).apps([a.clone(), sb.clone(), lam(le(sa, sb.clone()), h)]);
        Ok(Bound { a: sb, b: a, p })
    }
    fn equality(&self, a: Expr, b: Expr, p: Expr) -> [Bound; 2] {
        let q = c(self.l.sym).apps([a.clone(), b.clone(), p.clone()]);
        [
            Bound {
                a: a.clone(),
                b: b.clone(),
                p: c(self.l.of_eq).apps([a.clone(), b.clone(), p]),
            },
            Bound {
                a: b.clone(),
                b: a.clone(),
                p: c(self.l.of_eq).apps([b, a, q]),
            },
        ]
    }
    fn under(&mut self, bs: &[Bound]) -> Result<Vec<Bound>> {
        bs.iter()
            .map(|b| {
                Ok(Bound {
                    a: dag::shift(&mut self.f, &b.a, 1, 0)?,
                    b: dag::shift(&mut self.f, &b.b, 1, 0)?,
                    p: dag::shift(&mut self.f, &b.p, 1, 0)?,
                })
            })
            .collect()
    }
    // Refute b < a to establish a <= b constructively. A disequality
    // hypothesis closes a branch when both strict alternatives are impossible.
    fn le(&mut self, bs: &[Bound], ne: &[Bound], a: &Expr, b: &Expr, depth: u32) -> Result<Expr> {
        let mut next = self.under(bs)?;
        let rest = self.under(ne)?;
        next.push(Bound {
            a: s(dag::shift(&mut self.f, b, 1, 0)?),
            b: dag::shift(&mut self.f, a, 1, 0)?,
            p: v(0),
        });
        let p = self.refute(&next, &rest, depth + 1)?;
        Ok(c(self.l.total).apps([
            b.clone(),
            a.clone(),
            lam(c(self.l.le).apps([s(b.clone()), a.clone()]), p),
        ]))
    }
    fn equal(
        &mut self,
        bs: &[Bound],
        ne: &[Bound],
        a: &Expr,
        b: &Expr,
        depth: u32,
    ) -> Result<Expr> {
        Ok(c(self.l.antisymm).apps([
            a.clone(),
            b.clone(),
            self.le(bs, ne, a, b, depth)?,
            self.le(bs, ne, b, a, depth)?,
        ]))
    }
    fn refute(&mut self, bs: &[Bound], ne: &[Bound], depth: u32) -> Result<Expr> {
        if depth > 24 {
            return Err(Fuel);
        }
        self.remaining = self.remaining.checked_sub(1).ok_or(Fuel)?;
        if let Some((d, a, b)) = self.diffs.pop() {
            let mut shift = |t: &Expr| dag::shift(&mut self.f, t, depth as usize, 0);
            let (term, x, y) = (shift(&d)?, shift(&a)?, shift(&b)?);
            let result = self.cases(bs, ne, depth, &term, &x, &y);
            self.diffs.push((d, a, b));
            return result;
        }
        // Try the linear solver, including its integer retries, before
        // committing to either strict alternative. Only a concrete model
        // establishes satisfiability. Preserve an unresolved integer gap.
        match (self.solve(bs, depth), ne.split_first()) {
            (Err(Unproved(Some(_))), Some((h, rest))) => {
                Ok(h.p.app(self.equal(bs, rest, &h.a, &h.b, depth)?))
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

fn prove_with_limit(
    laws: &NatPrelude,
    ctx: &[Expr],
    goal: &Expr,
    fuel: u64,
    remaining: usize,
    largest: u64,
) -> Result<Decl> {
    let within = laws.within();
    let raw_mul = (laws.mul != within.mul).then_some(laws.mul);
    let Decl::Def { mut body, .. } =
        prove_within(within, raw_mul, ctx, goal, fuel, remaining, largest)?
    else {
        unreachable!()
    };
    let n = ctx.len();
    for _ in 0..n {
        let Lam(_, under) = &*body else { unreachable!() };
        body = under.clone();
    }
    // Carry over what the proof uses, so that it mentions nothing else.
    let mut used = vec![false; n];
    dag::mentions(&body, 0, &mut used);
    let mut seal_memo = HashMap::default();
    let mul_in = c(within.mul);
    let mut sealed_ctx: Vec<Option<Expr>> = vec![None; n];
    let mut over = Vec::new();
    if raw_mul.is_some() {
        for j in 0..n {
            if used[n - 1 - j] {
                let s = dag::replace_const(&ctx[j], laws.mul, &mul_in, &mut seal_memo);
                if !dag::ptr_eq(&s, &ctx[j]) {
                    sealed_ctx[j] = Some(s);
                    over.push(j);
                }
            }
        }
    }
    let claim = if raw_mul.is_some() {
        dag::replace_const(goal, laws.mul, &mul_in, &mut seal_memo)
    } else {
        goal.clone()
    };
    if !over.is_empty() || !dag::ptr_eq(&claim, goal) {
        let mut f = k1::Fuel::new(fuel.min(10_000_000));
        let mut at: Vec<_> = (0..n).map(|j| v((over.len() + n - 1 - j) as u32)).collect();
        for (l, &j) in over.iter().enumerate() { at[j] = v((over.len() - 1 - l) as u32) }
        let mut proof = dag::replace(&mut f, &body, &at, 0, 0)?;
        let mut ty = dag::shift(&mut f, goal, over.len(), 0)?;
        for (l, &j) in over.iter().enumerate().rev() {
            let inside_j = sealed_ctx[j].as_ref().expect("sealed");
            ty = pi(dag::shift(&mut f, &ctx[j], n - j + l, 0)?, ty);
            proof = lam(dag::shift(&mut f, inside_j, n - j + l, 0)?, proof);
        }
        let given = over.iter().map(|&j| v((n - 1 - j) as u32));
        body = within.carried(&dag::shift(&mut f, &ty, 2, 0)?, laws.mul, proof)?.apps(given);
    }
    Ok(Decl::Def { univ_params: 0, ty: bind(ctx, goal.clone(), pi), body: bind(ctx, body, lam), reducible: false })
}

fn prove_within(
    within: &Within,
    raw_mul: Option<u32>,
    ctx: &[Expr],
    goal: &Expr,
    fuel: u64,
    remaining: usize,
    largest: u64,
) -> Result<Decl> {
    let mut w = Work {
        l: within,
        raw_mul,
        largest,
        remaining,
        ctx,
        diffs: vec![],
        local_nats: vec![],
        variables: BTreeMap::new(),
        lowered: HashMap::default(),
        f: k1::Fuel::new(fuel.min(10_000_000)),
    };
    if ctx.len() > if largest == COUNTED { 128 } else { 512 } {
        return Err(Fuel);
    }
    w.f.charge(ctx.len() + 1)?;
    if !could_be_relation(goal, within.le, within.lt) {
        return Err(Unsupported);
    }
    let target = w.relation(goal)?;
    let mut bs = Vec::new();
    let mut ne = Vec::new();
    for (i, t) in ctx.iter().rev().enumerate() {
        if matches!(**t, Nat) {
            continue;
        }
        w.f.tick()?;
        if !could_be_relation(t, within.le, within.lt) {
            return Err(Unsupported);
        }
        let p = v(i as u32);
        let shifted = dag::shift(&mut w.f, t, i + 1, 0)?;
        match w.relation(&shifted)? {
            Le(a, b) => bs.push(Bound { a, b, p }),
            Eq(a, b) => bs.extend(w.equality(a, b, p)),
            Ne(a, b) => ne.push(Bound { a, b, p }),
            NotLe(a, b) => bs.push(w.reversed(a, b, p)?),
            NotLt(a, b) => {
                let p = c(w.l.total).apps([a.clone(), b.clone(), p]);
                bs.push(Bound { a: b, b: a, p });
            }
            False => return Err(Unsupported),
        }
    }
    w.lowered.clear();
    let proof = match target {
        Le(a, b) => w.le(&bs, &ne, &a, &b, 0)?,
        Eq(a, b) => w.equal(&bs, &ne, &a, &b, 0)?,
        Ne(a, b) => {
            let mut next = w.under(&bs)?;
            let rest = w.under(&ne)?;
            let x = dag::shift(&mut w.f, &a, 1, 0)?;
            let y = dag::shift(&mut w.f, &b, 1, 0)?;
            next.extend(w.equality(x, y, v(0)));
            lam(eq(a, b), w.refute(&next, &rest, 1)?)
        }
        r @ (NotLe(..) | NotLt(..)) => {
            let (i, a, b, low) = match r {
                NotLe(a, b) => (w.l.le, a.clone(), b, a),
                NotLt(a, b) => (w.l.lt, a.clone(), b, s(a)),
                _ => unreachable!(),
            };
            let mut next = w.under(&bs)?;
            let rest = w.under(&ne)?;
            next.push(Bound {
                a: dag::shift(&mut w.f, &low, 1, 0)?,
                b: dag::shift(&mut w.f, &b, 1, 0)?,
                p: v(0),
            });
            lam(c(i).apps([a, b]), w.refute(&next, &rest, 1)?)
        }
        False => w.refute(&bs, &ne, 0)?,
    };
    Ok(Decl::Def {
        univ_params: 0,
        ty: bind(ctx, goal.clone(), pi),
        body: bind(ctx, proof, lam),
        reducible: false,
    })
}
#[cfg(test)]
mod tests;
