//! What `omega` knows about terms that aren't arithmetic, such as the number a
//! word holds. `register omega name;` adds a theorem. It says something linear
//! about a term, and is used wherever that term is:
//!
//! ```text
//! theorem BitVec::below(n: Nat, x: BitVec(n)): to_nat(x) < 2 ^ n
//! ```
//!
//! A theorem can also restate an assumption, or replace a goal:
//!
//! ```text
//! theorem BitVec::differ(n: Nat, x, y: BitVec(n), h: x != y): to_nat(x) != to_nat(y)
//! theorem BitVec::same(n: Nat, x, y: BitVec(n), h: to_nat(x) == to_nat(y)): x == y
//! ```
//!
//! Every other term becomes an unknown number. The terms are replaced before
//! the search, so its proof is about numbers alone.
use super::*;
use heather_k1_nat::{NatPrelude, nat_sub};
use super::super::omega::{NAMES, known_field, unfolded};

/// A larger literal is an unknown number too. The search multiplies literals
/// out, and only the order of large ones matters.
const LARGE: u64 = 100_000;
/// How many cases to look at before giving up.
const CASES: usize = 512;
/// Steps for reducing a term to arithmetic. Most terms that take more aren't.
pub(crate) const SHORT: u64 = 50_000;
const ROUNDS: usize = 256;
/// How many steps to follow `register omega` assumption rules and connectives.
const READ_DEPTH: usize = 64;
/// Largest `NatLit(k)` that tactic WHNF may peel one-by-one for unrecognized `ElimNat` steps.
const UNARY_NAT_LIT_CAP: u64 = 32;
/// Maximum total unary `ElimNat` steps in a single tactic WHNF call before stopping.
const UNARY_NAT_BUDGET: u32 = 64;
/// Unknown `i` is `Const(FIRST - i)` while the problem is read.
const FIRST: u32 = u32::MAX;
/// Stands for the proof of a case while the case is read.
const CASE: u32 = FIRST - (1 << 21);

/// Literal `i` whose value a theorem gives is `Const(VALUE - i)` until the
/// proof is done.
const VALUE: u32 = FIRST - (1 << 22);

thread_local! {
    /// Count of tactic `ElimNat` unary-guard stops in the current declaration, and largest literal seen.
    static TACTIC_UNARY_TRIPS: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

pub(crate) fn take_tactic_unary_trips() -> (u64, u64) {
    TACTIC_UNARY_TRIPS.with(|c| c.replace((0, 0)))
}

fn note_tactic_unary_trip(lit: u64) {
    TACTIC_UNARY_TRIPS.with(|c| {
        let (n, max) = c.get();
        c.set((n.saturating_add(1), max.max(lit)));
    });
}

fn unary_warn_config() -> (u64, bool) {
    static CONFIG: std::sync::OnceLock<(u64, bool)> = std::sync::OnceLock::new();
    *CONFIG.get_or_init(|| match std::env::var("HEATHER_WARN_UNARY") {
        Ok(s) => match s.parse::<u64>() {
            Ok(v) => (v, true),
            Err(_) => (10_000, false),
        },
        Err(_) => (10_000, false),
    })
}

fn unary_deny() -> bool {
    static DENY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *DENY.get_or_init(|| {
        std::env::var("HEATHER_DENY_UNARY")
            .ok()
            .is_some_and(|s| matches!(s.as_str(), "1" | "true" | "yes"))
    })
}

/// Emit a visible diagnostic (and optional error under `HEATHER_DENY_UNARY=1`) when a
/// declaration performs heavy unary `ElimNat` reduction in the kernel or trips the tactic guard.
pub(crate) fn check_unary_nat_budget(
    decl: &str,
    kernel_steps: u64,
    kernel_max_lit: u64,
    tactic_trips: (u64, u64),
    module_warn: bool,
) -> Result<()> {
    let (thresh, explicit) = unary_warn_config();
    let deny = unary_deny();
    if kernel_steps >= 10_000 || tactic_trips.0 > 0 {
        let _phase = trace::phase_of("unary nat", decl);
    }
    if !(module_warn || explicit || deny) {
        return Ok(());
    }
    check_unary_nat_budget_with(decl, kernel_steps, kernel_max_lit, tactic_trips, thresh, deny)
}

fn check_unary_nat_budget_with(
    decl: &str,
    kernel_steps: u64,
    kernel_max_lit: u64,
    tactic_trips: (u64, u64),
    thresh: u64,
    deny: bool,
) -> Result<()> {
    let kernel_hot = thresh > 0 && kernel_steps >= thresh;
    let tactic_hot = tactic_trips.0 > 0 && ((thresh > 0 && thresh <= 100) || deny);
    if kernel_hot || tactic_hot {
        let msg = if kernel_hot {
            format!(
                "unary Nat reduction in `{decl}`: {kernel_steps} kernel ElimNat steps (max literal {kernel_max_lit}); consider fast arithmetic or avoiding unary recursion on large Nat literals"
            )
        } else {
            format!(
                "tactic unary Nat guard tripped in `{decl}`: {} time(s) (max literal {})",
                tactic_trips.0, tactic_trips.1
            )
        };
        eprintln!("warning: {msg}");
        if deny {
            return Err(err(msg));
        }
    }
    Ok(())
}

/// What makes a theorem apply.
#[derive(Clone, Copy, PartialEq)]
enum Use { Term, Assumption, Goal }

#[derive(Clone)]
pub(in super::super) struct Rule {
    id: u32,
    kind: Use,
    params: usize,
    levels: usize,
    head: Option<u32>,
    /// Both under all parameters, except that an assumption is under those before it.
    trigger: E,
    claim: E,
}

/// The ids of what a claim is made of.
#[derive(Clone, Copy)]
struct Signature {
    add: u32, mul: u32, le: u32, lt: u32,
    or: Option<u32>, and: Option<u32>,
    bool_ty: Option<u32>, bool_false: Option<u32>, bool_true: Option<u32>,
    is_true: Option<u32>, bool_not: Option<u32>, bool_and: Option<u32>, bool_or: Option<u32>,
    also: Option<u32>, unless: Option<u32>,
}

/// How a `Bool` expression reflects into a proposition or smaller `Bool`s.
enum BitShape {
    Literal(bool),
    Decided(E, E, L),
    Not(E),
    And(E, E),
    Or(E, E),
    Also(E, E),
    Unless(E, E),
}

/// Visit immediate child subterms of `e` with their binder-depth increment (`1` only for `Pi`/`Lam`/`Sigma` bodies).
pub(crate) fn for_children(e: &E, mut f: impl FnMut(&E, u32)) {
    match &**e {
        Pi(a, b) | Lam(a, b) | Sigma(a, b) => { f(a, 0); f(b, 1); }
        App(a, b) | Refl(a, b) | SRefl(a, b) | MkSquash(a, b) | ElimEmpty(a, b) | ElimSEmpty(a, b) => { f(a, 0); f(b, 0); }
        Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) => { f(a, 0); f(b, 0); f(c, 0); }
        ElimNat(a, b, c, d) => { f(a, 0); f(b, 0); f(c, 0); f(d, 0); }
        Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => f(a, 0),
        Var(_) | Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat | Zero | NatLit(_) | NatBig(_) => {}
    }
}

/// Pointer-memoized universe level instantiation preserving `Arc` DAG sharing.
pub(crate) fn levels_dag(fuel: &mut k::Fuel, e: &E, args: &[L]) -> k::Result<E> {
    levels_dag_mode(fuel, e, args, false)
}

fn levels_dag_mode(fuel: &mut k::Fuel, e: &E, args: &[L], strip_proofs: bool) -> k::Result<E> {
    if args.is_empty() || !e.has_univ_params() { return Ok(e.clone()) }
    fn go(
        fuel: &mut k::Fuel,
        e: &E,
        args: &[L],
        strip_proofs: bool,
        memo: &mut heather_k1::hash::HashMap<*const k::Node, E>,
    ) -> k::Result<E> {
        if !e.has_univ_params() { return Ok(e.clone()) }
        let ptr = std::ptr::from_ref(&**e);
        if let Some(hit) = memo.get(&ptr) { return Ok(hit.clone()) }
        fuel.enter()?;
        let res = (|| -> k::Result<E> {
            fuel.tick()?;
            if strip_proofs && let MkSquash(ty, _) = &**e {
                let ty2 = go(fuel, ty, args, true, memo)?;
                return Ok(MkSquash(ty2, Zero.expr()).expr());
            }
            let mut changed = false;
            let mapped = e.map(
                &mut (&mut *fuel, &mut changed),
                |(f, ch), a, _| {
                    let r = go(f, a, args, strip_proofs, memo)?;
                    if !std::ptr::eq(&*r, &**a) { **ch = true; }
                    Ok(r)
                },
                |(f, ch), l| {
                    let r = l.subst_metered(args, f)?;
                    if &r != l { **ch = true; }
                    Ok(r)
                },
            )?;
            Ok(if changed { mapped.expr() } else { e.clone() })
        })();
        fuel.leave();
        let out = res?;
        memo.insert(ptr, out.clone());
        Ok(out)
    }
    go(fuel, e, args, strip_proofs, &mut Default::default())
}

/// Pointer-memoized shift/substitution preserving `Arc` DAG sharing.
pub(crate) fn replace_dag(fuel: &mut k::Fuel, e: &E, args: &[E], shift_up: usize, cut: usize) -> k::Result<E> {
    replace_dag_mode(fuel, e, args, shift_up, cut, false)
}

fn replace_dag_mode(
    fuel: &mut k::Fuel,
    e: &E,
    args: &[E],
    shift_up: usize,
    cut: usize,
    strip_proofs: bool,
) -> k::Result<E> {
    if args.is_empty() && shift_up == 0 { return Ok(e.clone()) }
    if e.loose_bvars() <= cut as u64 { return Ok(e.clone()) }
    #[allow(clippy::too_many_arguments)]
    fn go(
        fuel: &mut k::Fuel,
        e: &E,
        args: &[E],
        shift_up: usize,
        cut: usize,
        strip_proofs: bool,
        memo: &mut heather_k1::hash::HashMap<(*const k::Node, usize), E>,
        shifted_args: &mut heather_k1::hash::HashMap<(usize, usize), E>,
    ) -> k::Result<E> {
        if e.loose_bvars() <= cut as u64 { return Ok(e.clone()) }
        let key = (std::ptr::from_ref(&**e), cut);
        if let Some(hit) = memo.get(&key) { return Ok(hit.clone()) }
        fuel.enter()?;
        let res = (|| -> k::Result<E> {
            fuel.tick()?;
            if strip_proofs && let MkSquash(ty, _) = &**e {
                let ty2 = go(fuel, ty, args, shift_up, cut, true, memo, shifted_args)?;
                return Ok(MkSquash(ty2, Zero.expr()).expr());
            }
            if let Var(i) = **e {
                let i = i as usize;
                let j = i - cut;
                return if j < args.len() {
                    let idx = args.len() - 1 - j;
                    if cut == 0 {
                        Ok(args[idx].clone())
                    } else if let Some(hit) = shifted_args.get(&(idx, cut)) {
                        Ok(hit.clone())
                    } else {
                        let s = replace_dag_mode(fuel, &args[idx], &[], cut, 0, strip_proofs)?;
                        shifted_args.insert((idx, cut), s.clone());
                        Ok(s)
                    }
                } else {
                    Ok(Var((i - args.len() + shift_up).try_into().map_err(|_| k::Error::Overflow)?).expr())
                };
            }
            let mut changed = false;
            let mapped = e.map(
                fuel,
                |f, a, d| {
                    let r = go(f, a, args, shift_up, cut + d as usize, strip_proofs, memo, shifted_args)?;
                    if !std::ptr::eq(&*r, &**a) { changed = true; }
                    Ok(r)
                },
                |_, l| Ok(l.clone()),
            )?;
            Ok(if changed { mapped.expr() } else { e.clone() })
        })();
        fuel.leave();
        let out = res?;
        memo.insert(key, out.clone());
        Ok(out)
    }
    go(fuel, e, args, shift_up, cut, strip_proofs, &mut Default::default(), &mut Default::default())
}

pub(crate) fn shift_dag(fuel: &mut k::Fuel, e: &E, n: usize, cut: usize) -> k::Result<E> {
    if n == 0 { return Ok(e.clone()) }
    replace_dag(fuel, e, &[], n, cut)
}

pub(crate) fn sub_dag(fuel: &mut k::Fuel, e: &E, a: &E) -> k::Result<E> {
    replace_dag(fuel, e, std::slice::from_ref(a), 0, 0)
}

fn mentions_dag(t: &E, depth: u32) -> bool {
    fn go(t: &E, depth: u32, seen: &mut heather_k1::hash::HashSet<(*const k::Node, u32)>) -> bool {
        if t.loose_bvars() <= u64::from(depth) { return false }
        if let Var(i) = **t { return i == depth }
        if !seen.insert((std::ptr::from_ref(&**t), depth)) { return false }
        let mut found = false;
        for_children(t, |x, n| { if !found && go(x, depth + n, seen) { found = true } });
        found
    }
    go(t, depth, &mut Default::default())
}

/// A term with nothing in the place of each proof in bars (DAG-memoized).
fn without_proofs(t: &E) -> E {
    fn go(t: &E, memo: &mut heather_k1::hash::HashMap<*const k::Node, E>) -> E {
        if let MkSquash(..) = **t { return Zero.expr() }
        let ptr = std::ptr::from_ref(&**t);
        if let Some(hit) = memo.get(&ptr) { return hit.clone() }
        let out = t.map(&mut (), |_, x, _| Ok(go(x, memo)), |_, l| Ok(l.clone()))
            .map_or_else(|_| t.clone(), |t| t.expr());
        memo.insert(ptr, out.clone());
        out
    }
    go(t, &mut Default::default())
}

/// O(1) cached hash of an `Expr` (uses `k1::Expr`'s precomputed node hash).
fn expr_hash(e: &E) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = heather_k1::hash::Fixed::default();
    e.hash(&mut h);
    h.finish()
}

/// Pointer-pair memoized structural equality so shared `let` DAGs compare in O(|DAG|) instead of O(2^depth).
pub(crate) fn expr_eq_dag(a: &E, b: &E) -> bool {
    fn go(a: &E, b: &E, seen: &mut heather_k1::hash::HashSet<(*const k::Node, *const k::Node)>) -> bool {
        let (pa, pb) = (std::ptr::from_ref(&**a), std::ptr::from_ref(&**b));
        if pa == pb { return true }
        if expr_hash(a) != expr_hash(b) { return false }
        if !seen.insert((pa, pb)) { return true }
        match (&**a, &**b) {
            (Var(x), Var(y)) => x == y,
            (Const(x, lx), Const(y, ly)) => x == y && lx == ly,
            (Sort(x), Sort(y)) | (Unit(x), Unit(y)) | (Triv(x), Triv(y))
            | (Empty(x), Empty(y)) | (SEmpty(x), SEmpty(y)) => x == y,
            (Nat, Nat) | (Zero, Zero) => true,
            (NatLit(x), NatLit(y)) => x == y,
            (NatBig(x), NatBig(y)) => x == y,
            (Fst(x), Fst(y)) | (Snd(x), Snd(y)) | (Squash(x), Squash(y))
            | (UnsquashEmpty(x), UnsquashEmpty(y)) | (Succ(x), Succ(y)) => go(x, y, seen),
            (Pi(a1, a2), Pi(b1, b2)) | (Lam(a1, a2), Lam(b1, b2)) | (Sigma(a1, a2), Sigma(b1, b2))
            | (App(a1, a2), App(b1, b2)) | (Refl(a1, a2), Refl(b1, b2)) | (SRefl(a1, a2), SRefl(b1, b2))
            | (MkSquash(a1, a2), MkSquash(b1, b2)) | (ElimEmpty(a1, a2), ElimEmpty(b1, b2))
            | (ElimSEmpty(a1, a2), ElimSEmpty(b1, b2)) => go(a1, b1, seen) && go(a2, b2, seen),
            (Pair(a1, a2, a3), Pair(b1, b2, b3)) | (Id(a1, a2, a3), Id(b1, b2, b3))
            | (SEq(a1, a2, a3), SEq(b1, b2, b3)) | (J(a1, a2, a3), J(b1, b2, b3))
            | (ElimSquash(a1, a2, a3), ElimSquash(b1, b2, b3)) =>
                go(a1, b1, seen) && go(a2, b2, seen) && go(a3, b3, seen),
            (ElimNat(a1, a2, a3, a4), ElimNat(b1, b2, b3, b4)) =>
                go(a1, b1, seen) && go(a2, b2, seen) && go(a3, b3, seen) && go(a4, b4, seen),
            _ => false,
        }
    }
    go(a, b, &mut Default::default())
}

/// `Expr` wrapper with O(|DAG|) structural equality for hash maps.
#[derive(Clone)]
struct DagExpr(E);
impl PartialEq for DagExpr { fn eq(&self, other: &Self) -> bool { expr_eq_dag(&self.0, &other.0) } }
impl Eq for DagExpr {}
impl std::hash::Hash for DagExpr {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { self.0.hash(state) }
}

/// Strip proof payloads inside `MkSquash(ty, _)` while keeping `ty` (DAG-memoized).
/// Sound by K1's `Squash` proof irrelevance: any two well-typed inhabitants of `Squash(ty)` are equal.
fn strip_proofs_dag(t: &E) -> E {
    fn go(t: &E, memo: &mut heather_k1::hash::HashMap<*const k::Node, E>) -> E {
        let ptr = std::ptr::from_ref(&**t);
        if let Some(hit) = memo.get(&ptr) { return hit.clone() }
        let out = match &**t {
            MkSquash(ty, _) => MkSquash(go(ty, memo), Zero.expr()).expr(),
            Var(_) | Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat | Zero | NatLit(_) | NatBig(_) => t.clone(),
            _ => t.map(&mut (), |_, x, _| Ok(go(x, memo)), |_, l| Ok(l.clone()))
                .map_or_else(|_| t.clone(), |t| t.expr()),
        };
        memo.insert(ptr, out.clone());
        out
    }
    go(t, &mut Default::default())
}

/// Classify a closed constant as `Nat` predecessor (`1`), truncated subtraction (`2`), or neither (`0`),
/// caching the result in `pred_kind` and checking with DAG-safe `def_eq_dag`.
pub(crate) fn classify_pred(
    pred_kind: &mut heather_k1::hash::HashMap<u32, u8>,
    env: &dyn heather_k1_tactics::KernelEnv,
    f: &E,
) -> u8 {
    let Const(id, ls) = &**f else { return 0 };
    if !ls.is_empty() { return 0 }
    if let Some(&k) = pred_kind.get(id) { return k }
    let kind = match env.decl(*id) {
        Ok(entry) => match &entry.kind {
            k::Kind::Def(body) if matches!(&**body, Lam(_, b) if matches!(**b, ElimNat(..))) => {
                let sub = nat_sub(Var(0).expr(), NatLit(1).expr());
                let mut fuel = k::Fuel::new(10_000);
                let mut s = false;
                u8::from(def_eq_dag(env, f, &Lam(Nat.expr(), sub).expr(), &mut fuel, &mut s, true, None).unwrap_or(false))
            }
            k::Kind::Def(body) if matches!(&**body, Lam(_, b) if matches!(&**b, Lam(_, b) if matches!(&**b, App(f, _) if matches!(**f, ElimNat(..))))) => {
                let sub = nat_sub(Var(1).expr(), Var(0).expr());
                let mut fuel = k::Fuel::new(10_000);
                let mut s = false;
                if def_eq_dag(env, f, &Lam(Nat.expr(), Lam(Nat.expr(), sub).expr()).expr(), &mut fuel, &mut s, true, None).unwrap_or(false) { 2 } else { 0 }
            }
            _ => 0,
        },
        Err(_) => 0,
    };
    pred_kind.insert(*id, kind);
    kind
}

/// Whether `t` can reduce at weak-head position in `env`.
fn can_whnf(env: &dyn heather_k1_tactics::KernelEnv, t: &E) -> bool {
    let (head, args) = t.spine();
    match &**head {
        Lam(..) => !args.is_empty(),
        Const(id, _) => env.decl(*id).is_ok_and(|d| matches!(d.kind, k::Kind::Def(_) | k::Kind::Rec { .. } | k::Kind::StructProj { .. } | k::Kind::Proj { .. })),
        ElimNat(..) | Fst(_) | Snd(_) | J(..) | ElimEmpty(..) | ElimSEmpty(..) | ElimSquash(..) | UnsquashEmpty(_) => true,
        _ => false,
    }
}

/// Build `λ xs. builder (indices xs) (child xs)` for recursive inductive/coinductive fields,
/// matching `k1::Fuel::recursive` while preserving DAG sharing.
fn recursive_dag(
    fuel: &mut k::Fuel,
    tele: &[E],
    indices: &[E],
    actual: &[E],
    levels: &[L],
    builder: &E,
    child: &E,
) -> k::Result<E> {
    let n = tele.len();
    let mut domains = Vec::with_capacity(n);
    for (j, t) in tele.iter().enumerate() {
        let t = levels_dag(fuel, t, levels)?;
        domains.push(replace_dag(fuel, &t, actual, 0, j)?);
    }
    let mut body = shift_dag(fuel, builder, n, 0)?;
    for t in indices {
        let t = levels_dag(fuel, t, levels)?;
        body = body.app(replace_dag(fuel, &t, actual, 0, n)?);
    }
    let value = shift_dag(fuel, child, n, 0)?.apps((0..n).rev().map(var));
    let mut res = body.app(value);
    for d in domains.into_iter().rev() {
        res = Lam(d, res).expr();
    }
    Ok(res)
}

/// Pure beta + pair-projection weak-head reduction (zero delta unfolding, zero `ElimNat`).
/// Exposes rule heads wrapped in immediate lambdas such as `cong_fn(λ w => w.to_nat(), eq)`.
pub(crate) fn beta_only_dag(e: &E, fuel: &mut k::Fuel) -> k::Result<E> {
    let mut head = e.clone();
    let mut args: Vec<E> = Vec::new();
    let mut changed = false;
    loop {
        fuel.tick()?;
        match &*head {
            App(f, x) => {
                args.push(x.clone());
                head = f.clone();
            }
            Lam(_, _) if !args.is_empty() => {
                let mut inner = &head;
                let mut batch = Vec::new();
                while let Lam(_, b) = &**inner && let Some(arg) = args.pop() {
                    batch.push(arg);
                    inner = b;
                }
                head = replace_dag(fuel, inner, &batch, 0, 0)?;
                changed = true;
            }
            Fst(p) => {
                let p = beta_only_dag(p, fuel)?;
                if let Pair(_, a, _) = &*p {
                    head = a.clone();
                    changed = true;
                } else {
                    head = Fst(p).expr();
                    break;
                }
            }
            Snd(p) => {
                let p = beta_only_dag(p, fuel)?;
                if let Pair(_, _, b) = &*p {
                    head = b.clone();
                    changed = true;
                } else {
                    head = Snd(p).expr();
                    break;
                }
            }
            _ => break,
        }
    }
    Ok(if changed { head.apps(args.into_iter().rev()) } else { e.clone() })
}

/// Unchecked DAG-preserving weak-head reducer for already-typed tactic terms.
/// Avoids re-typechecking `domains` and `MkSquash` proofs on every reduction step,
/// and guards against accidental unary `ElimNat` countdowns on large `NatLit`s.
/// When `delta` is false, `Kind::Def` constants are left folded.
pub(crate) fn whnf_dag(env: &dyn heather_k1_tactics::KernelEnv, e: &E, fuel: &mut k::Fuel, stop_ops: Option<&[u32; 4]>) -> k::Result<E> {
    let mut unary_left = UNARY_NAT_BUDGET;
    whnf_dag_mode(env, e, fuel, stop_ops, true, false, &mut unary_left)
}

fn whnf_core(env: &dyn heather_k1_tactics::KernelEnv, e: &E, fuel: &mut k::Fuel) -> k::Result<E> {
    let mut unary_left = UNARY_NAT_BUDGET;
    whnf_dag_mode(env, e, fuel, None, false, true, &mut unary_left)
}

/// Result of attempting one `ElimNat(m, base, step, n)` reduction step without
/// entering an unbounded unary countdown on a large `NatLit`.
enum ElimNatStep {
    /// Reduced directly in O(1) to a replacement head (no extra arguments).
    Direct(E),
    /// Reduced by one step: apply `step` to `(prev, rec)`.
    OneStep { prev: E, rec: E },
    /// Left unreduced (neutral `n`, symbolic `k + x`, or hit the unary cap).
    Stuck,
}

#[allow(clippy::too_many_arguments)]
fn classify_elim_nat(
    env: &dyn heather_k1_tactics::KernelEnv,
    m: &E,
    base: &E,
    step: &E,
    n: &E,
    fuel: &mut k::Fuel,
    delta: bool,
    strip_proofs: bool,
    unary_left: &mut u32,
) -> k::Result<ElimNatStep> {
    match &**n {
        Zero | NatLit(0) => Ok(ElimNatStep::Direct(base.clone())),
        Succ(prev) => {
            if let Lam(_, b) = &**step && let Lam(_, body) = &**b {
                if matches!(**body, Var(1)) {
                    return Ok(ElimNatStep::Direct(prev.clone()));
                }
                if body.loose_bvars() == 0 {
                    return Ok(ElimNatStep::Direct(body.clone()));
                }
            }
            if *unary_left == 0 {
                note_tactic_unary_trip(1);
                return Ok(ElimNatStep::Stuck);
            }
            *unary_left -= 1;
            let rec = ElimNat(m.clone(), base.clone(), step.clone(), prev.clone()).expr();
            Ok(ElimNatStep::OneStep { prev: prev.clone(), rec })
        }
        NatLit(k) => {
            let k = *k;
            if let Lam(_, b) = &**step && let Lam(_, body) = &**b {
                // O(1) addition: `λ _ ih => Succ(ih)`.
                if matches!(&**body, Succ(x) if matches!(**x, Var(0))) {
                    let b_val = whnf_dag_mode(env, base, fuel, None, delta, strip_proofs, unary_left)?;
                    return Ok(match &*b_val {
                        Zero => ElimNatStep::Direct(NatLit(k).expr()),
                        NatLit(b_lit) if let Some(sum) = k.checked_add(*b_lit) => {
                            ElimNatStep::Direct(NatLit(sum).expr())
                        }
                        // Symbolic base `k + x`: leave `ElimNat` intact so `Problem::linear`
                        // reads it in O(1) instead of peeling `k` successors one by one.
                        _ => ElimNatStep::Stuck,
                    });
                }
                // O(1) predecessor: `λ p _ => p`.
                if matches!(**body, Var(1)) {
                    return Ok(ElimNatStep::Direct(NatLit(k - 1).expr()));
                }
                // O(1) constant non-zero arm (e.g. `is_zero`).
                if body.loose_bvars() == 0 {
                    return Ok(ElimNatStep::Direct(body.clone()));
                }
            }
            if k > UNARY_NAT_LIT_CAP || *unary_left == 0 {
                note_tactic_unary_trip(k);
                return Ok(ElimNatStep::Stuck);
            }
            *unary_left -= 1;
            let prev = NatLit(k - 1).expr();
            let rec = ElimNat(m.clone(), base.clone(), step.clone(), prev.clone()).expr();
            Ok(ElimNatStep::OneStep { prev, rec })
        }
        NatBig(_) => {
            if let Lam(_, b) = &**step && let Lam(_, body) = &**b && body.loose_bvars() == 0 {
                return Ok(ElimNatStep::Direct(body.clone()));
            }
            note_tactic_unary_trip(u64::MAX);
            Ok(ElimNatStep::Stuck)
        }
        _ => Ok(ElimNatStep::Stuck),
    }
}

#[allow(clippy::too_many_arguments)]
fn whnf_dag_mode(
    env: &dyn heather_k1_tactics::KernelEnv,
    e: &E,
    fuel: &mut k::Fuel,
    stop_ops: Option<&[u32; 4]>,
    delta: bool,
    strip_proofs: bool,
    unary_left: &mut u32,
) -> k::Result<E> {
    fuel.enter()?;
    let res = (|| -> k::Result<E> {
        let mut head = e.clone();
        let mut args: Vec<E> = Vec::new();
        loop {
            fuel.tick()?;
            match &*head {
                App(f, x) => {
                    args.push(x.clone());
                    head = f.clone();
                }
                Lam(_, _) if !args.is_empty() => {
                    let mut inner = &head;
                    let mut batch = Vec::new();
                    while let Lam(_, b) = &**inner && let Some(arg) = args.pop() {
                        batch.push(arg);
                        inner = b;
                    }
                    head = replace_dag_mode(fuel, inner, &batch, 0, 0, strip_proofs)?;
                }
                Const(id, ls) => {
                    if stop_ops.is_some_and(|ops| ops.contains(id)) { break }
                    let Ok(entry) = env.decl(*id) else { break };
                    match &entry.kind {
                        k::Kind::Def(body) => {
                            if !delta { break }
                            let mut inner = body;
                            let mut batch = Vec::new();
                            while let Lam(_, b) = &**inner && let Some(arg) = args.pop() {
                                batch.push(arg);
                                inner = b;
                            }
                            let inst = levels_dag_mode(fuel, inner, ls, strip_proofs)?;
                            head = if batch.is_empty() { inst } else { replace_dag_mode(fuel, &inst, &batch, 0, 0, strip_proofs)? };
                        }
                        &k::Kind::StructProj { ctor, params, field } if args.len() > params => {
                            let major_idx = args.len() - 1 - params;
                            let major = whnf_dag_mode(env, &args[major_idx], fuel, None, delta, strip_proofs, unary_left)?;
                            let (mhead, margs) = major.spine();
                            if matches!(**mhead, Const(c, _) if c == ctor) && margs.len() > params + field {
                                args.truncate(major_idx);
                                head = margs[params + field].clone();
                            } else {
                                args[major_idx] = major;
                                break;
                            }
                        }
                        &k::Kind::Proj { target, corec, field, ref shape, .. } if args.len() > target => {
                            let major_idx = args.len() - 1 - target;
                            let major = whnf_dag_mode(env, &args[major_idx], fuel, None, delta, strip_proofs, unary_left)?;
                            let (mhead, margs) = major.spine();
                            if let Const(cid, ref mls) = **mhead
                                && cid == corec
                                && let Ok(ce) = env.decl(cid)
                                && let k::Kind::Corec { params, fields } = ce.kind
                                && margs.len() >= params + 1 + fields
                            {
                                let prefix = params + 1 + fields;
                                if let k::FieldDecl::Rec { tele, indices, .. } = shape {
                                    let Some((_, lvls)) = mls.split_last() else {
                                        args[major_idx] = major;
                                        break;
                                    };
                                    let step = margs[params + 1 + field].apps(margs[prefix..].iter().cloned());
                                    let mut actual = margs[..params].to_vec();
                                    actual.extend_from_slice(&margs[prefix..margs.len() - 1]);
                                    let builder = mhead.apps(margs[..prefix].iter().cloned());
                                    head = recursive_dag(fuel, tele, indices, &actual, lvls, &builder, &step)?;
                                    args.truncate(major_idx);
                                } else {
                                    let step = margs[params + 1 + field].clone();
                                    args.truncate(major_idx);
                                    for a in margs[prefix..].iter().rev() { args.push(a.clone()); }
                                    head = step;
                                }
                            } else {
                                args[major_idx] = major;
                                break;
                            }
                        }
                        &k::Kind::Rec { first, params, prefix, indices } if args.len() > prefix + indices => {
                            let pos = prefix + indices;
                            let major_idx = args.len() - 1 - pos;
                            let major = whnf_dag_mode(env, &args[major_idx], fuel, None, delta, strip_proofs, unary_left)?;
                            let (mhead, margs) = major.spine();
                            let Const(ctor, ref mls) = **mhead else {
                                args[major_idx] = major;
                                break;
                            };
                            let Ok(ctor_entry) = env.decl(ctor) else {
                                args[major_idx] = major;
                                break;
                            };
                            let k::Kind::Ctor { rec, minor, fields } = &ctor_entry.kind else {
                                args[major_idx] = major;
                                break;
                            };
                            if rec != id || margs.len() < params + fields.len() {
                                args[major_idx] = major;
                                break;
                            }
                            let total = args.len();
                            let arg_at = |k: usize| args[total - 1 - k].clone();
                            let mut with: Vec<E> = margs[params..params + fields.len()].to_vec();
                            for (j, fdecl) in fields.iter().enumerate() {
                                let k::FieldDecl::Rec { member, tele, indices: fidx } = fdecl else { continue };
                                let mut call = Const(first + u32::from(*member), ls.clone()).expr();
                                for k in 0..prefix { call = call.app(arg_at(k)); }
                                let before = params + j;
                                let ih = recursive_dag(fuel, tele, fidx, &margs[..before], mls, &call, &margs[before])?;
                                with.push(ih);
                            }
                            let minor_fn = arg_at(*minor);
                            args.truncate(major_idx);
                            for w in with.into_iter().rev() { args.push(w); }
                            head = minor_fn;
                        }
                        _ => break,
                    }
                }
                Fst(p) => {
                    let p = whnf_dag_mode(env, p, fuel, None, delta, strip_proofs, unary_left)?;
                    if let Pair(_, a, _) = &*p { head = a.clone(); } else { head = Fst(p).expr(); break }
                }
                Snd(p) => {
                    let p = whnf_dag_mode(env, p, fuel, None, delta, strip_proofs, unary_left)?;
                    if let Pair(_, _, b) = &*p { head = b.clone(); } else { head = Snd(p).expr(); break }
                }
                ElimNat(m, base, step, n) => {
                    let n = whnf_dag_mode(env, n, fuel, None, delta, strip_proofs, unary_left)?;
                    match classify_elim_nat(env, m, base, step, &n, fuel, delta, strip_proofs, unary_left)? {
                        ElimNatStep::Direct(out) => head = out,
                        ElimNatStep::OneStep { prev, rec } => {
                            args.push(rec);
                            args.push(prev);
                            head = step.clone();
                        }
                        ElimNatStep::Stuck => {
                            head = ElimNat(m.clone(), base.clone(), step.clone(), n).expr();
                            break;
                        }
                    }
                }
                J(_, base, eq) => {
                    let eq = whnf_dag_mode(env, eq, fuel, None, delta, strip_proofs, unary_left)?;
                    if matches!(&*eq, Refl(..)) { head = base.clone(); } else { break }
                }
                _ => break,
            }
        }
        Ok(head.apps(args.into_iter().rev()))
    })();
    fuel.leave();
    res
}

fn is_stuck_elim(env: &dyn heather_k1_tactics::KernelEnv, head: &E, argc: usize) -> bool {
    match &**head {
        Const(id, _) => env.decl(*id).is_ok_and(|e| match e.kind {
            k::Kind::StructProj { params, .. } => argc > params,
            k::Kind::Proj { target, .. } => argc > target,
            k::Kind::Rec { prefix, indices, .. } => argc > prefix + indices,
            _ => false,
        }),
        Fst(_) | Snd(_) | ElimNat(..) | J(..) => true,
        _ => false,
    }
}

/// Unfold one `Kind::Def` head (peeling applied lambdas) and beta/iota-reduce without further delta.
fn unfold_def_head(env: &dyn heather_k1_tactics::KernelEnv, e: &E, fuel: &mut k::Fuel) -> k::Result<E> {
    let mut head = e.clone();
    let mut args = Vec::new();
    while let App(f, x) = &*head {
        args.push(x.clone());
        head = f.clone();
    }
    let Const(id, ls) = &*head else { return Ok(e.clone()) };
    let entry = env.decl(*id)?;
    let k::Kind::Def(body) = &entry.kind else { return Ok(e.clone()) };
    let mut inner = body;
    let mut batch = Vec::new();
    while let Lam(_, b) = &**inner && let Some(arg) = args.pop() {
        batch.push(arg);
        inner = b;
    }
    let inst = levels_dag_mode(fuel, inner, ls, true)?;
    let stepped = if batch.is_empty() { inst } else { replace_dag_mode(fuel, &inst, &batch, 0, 0, true)? };
    let term = stepped.apps(args.into_iter().rev());
    whnf_core(env, &term, fuel)
}

/// Try firing one stuck eliminator by reducing its scrutinee with delta, stopping before unfolding the result.
fn step_elim(env: &dyn heather_k1_tactics::KernelEnv, e: &E, fuel: &mut k::Fuel) -> k::Result<Option<E>> {
    let mut head = e.clone();
    let mut args = Vec::new();
    while let App(f, x) = &*head {
        args.push(x.clone());
        head = f.clone();
    }
    let mut unary_left = UNARY_NAT_BUDGET;
    let stepped = match &*head {
        Const(id, ls) => {
            let Ok(entry) = env.decl(*id) else { return Ok(None) };
            match entry.kind {
                k::Kind::StructProj { ctor, params, field } if args.len() > params => {
                    let major_idx = args.len() - 1 - params;
                    let major = whnf_dag_mode(env, &args[major_idx], fuel, None, true, true, &mut unary_left)?;
                    let (mhead, margs) = major.spine();
                    if matches!(**mhead, Const(c, _) if c == ctor) && margs.len() > params + field {
                        args.truncate(major_idx);
                        margs[params + field].clone()
                    } else { return Ok(None) }
                }
                k::Kind::Proj { target, corec, field, ref shape, .. } if args.len() > target => {
                    let major_idx = args.len() - 1 - target;
                    let major = whnf_dag_mode(env, &args[major_idx], fuel, None, true, true, &mut unary_left)?;
                    let (mhead, margs) = major.spine();
                    if let Const(cid, ref mls) = **mhead
                        && cid == corec
                        && let Ok(ce) = env.decl(cid)
                        && let k::Kind::Corec { params, fields } = ce.kind
                        && margs.len() >= params + 1 + fields
                    {
                        let prefix = params + 1 + fields;
                        if let k::FieldDecl::Rec { tele, indices, .. } = shape {
                            let Some((_, lvls)) = mls.split_last() else { return Ok(None) };
                            let step = margs[params + 1 + field].apps(margs[prefix..].iter().cloned());
                            let mut actual = margs[..params].to_vec();
                            actual.extend_from_slice(&margs[prefix..margs.len() - 1]);
                            let builder = mhead.apps(margs[..prefix].iter().cloned());
                            args.truncate(major_idx);
                            recursive_dag(fuel, tele, indices, &actual, lvls, &builder, &step)?
                        } else {
                            let step = margs[params + 1 + field].clone();
                            args.truncate(major_idx);
                            for a in margs[prefix..].iter().rev() { args.push(a.clone()); }
                            step
                        }
                    } else { return Ok(None) }
                }
                k::Kind::Rec { first, params, prefix, indices } if args.len() > prefix + indices => {
                    let pos = prefix + indices;
                    let major_idx = args.len() - 1 - pos;
                    let major = whnf_dag_mode(env, &args[major_idx], fuel, None, true, true, &mut unary_left)?;
                    let (mhead, margs) = major.spine();
                    let Const(ctor, ref mls) = **mhead else { return Ok(None) };
                    let Ok(ctor_entry) = env.decl(ctor) else { return Ok(None) };
                    let k::Kind::Ctor { rec, minor, fields } = &ctor_entry.kind else { return Ok(None) };
                    if rec != id || margs.len() < params + fields.len() { return Ok(None) }
                    let total = args.len();
                    let arg_at = |k: usize| args[total - 1 - k].clone();
                    let mut with: Vec<E> = margs[params..params + fields.len()].to_vec();
                    for (j, fdecl) in fields.iter().enumerate() {
                        let k::FieldDecl::Rec { member, tele, indices: fidx } = fdecl else { continue };
                        let mut call = Const(first + u32::from(*member), ls.clone()).expr();
                        for k in 0..prefix { call = call.app(arg_at(k)); }
                        let before = params + j;
                        let ih = recursive_dag(fuel, tele, fidx, &margs[..before], mls, &call, &margs[before])?;
                        with.push(ih);
                    }
                    let minor_fn = arg_at(*minor);
                    args.truncate(major_idx);
                    for w in with.into_iter().rev() { args.push(w); }
                    minor_fn
                }
                _ => return Ok(None),
            }
        }
        Fst(p) => {
            let p = whnf_dag_mode(env, p, fuel, None, true, true, &mut unary_left)?;
            let Pair(_, a, _) = &*p else { return Ok(None) };
            a.clone()
        }
        Snd(p) => {
            let p = whnf_dag_mode(env, p, fuel, None, true, true, &mut unary_left)?;
            let Pair(_, _, b) = &*p else { return Ok(None) };
            b.clone()
        }
        ElimNat(m, base, step, n) => {
            let n = whnf_dag_mode(env, n, fuel, None, true, true, &mut unary_left)?;
            match classify_elim_nat(env, m, base, step, &n, fuel, true, true, &mut unary_left)? {
                ElimNatStep::Direct(out) => out,
                ElimNatStep::OneStep { prev, rec } => {
                    args.push(rec);
                    args.push(prev);
                    step.clone()
                }
                ElimNatStep::Stuck => return Ok(None),
            }
        }
        J(_, base, eq) => {
            let eq = whnf_dag_mode(env, eq, fuel, None, true, true, &mut unary_left)?;
            if matches!(&*eq, Refl(..)) { base.clone() } else { return Ok(None) }
        }
        _ => return Ok(None),
    };
    let term = stepped.apps(args.into_iter().rev());
    Ok(Some(whnf_core(env, &term, fuel)?))
}

/// Whether a single delta step of `id` applied to `args` can immediately drop or
/// reduce a differing argument (constant function, parameter projection, squash proof
/// wrapper, or an eliminator/projection whose scrutinee parameter is a constructor/pair/small nat).
/// Avoids unfolding heavy same-head functions like `read_u64_le` or `BitVec::to_nat`
/// on stuck/open arguments when congruence already found a non-squash mismatch.
fn same_head_def_can_reduce(env: &dyn heather_k1_tactics::KernelEnv, id: u32, args: &[E]) -> bool {
    let Ok(entry) = env.decl(id) else { return false };
    let k::Kind::Def(body) = &entry.kind else { return false };
    let mut inner = body;
    let mut n_lams = 0usize;
    while n_lams < args.len() && let Lam(_, b) = &**inner {
        inner = b;
        n_lams += 1;
    }
    if inner.loose_bvars() == 0 { return true }
    if let Var(v) = **inner && (v as usize) < n_lams { return true }
    if matches!(&**inner, MkSquash(..)) { return true }
    let param_arg = |e: &E| -> Option<&E> {
        let Var(v) = **e else { return None };
        let idx = n_lams.checked_sub(1 + v as usize)?;
        args.get(idx)
    };
    let is_ctor_head = |e: &E| -> bool {
        let (h, _) = e.spine();
        match &**h {
            Const(cid, _) => env.decl(*cid).is_ok_and(|d| matches!(d.kind, k::Kind::Ctor { .. } | k::Kind::Corec { .. })),
            Pair(..) | Zero | Succ(_) | Refl(..) => true,
            NatLit(n) => *n <= 8,
            _ => false,
        }
    };
    let (h, sargs) = inner.spine();
    let arg_at = |pos: usize| -> Option<&E> {
        match sargs.get(pos) {
            Some(e) => param_arg(e),
            None => args.get(n_lams + (pos - sargs.len())),
        }
    };
    match &**h {
        Const(eid, _) => match env.decl(*eid) {
            Ok(d) => match d.kind {
                k::Kind::StructProj { params, .. } => arg_at(params).is_some_and(is_ctor_head),
                k::Kind::Rec { prefix, indices, .. } => arg_at(prefix + indices).is_some_and(is_ctor_head),
                k::Kind::Proj { target, .. } => arg_at(target).is_some_and(is_ctor_head),
                _ => false,
            },
            Err(_) => false,
        },
        Fst(p) | Snd(p) => param_arg(p).is_some_and(|a| matches!(&**a, Pair(..))),
        ElimNat(_, _, _, n) => param_arg(n).is_some_and(|a| matches!(&**a, Zero | Succ(_) | NatLit(0..=8))),
        J(_, _, eq) => param_arg(eq).is_some_and(|a| matches!(&**a, Refl(..))),
        _ => false,
    }
}

/// Shift a 64-bit relevant-variable mask down past `d` binders while keeping `u64::MAX`
/// as the conservative "all variables relevant" sentinel.
fn shift_rel_mask(m: u64, d: u32) -> u64 {
    if m == u64::MAX { u64::MAX } else if d >= 64 { 0 } else { m >> d }
}

/// Bitmask of free de Bruijn variables `v < 64` that appear in computationally relevant
/// positions in `e` (excluding `MkSquash` proof payloads, `Lam` domains, `Pair`/`Refl`
/// type annotations, unused `let` bindings, and transitively irrelevant `Def` arguments).
/// Returns `u64::MAX` conservatively if any variable `>= 64` may be referenced.
fn rel_vars(
    env: &dyn heather_k1_tactics::KernelEnv,
    cache: &mut heather_k1::hash::HashMap<u32, u64>,
    e: &E,
    depth: usize,
    memo: &mut heather_k1::hash::HashMap<*const k::Node, u64>,
) -> u64 {
    if e.loose_bvars() == 0 { return 0 }
    if e.loose_bvars() > 64 { return u64::MAX }
    let ptr = std::ptr::from_ref(&**e);
    if let Some(&hit) = memo.get(&ptr) { return hit }
    let out = match &**e {
        Var(v) => if *v < 64 { 1u64 << v } else { u64::MAX },
        Const(..) | Sort(..) | Unit(..) | Triv(..) | Empty(..) | SEmpty(..)
        | Nat | Zero | NatLit(..) | NatBig(..) => 0,
        Lam(_, b) => shift_rel_mask(rel_vars(env, cache, b, depth, memo), 1),
        Pi(a, b) | Sigma(a, b) =>
            rel_vars(env, cache, a, depth, memo) | shift_rel_mask(rel_vars(env, cache, b, depth, memo), 1),
        Pair(_, a, b) => rel_vars(env, cache, a, depth, memo) | rel_vars(env, cache, b, depth, memo),
        Fst(x) | Snd(x) | Squash(x) | UnsquashEmpty(x) | Succ(x) | Refl(_, x) =>
            rel_vars(env, cache, x, depth, memo),
        MkSquash(ty, _) => rel_vars(env, cache, ty, depth, memo),
        ElimEmpty(m, t) | ElimSEmpty(m, t) | SRefl(m, t) =>
            rel_vars(env, cache, m, depth, memo) | rel_vars(env, cache, t, depth, memo),
        Id(t, a, b) | SEq(t, a, b) | J(t, a, b) | ElimSquash(t, a, b) =>
            rel_vars(env, cache, t, depth, memo)
                | rel_vars(env, cache, a, depth, memo)
                | rel_vars(env, cache, b, depth, memo),
        ElimNat(m, z, s, n) =>
            rel_vars(env, cache, m, depth, memo)
                | rel_vars(env, cache, z, depth, memo)
                | rel_vars(env, cache, s, depth, memo)
                | rel_vars(env, cache, n, depth, memo),
        App(..) => {
            let (head, args) = e.spine();
            match &**head {
                Const(gid, _) => {
                    let mask = def_irrel_mask(env, cache, *gid, depth);
                    let mut acc = 0u64;
                    for (j, arg) in args.iter().enumerate() {
                        if j < 64 && (mask & (1u64 << j)) != 0 { continue }
                        acc |= rel_vars(env, cache, arg, depth, memo);
                        if acc == u64::MAX { break }
                    }
                    acc
                }
                Lam(_, _) => {
                    let mut body = head;
                    let mut m = 0usize;
                    while m < args.len() && m < 64 && let Lam(_, b) = &**body {
                        body = b;
                        m += 1;
                    }
                    let rb = rel_vars(env, cache, body, depth, memo);
                    if rb == u64::MAX {
                        u64::MAX
                    } else {
                        let mut acc = shift_rel_mask(rb, m as u32);
                        for (j, arg) in args.iter().take(m).enumerate() {
                            let var_idx = (m - 1 - j) as u32;
                            if (rb & (1u64 << var_idx)) != 0 {
                                acc |= rel_vars(env, cache, arg, depth, memo);
                                if acc == u64::MAX { break }
                            }
                        }
                        if acc != u64::MAX {
                            for arg in args.iter().skip(m) {
                                acc |= rel_vars(env, cache, arg, depth, memo);
                                if acc == u64::MAX { break }
                            }
                        }
                        acc
                    }
                }
                _ => {
                    let mut acc = rel_vars(env, cache, head, depth, memo);
                    for arg in &args {
                        if acc == u64::MAX { break }
                        acc |= rel_vars(env, cache, arg, depth, memo);
                    }
                    acc
                }
            }
        }
    };
    memo.insert(ptr, out);
    out
}

/// Bitmask of leading `Lam` parameter positions `< 64` of `Def` `id` that only ever
/// flow into proof-irrelevant or ignored positions (transitively across `Def` callees).
/// Cached in `cache` so each `Def` is analyzed at most once per tactic call.
fn def_irrel_mask(
    env: &dyn heather_k1_tactics::KernelEnv,
    cache: &mut heather_k1::hash::HashMap<u32, u64>,
    id: u32,
    depth: usize,
) -> u64 {
    if let Some(&mask) = cache.get(&id) { return mask }
    if depth == 0 { return 0 }
    let Ok(entry) = env.decl(id) else {
        cache.insert(id, 0);
        return 0
    };
    let k::Kind::Def(body) = &entry.kind else {
        cache.insert(id, 0);
        return 0
    };
    let mut inner = body;
    let mut n_lams = 0usize;
    while n_lams < 64 && let Lam(_, b) = &**inner {
        inner = b;
        n_lams += 1;
    }
    if n_lams == 0 {
        cache.insert(id, 0);
        return 0
    }
    let used = rel_vars(env, cache, inner, depth - 1, &mut Default::default());
    let mut irrel = 0u64;
    if used != u64::MAX {
        for i in 0..n_lams {
            if (used & (1u64 << (n_lams - 1 - i))) == 0 {
                irrel |= 1u64 << i;
            }
        }
    }
    cache.insert(id, irrel);
    irrel
}

/// Unchecked DAG-memoized conversion check with lazy delta unfolding, skipping `MkSquash` proof payloads.
/// Sets `saw_squash_mismatch` if a `MkSquash` meets a non-`MkSquash` (or a `Def` differs only in
/// transitively proof-irrelevant arguments) and no relevant argument already disagreed, so the caller
/// can fall back to the kernel only on that rare case.
#[allow(clippy::too_many_arguments)]
pub(crate) fn def_eq_dag(
    env: &dyn heather_k1_tactics::KernelEnv,
    a: &E,
    b: &E,
    fuel: &mut k::Fuel,
    saw_squash_mismatch: &mut bool,
    unfold_same_head: bool,
    irrel_cache: Option<&mut heather_k1::hash::HashMap<u32, u64>>,
) -> k::Result<bool> {
    #[allow(clippy::too_many_arguments)]
    fn go(
        env: &dyn heather_k1_tactics::KernelEnv,
        a: &E,
        b: &E,
        fuel: &mut k::Fuel,
        seen: &mut heather_k1::hash::HashMap<(*const k::Node, *const k::Node), (E, E, bool)>,
        irrel_cache: &mut Option<&mut heather_k1::hash::HashMap<u32, u64>>,
        saw_squash_mismatch: &mut bool,
        unfold_same_head: bool,
    ) -> k::Result<bool> {
        let (pa, pb) = (std::ptr::from_ref(&**a), std::ptr::from_ref(&**b));
        if pa == pb { return Ok(true) }
        if expr_hash(a) == expr_hash(b) && expr_eq_dag(a, b) { return Ok(true) }
        if let Some(&(_, _, ans)) = seen.get(&(pa, pb)) { return Ok(ans) }
        fuel.enter()?;
        let res = (|| -> k::Result<bool> {
            fuel.tick()?;
            if let (MkSquash(ta, _), MkSquash(tb, _)) = (&**a, &**b) {
                return go(env, ta, tb, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)
            }
            let mut ra = whnf_core(env, a, fuel)?;
            let mut rb = whnf_core(env, b, fuel)?;
            loop {
                fuel.tick()?;
                if std::ptr::from_ref(&*ra) == std::ptr::from_ref(&*rb)
                    || (expr_hash(&ra) == expr_hash(&rb) && expr_eq_dag(&ra, &rb))
                {
                    return Ok(true)
                }
                if let (MkSquash(ta, _), MkSquash(tb, _)) = (&*ra, &*rb) {
                    return go(env, ta, tb, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)
                }
                if matches!(&*ra, MkSquash(..) | ElimSquash(..)) || matches!(&*rb, MkSquash(..) | ElimSquash(..)) {
                    *saw_squash_mismatch = true;
                    return Ok(false)
                }
                let (hra, ara) = ra.spine();
                let (hrb, arb) = rb.spine();
                // Fast congruence on identical Const heads BEFORE unfolding Defs.
                // Check constructors left-to-right (shallow fields before recursive tails) and
                // other calls right-to-left (relevant value args first, skipping transitively
                // proof-irrelevant Def args on hard value mismatches), without letting a squash
                // mismatch on one argument mask a hard mismatch on another.
                if let (Const(id1, l1), Const(id2, l2)) = (&**hra, &**hrb)
                    && id1 == id2 && l1 == l2 && ara.len() == arb.len()
                {
                    let is_ctor = env.decl(*id1).is_ok_and(|d| matches!(d.kind, k::Kind::Ctor { .. }));
                    let irrel_mask = if !is_ctor && !unfold_same_head
                        && let Some(cache) = irrel_cache.as_deref_mut()
                    {
                        def_irrel_mask(env, cache, *id1, 32)
                    } else {
                        0
                    };
                    let mut all_same = true;
                    let mut only_squash = true;
                    let mut check_pair = |x: &E, y: &E| -> k::Result<bool> {
                        let mut arg_squash = false;
                        if !go(env, x, y, fuel, seen, irrel_cache, &mut arg_squash, unfold_same_head)? {
                            all_same = false;
                            if !arg_squash {
                                only_squash = false;
                                return Ok(false)
                            }
                        }
                        Ok(true)
                    };
                    if is_ctor {
                        for (x, y) in ara.iter().zip(&arb) {
                            if !check_pair(x, y)? { break }
                        }
                    } else {
                        let is_irrel = |j: usize| j < 64 && (irrel_mask & (1u64 << j)) != 0;
                        for (j, (x, y)) in ara.iter().zip(&arb).enumerate().rev() {
                            if is_irrel(j) { continue }
                            if !check_pair(x, y)? { break }
                        }
                        if only_squash && irrel_mask != 0 {
                            for (j, (x, y)) in ara.iter().zip(&arb).enumerate() {
                                if !is_irrel(j) { continue }
                                if std::ptr::from_ref(&**x) == std::ptr::from_ref(&**y)
                                    || (expr_hash(x) == expr_hash(y) && expr_eq_dag(x, y))
                                {
                                    continue
                                }
                                all_same = false;
                            }
                        }
                    }
                    if all_same { return Ok(true) }
                    if only_squash {
                        *saw_squash_mismatch = true;
                        return Ok(false)
                    }
                    if is_ctor { return Ok(false) }
                    if !unfold_same_head
                        && let Ok(d) = env.decl(*id1)
                        && let k::Kind::StructProj { params, .. } = d.kind
                        && ara.len() > params + 1
                        && expr_eq_dag(&ara[params], &arb[params])
                    {
                        return Ok(false)
                    }
                }
                // Fire stuck eliminators before unfolding Def heads on the other side.
                if is_stuck_elim(env, hra, ara.len()) && let Some(next) = step_elim(env, &ra, fuel)? {
                    ra = next;
                    continue;
                }
                if is_stuck_elim(env, hrb, arb.len()) && let Some(next) = step_elim(env, &rb, fuel)? {
                    rb = next;
                    continue;
                }
                let def_id = |h: &E| match &**h {
                    Const(id, _) if env.decl(*id).is_ok_and(|d| matches!(d.kind, k::Kind::Def(_))) => Some(*id),
                    _ => None,
                };
                match (def_id(hra), def_id(hrb)) {
                    (Some(i1), Some(i2)) if i1 == i2 => {
                        if !unfold_same_head && ara.len() == arb.len()
                            && !same_head_def_can_reduce(env, i1, &ara)
                            && !same_head_def_can_reduce(env, i2, &arb)
                        {
                            return Ok(false)
                        }
                        ra = unfold_def_head(env, &ra, fuel)?;
                        rb = unfold_def_head(env, &rb, fuel)?;
                    }
                    (Some(i1), Some(i2)) if i1 > i2 => ra = unfold_def_head(env, &ra, fuel)?,
                    (Some(_), Some(_)) => rb = unfold_def_head(env, &rb, fuel)?,
                    (Some(_), None) => ra = unfold_def_head(env, &ra, fuel)?,
                    (None, Some(_)) => rb = unfold_def_head(env, &rb, fuel)?,
                    (None, None) => break,
                }
            }
            // Handle Lam / Pair eta before spine comparison.
            if let Lam(_, a2) = &*ra {
                if let Lam(_, b2) = &*rb {
                    return go(env, a2, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)
                }
                let applied = shift_dag(fuel, &rb, 1, 0)?.app(Var(0).expr());
                return go(env, a2, &applied, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)
            }
            if let Lam(_, b2) = &*rb {
                let applied = shift_dag(fuel, &ra, 1, 0)?.app(Var(0).expr());
                return go(env, &applied, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)
            }
            if let Pair(_, a1, a2) = &*ra {
                if let Pair(_, b1, b2) = &*rb {
                    return Ok(go(env, a1, b1, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, a2, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?)
                }
                return Ok(go(env, a1, &Fst(rb.clone()).expr(), fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                    && go(env, a2, &Snd(rb.clone()).expr(), fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?)
            }
            if let Pair(_, b1, b2) = &*rb {
                return Ok(go(env, &Fst(ra.clone()).expr(), b1, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                    && go(env, &Snd(ra.clone()).expr(), b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?)
            }
            let (hra, ara) = ra.spine();
            let (hrb, arb) = rb.spine();
            if !ara.is_empty() || !arb.is_empty() {
                if ara.len() != arb.len() { return Ok(false) }
                if !go(env, hra, hrb, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)? { return Ok(false) }
                let mut all_same = true;
                let mut only_squash = true;
                for (x, y) in ara.iter().zip(&arb).rev() {
                    let mut arg_squash = false;
                    if !go(env, x, y, fuel, seen, irrel_cache, &mut arg_squash, unfold_same_head)? {
                        all_same = false;
                        if !arg_squash {
                            only_squash = false;
                            break;
                        }
                    }
                }
                if all_same { return Ok(true) }
                if only_squash { *saw_squash_mismatch = true; }
                return Ok(false)
            }
            Ok(match (&*ra, &*rb) {
                (Var(x), Var(y)) => x == y,
                (Const(x, lx), Const(y, ly)) => x == y && lx == ly,
                (Sort(x), Sort(y)) | (Unit(x), Unit(y)) | (Triv(x), Triv(y))
                | (Empty(x), Empty(y)) | (SEmpty(x), SEmpty(y)) => x == y,
                (Nat, Nat) | (Zero, Zero) => true,
                (Zero, NatLit(0)) | (NatLit(0), Zero) => true,
                (NatLit(x), NatLit(y)) => x == y,
                (NatBig(x), NatBig(y)) => x == y,
                (Succ(x), Succ(y)) => go(env, x, y, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (Succ(x), NatLit(n)) | (NatLit(n), Succ(x)) if *n > 0 =>
                    go(env, x, &NatLit(n - 1).expr(), fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (Fst(x), Fst(y)) | (Snd(x), Snd(y)) | (Squash(x), Squash(y))
                | (UnsquashEmpty(x), UnsquashEmpty(y)) => go(env, x, y, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (Pi(a1, a2), Pi(b1, b2)) | (Sigma(a1, a2), Sigma(b1, b2)) =>
                    go(env, a1, b1, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)? && go(env, a2, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (Refl(_, x), Refl(_, y)) | (SRefl(_, x), SRefl(_, y)) =>
                    go(env, x, y, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (Id(t1, a1, a2), Id(t2, b1, b2)) | (SEq(t1, a1, a2), SEq(t2, b1, b2)) =>
                    go(env, t1, t2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, a1, b1, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, a2, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (ElimEmpty(m1, x1), ElimEmpty(m2, x2)) | (ElimSEmpty(m1, x1), ElimSEmpty(m2, x2)) =>
                    go(env, m1, m2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, x1, x2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (J(m1, b1, e1), J(m2, b2, e2)) =>
                    go(env, m1, m2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, b1, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, e1, e2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                (ElimNat(m1, b1, s1, n1), ElimNat(m2, b2, s2, n2)) =>
                    go(env, m1, m2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, b1, b2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, s1, s2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?
                        && go(env, n1, n2, fuel, seen, irrel_cache, saw_squash_mismatch, unfold_same_head)?,
                _ => false,
            })
        })();
        fuel.leave();
        let ans = res?;
        // Only cache non-squash outcomes: a cached `false` must not suppress `saw_squash_mismatch`
        // for a later occurrence of the same pair in a different branch.
        if ans || !*saw_squash_mismatch {
            seen.insert((pa, pb), (a.clone(), b.clone(), ans));
        }
        Ok(ans)
    }
    let mut irrel_cache = irrel_cache;
    go(env, a, b, fuel, &mut Default::default(), &mut irrel_cache, saw_squash_mismatch, unfold_same_head)
}

/// Collect free de Bruijn levels of `t` (at `scope_len`) ignoring inside `MkSquash` proofs.
fn free_levels_no_proofs(t: &E, scope_len: usize, out: &mut Vec<usize>) {
    fn go(t: &E, depth: usize, scope_len: usize, out: &mut Vec<usize>, seen: &mut heather_k1::hash::HashSet<(*const k::Node, usize)>) {
        if t.loose_bvars() <= depth as u64 || matches!(**t, MkSquash(..)) { return }
        if let Var(x) = **t {
            if let Some(level) = (scope_len + depth).checked_sub(x as usize + 1) && !out.contains(&level) {
                out.push(level);
            }
            return
        }
        if !seen.insert((std::ptr::from_ref(&**t), depth)) { return }
        for_children(t, |x, d| go(x, depth + d as usize, scope_len, out, seen));
    }
    go(t, 0, scope_len, out, &mut Default::default());
}

/// Transitive variable-cone closure of `seeds` over `domains`, ignoring `MkSquash` proofs.
/// Returns `(keep_mask, any_deferred)`. Closed domains are always kept.
pub(crate) fn variable_cone(domains: &[E], seeds: &[&E]) -> (Vec<bool>, bool) {
    let n = domains.len();
    let mut seed_vars = Vec::new();
    for s in seeds { free_levels_no_proofs(s, n, &mut seed_vars); }
    let skip_sort = seed_vars.iter().any(|&v| !matches!(*domains[v], Sort(_)));
    let mut active_var = vec![false; n];
    let mut queue = Vec::new();
    for v in seed_vars {
        if (!skip_sort || !matches!(*domains[v], Sort(_))) && !active_var[v] {
            active_var[v] = true;
            queue.push(v);
        }
    }
    let mut dom_vars: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut var_to_doms: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut keep = vec![false; n];
    let mut skipped_candidates = 0usize;
    for (level, dom) in domains.iter().enumerate() {
        if matches!(**dom, Nat | Sort(_)) { continue }
        let mut vars = Vec::new();
        free_levels_no_proofs(dom, level, &mut vars);
        if skip_sort { vars.retain(|&v| !matches!(*domains[v], Sort(_))); }
        if vars.is_empty() {
            keep[level] = true;
        } else {
            for &v in &vars { var_to_doms[v].push(level); }
            dom_vars[level] = vars;
            skipped_candidates += 1;
        }
    }
    let mut kept_candidates = 0usize;
    let mut head = 0usize;
    while head < queue.len() {
        let v = queue[head];
        head += 1;
        // Include the domain of an active variable itself (e.g. dependent type or referenced hypothesis).
        if !keep[v] && !dom_vars[v].is_empty() {
            keep[v] = true;
            kept_candidates += 1;
            for &u in &dom_vars[v] {
                if !active_var[u] {
                    active_var[u] = true;
                    queue.push(u);
                }
            }
        }
        for &d in &var_to_doms[v] {
            if keep[d] { continue }
            keep[d] = true;
            kept_candidates += 1;
            for &u in &dom_vars[d] {
                if !active_var[u] {
                    active_var[u] = true;
                    queue.push(u);
                }
            }
        }
    }
    (keep, kept_candidates < skipped_candidates)
}

fn never(t: &E) -> bool { matches!(&**t, Empty(l) if *l == L::zero()) }

fn has_case(t: &E) -> bool {
    fn go(t: &E, seen: &mut heather_k1::hash::HashSet<*const k::Node>) -> bool {
        if matches!(**t, Const(CASE, _)) { return true }
        if !seen.insert(std::ptr::from_ref(&**t)) { return false }
        let mut found = false;
        for_children(t, |x, _| { if !found && go(x, seen) { found = true } });
        found
    }
    go(t, &mut Default::default())
}

/// Function `(b = false → Empty(0)) → b = true` via `Bool::rec`.
fn eq_true_of_not_false_fn(module: &super::super::Module, signature: Signature, b: &E) -> Option<E> {
    let bool_id = signature.bool_ty?;
    let tru = signature.bool_const(true)?;
    let fls = signature.bool_const(false)?;
    let family = module.families.get(&bool_id)?;
    let bool_ty = Const(bool_id, vec![]).expr();
    let bool_rec = Const(family.rec, vec![L::zero()]).expr();
    let base_first = family.two_valued(false) == family.first_ctor;
    let motive = Lam(bool_ty.clone(), Pi(
        Pi(Id(bool_ty.clone(), var(0), fls.clone()).expr(), Empty(L::zero()).expr()).expr(),
        Id(bool_ty.clone(), var(1), tru.clone()).expr(),
    ).expr()).expr();
    let target = Id(bool_ty.clone(), fls.clone(), tru.clone()).expr();
    let arm_false = Lam(
        Pi(Id(bool_ty.clone(), fls.clone(), fls.clone()).expr(), Empty(L::zero()).expr()).expr(),
        ElimEmpty(Lam(Empty(L::zero()).expr(), target).expr(), var(0).app(Refl(bool_ty.clone(), fls.clone()).expr())).expr(),
    ).expr();
    let arm_true = Lam(
        Pi(Id(bool_ty.clone(), tru.clone(), fls.clone()).expr(), Empty(L::zero()).expr()).expr(),
        Refl(bool_ty.clone(), tru.clone()).expr(),
    ).expr();
    let (arm0, arm1) = if base_first { (arm_false, arm_true) } else { (arm_true, arm_false) };
    Some(bool_rec.apps([motive, arm0, arm1, b.clone()]))
}

/// Prove `b = true` from `not_false : (b = false) → Empty(0)` via `Bool::rec`.
fn eq_true_of_not_false(module: &super::super::Module, signature: Signature, b: &E, not_false: E) -> Option<E> {
    eq_true_of_not_false_fn(module, signature, b).map(|f| f.app(not_false))
}

impl Signature {
    fn of(module: &super::super::Module) -> Option<Self> {
        let [add, mul, le, lt] = module.operations()?;
        let [or, and] = ["Or", "And"].map(|name| module.library("std::core::logic", name));
        let bool_ty = module.library("std::core::bool", "Bool");
        let (bool_false, bool_true) = bool_ty
            .and_then(|id| module.families.get(&id))
            .filter(|f| f.ctors.len() == 2)
            .map_or((None, None), |f| (Some(f.two_valued(false)), Some(f.two_valued(true))));
        let [is_true, bool_not, bool_and, bool_or] = ["Bool::IsTrue", "Bool::not", "Bool::and", "Bool::or"]
            .map(|name| module.library("std::core::bool", name));
        let [also, unless] = ["Condition::also", "Condition::unless"]
            .map(|name| module.library("std::core::condition", name));
        Some(Self { add, mul, le, lt, or, and, bool_ty, bool_false, bool_true, is_true, bool_not, bool_and, bool_or, also, unless })
    }

    fn unary<'a>(&self, t: &'a E, id: Option<u32>) -> Option<&'a E> {
        let App(f, x) = &**t else { return None };
        (id.is_some() && matches!(**f, Const(i, _) if Some(i) == id)).then_some(x)
    }

    fn pair<'a>(&self, t: &'a E, id: Option<u32>) -> Option<(&'a E, &'a E)> {
        let App(f, q) = &**t else { return None };
        let App(f, p) = &**f else { return None };
        (id.is_some() && matches!(**f, Const(i, _) if Some(i) == id)).then_some((p, q))
    }

    fn bool_lit(&self, t: &E) -> Option<bool> {
        let Const(id, _) = **t else { return None };
        if self.bool_true == Some(id) { Some(true) } else if self.bool_false == Some(id) { Some(false) } else { None }
    }

    fn bool_const(&self, yes: bool) -> Option<E> {
        Some(Const(if yes { self.bool_true? } else { self.bool_false? }, vec![]).expr())
    }

    /// Extract `(bit, expected_bool, flipped)` from `Id(Bool, lhs, rhs)` when one side is `true`/`false`.
    fn bool_eq<'a>(&self, t: &'a E) -> Option<(&'a E, bool, bool)> {
        let Id(ty, lhs, rhs) = &**t else { return None };
        if self.bool_ty.is_none() || !matches!(**ty, Const(id, _) if Some(id) == self.bool_ty) { return None }
        if let Some(yes) = self.bool_lit(rhs) { Some((lhs, yes, false)) }
        else { self.bool_lit(lhs).map(|yes| (rhs, yes, true)) }
    }

    /// The numbers in a claim, or nothing if it isn't one.
    fn numbers(&self, t: &E, out: &mut Vec<E>) -> bool {
        if let Some((p, q)) = self.pair(t, self.or).or_else(|| self.pair(t, self.and)) {
            return self.numbers(p, out) && self.numbers(q, out)
        }
        match &**t {
            Pi(p, e) => never(e) && self.numbers(p, out),
            Id(ty, a, b) if matches!(**ty, Nat) => { self.terms(a, out); self.terms(b, out); true }
            _ => if let Some((a, b)) = self.pair(t, Some(self.le)).or_else(|| self.pair(t, Some(self.lt))) {
                self.terms(a, out);
                self.terms(b, out);
                true
            } else { false }
        }
    }

    fn terms(&self, t: &E, out: &mut Vec<E>) {
        if let Some((a, b)) = [Some(self.add), Some(self.mul)].into_iter().find_map(|id| self.pair(t, id)) {
            self.terms(a, out);
            return self.terms(b, out)
        }
        match &**t {
            Succ(x) => self.terms(x, out),
            Zero | NatLit(_) | NatBig(_) => {}
            _ => out.push(t.clone()),
        }
    }

    fn rule(&self, id: u32, levels: usize, ty: &E) -> Result<Rule> {
        let (mut doms, mut body) = (vec![], ty.clone());
        while let Pi(a, b) = &*body {
            if never(b) { break }
            doms.push(a.clone());
            body = b.clone();
        }
        let params = doms.len();
        // Whether a term under `depth` parameters names those before `known`.
        let covers = |t: &E, depth: usize, known: usize| (0..known).all(|i| mentions_dag(t, (depth - 1 - i) as u32));
        let mut terms = vec![];
        if self.numbers(&body, &mut terms) {
            if let Some(t) = terms.into_iter().find(|t| matches!(**t, App(..)) && covers(t, params, params)) {
                // Any proof can stand in bars, so what is in there determines nothing.
                let bare = without_proofs(&t);
                if !covers(&bare, params, params) {
                    return Err(err("`omega` can't tell when to use this theorem: a proof that it takes only occurs in bars, where any other proof can stand. Take it in bars too, as `h: ∥i < n∥`"))
                }
                let head = constant(&t);
                return Ok(Rule { id, kind: Use::Term, params, levels, head, trigger: t, claim: body })
            }
            if let Some(t) = doms.pop() && covers(&t, params - 1, params - 1) {
                let head = constant(&t);
                return Ok(Rule { id, kind: Use::Assumption, params, levels, head, trigger: t, claim: body })
            }
            return Err(err("`omega` can't tell when to use this theorem: no term in it, and not its last assumption, determines all parameters"))
        }
        if let Some(claim) = doms.pop() && self.numbers(&claim, &mut vec![]) && covers(&body, params, params - 1) && !mentions_dag(&body, 0) {
            let trigger = sub_dag(&mut k::Fuel::new(GAS), &body, &Zero.expr())?;
            let head = constant(&trigger);
            return Ok(Rule { id, kind: Use::Goal, params, levels, head, trigger, claim })
        }
        Err(err("expected a theorem about numbers: `<`, `<=`, `==`, `¬`, `And` and `Or` of them"))
    }
}

/// The names in the term that makes a theorem apply. Without them in scope,
/// it can't. An `instance` without a name can't be looked up, so it isn't here.
pub(crate) fn triggers(module: &super::super::Module, id: u32, ty: &E) -> Result<Vec<String>> {
    let signature = Signature::of(module).ok_or_else(|| err(super::super::omega::MISSING_ARITHMETIC))?;
    let rule = signature.rule(id, usize::from(module.arity(id)), ty)?;
    fn constants(t: &E, out: &mut Vec<u32>, seen: &mut heather_k1::hash::HashSet<*const k::Node>) {
        if !seen.insert(std::ptr::from_ref(&**t)) { return }
        if let Const(i, _) = **t && !out.contains(&i) { out.push(i) }
        for_children(t, |x, _| constants(x, out, seen));
    }
    let mut ids = vec![];
    constants(&rule.trigger, &mut ids, &mut Default::default());
    Ok(ids.into_iter().map(|i| module.global_name(i)).filter(|name| !name.contains('$')).collect())
}

struct Match { args: Vec<Option<E>>, levels: Vec<Option<L>> }

impl Match {
    /// Whether `t` is the pattern with terms for its variables.
    fn matches(&mut self, pattern: &E, t: &E, scope: usize) -> bool {
        match (&**pattern, &**t) {
            (Var(i), _) => {
                let Some(slot) = scope.checked_sub(1 + *i as usize).and_then(|i| self.args.get_mut(i)) else { return false };
                match slot {
                    Some(old) => expr_eq_dag(old, t),
                    None => { *slot = Some(t.clone()); true }
                }
            }
            (App(f, a), App(g, b)) => self.matches(f, g, scope) && self.matches(a, b, scope),
            (Id(p, a, b), Id(q, c, d)) => self.matches(p, q, scope) && self.matches(a, c, scope) && self.matches(b, d, scope),
            (Pi(p, e), Pi(q, n)) if never(e) && never(n) => self.matches(p, q, scope),
            (Const(i, ls), Const(j, ms)) => i == j && ls.len() == ms.len()
                && ls.iter().zip(ms).all(|(l, m)| {
                    let Some(slot) = (0..self.levels.len()).find(|&p| *l == L::param(p as u16)) else { return l == m };
                    match &self.levels[slot] {
                        Some(old) => old == m,
                        None => { self.levels[slot] = Some(m.clone()); true }
                    }
                }),
            _ => expr_eq_dag(pattern, t),
        }
    }
}

#[derive(Clone)]
struct Unknown {
    term: E,
    /// Other convertible spellings merged into this unknown, so `Use::Term` rules still fire on them.
    aliases: Vec<E>,
    reduced: Option<E>,
    /// The words of a large literal.
    literal: Option<Vec<u64>>,
}

/// A term with a small value, and the proof of `value == term`. The kernel
/// would take long to compute it.
#[derive(Clone)]
struct Value { term: E, value: u64, proof: E }

/// A linear relation between the unknowns, and its proof.
#[derive(Clone)]
struct Known { claim: E, proof: E }

/// Two cases, in the terms of the source, and the proof of one of them.
#[derive(Clone)]
struct Choice { claim: E, proof: E, sides: std::rc::Rc<[Reading; 2]> }

/// What an assumption says. In a side of a choice, `CASE` proves it.
#[derive(Clone, Default)]
struct Reading { known: Vec<Known>, choices: Vec<Choice>, unknowns: Vec<usize> }

/// What the assumptions around a goal say, as it was read once.
#[derive(Clone)]
struct Read {
    unknowns: Vec<Unknown>,
    by_stripped: heather_k1::hash::HashMap<DagExpr, usize>,
    by_head: heather_k1::hash::HashMap<u32, Vec<usize>>,
    values: Vec<Value>,
    assumed: Vec<Reading>,
    /// The goal, for another try of the same one.
    wanted: Option<E>,
    saw_bool: bool,
}

#[derive(Clone)]
struct CachedRead {
    domains: Vec<E>,
    universes: u16,
    done: Vec<bool>,
    /// Domains whose non-bool pass hit a `Bool`/`Decide` branch and must be re-read when `how.bools` is true.
    saw_bool_at: Vec<bool>,
    unknowns: Vec<Unknown>,
    by_stripped: heather_k1::hash::HashMap<DagExpr, usize>,
    by_head: heather_k1::hash::HashMap<u32, Vec<usize>>,
    values: Vec<Value>,
    assumed: Vec<Reading>,
    saw_bool: bool,
}

fn shift_reading(r: &Reading, delta: usize) -> k::Result<Reading> {
    if delta == 0 { return Ok(r.clone()) }
    let known = r.known.iter()
        .map(|x| Ok(Known { claim: up(&x.claim, delta)?, proof: up(&x.proof, delta)? }))
        .collect::<k::Result<Vec<_>>>()?;
    let choices = r.choices.iter()
        .map(|c| {
            let s0 = shift_reading(&c.sides[0], delta)?;
            let s1 = shift_reading(&c.sides[1], delta)?;
            Ok(Choice { claim: up(&c.claim, delta)?, proof: up(&c.proof, delta)?, sides: std::rc::Rc::new([s0, s1]) })
        })
        .collect::<k::Result<Vec<_>>>()?;
    Ok(Reading { known, choices, unknowns: r.unknowns.clone() })
}

impl CachedRead {
    fn load_into(&self, p: &mut Problem<'_>, total_len: usize, for_bools: bool) -> k::Result<(Vec<Reading>, Vec<bool>, Vec<bool>)> {
        let delta = total_len - self.domains.len();
        let mut done: Vec<bool> = if for_bools {
            self.done.iter().zip(&self.saw_bool_at).map(|(&d, &b)| d && !b).collect()
        } else {
            self.done.clone()
        };
        done.resize(total_len, false);
        let mut saw_bool_at = self.saw_bool_at.clone();
        saw_bool_at.resize(total_len, false);
        p.by_head = self.by_head.clone();
        p.saw_bool = self.saw_bool;
        if delta == 0 {
            p.unknowns = self.unknowns.clone();
            p.by_stripped = self.by_stripped.clone();
            p.values = self.values.clone();
            return Ok((self.assumed.clone(), done, saw_bool_at));
        }
        p.unknowns = Vec::with_capacity(self.unknowns.len());
        p.by_stripped = heather_k1::hash::HashMap::default();
        for (i, u) in self.unknowns.iter().enumerate() {
            let term = up(&u.term, delta)?;
            let aliases = u.aliases.iter().map(|a| up(a, delta)).collect::<k::Result<Vec<_>>>()?;
            let reduced = u.reduced.as_ref().map(|r| up(r, delta)).transpose()?;
            if u.literal.is_none() {
                p.by_stripped.entry(DagExpr(strip_proofs_dag(&term))).or_insert(i);
                for a in &aliases { p.by_stripped.entry(DagExpr(strip_proofs_dag(a))).or_insert(i); }
                if let Some(r) = &reduced { p.by_stripped.entry(DagExpr(strip_proofs_dag(r))).or_insert(i); }
            }
            p.unknowns.push(Unknown { term, aliases, reduced, literal: u.literal.clone() });
        }
        p.values = self.values.iter()
            .map(|v| Ok(Value { term: up(&v.term, delta)?, value: v.value, proof: up(&v.proof, delta)? }))
            .collect::<k::Result<Vec<_>>>()?;
        let assumed = self.assumed.iter().map(|r| shift_reading(r, delta)).collect::<k::Result<Vec<_>>>()?;
        Ok((assumed, done, saw_bool_at))
    }
}

/// Scope-stack cache of parsed `omega` hypotheses across calls in one declaration.
/// Entries form nested domain prefixes so sequential `have`s and `if`/`else` trees
/// reuse all parsed outer hypotheses instead of re-reading them on every `by omega`.
#[derive(Default)]
pub(in crate) struct ReadCache {
    entries: Vec<CachedRead>,
}

impl ReadCache {
    pub(in crate) fn len(&self) -> usize { self.entries.len() }
    pub(in crate) fn truncate(&mut self, n: usize) { self.entries.truncate(n); }

    fn is_prefix(prefix: &[E], full: &[E]) -> bool {
        prefix.len() <= full.len() && prefix.iter().zip(full).all(|(a, b)| expr_eq_dag(a, b))
    }

    fn best_prefix(&self, domains: &[E], universes: u16) -> Option<CachedRead> {
        self.entries.iter().rev()
            .filter(|e| e.universes == universes && Self::is_prefix(&e.domains, domains))
            .max_by_key(|e| e.domains.len())
            .cloned()
    }

    fn record(&mut self, entry: CachedRead) {
        self.entries.retain(|e| {
            e.universes == entry.universes
                && e.domains.len() < entry.domains.len()
                && Self::is_prefix(&e.domains, &entry.domains)
        });
        if self.entries.len() >= 8 {
            self.entries.remove(1);
        }
        self.entries.push(entry);
    }
}

/// Numbers for the unknowns.
type Model = [(usize, i128)];

struct Problem<'a> {
    laws: &'a NatPrelude,
    env: &'a dyn heather_k1_tactics::KernelEnv,
    signature: Signature,
    rules: &'a [std::sync::Arc<Rule>],
    domains: &'a [E],
    universes: u16,
    unknowns: Vec<Unknown>,
    by_stripped: heather_k1::hash::HashMap<DagExpr, usize>,
    by_head: heather_k1::hash::HashMap<u32, Vec<usize>>,
    pred_kind: heather_k1::hash::HashMap<u32, u8>,
    irrel_masks: std::cell::RefCell<heather_k1::hash::HashMap<u32, u64>>,
    pending_empty: bool,
    values: Vec<Value>,
    module: &'a super::super::Module,
    fields: [Option<u32>; 2],
    cases: usize,
    how: How,
    goal_level: Option<L>,
    saw_bool: bool,
}

/// What to try. Each needs more work than the one before it, and most proofs
/// need none of it.
#[derive(Clone, Copy, Default, PartialEq)]
struct How {
    /// Reflect `Bool` / `Decide` hypotheses (`b = true`, `Bool::IsTrue(b)`, etc.).
    bools: bool,
    /// Use every assumption, not only those that share an unknown with the goal.
    all: bool,
    /// Compute with large literals, and not only with their order. The small
    /// kernel counts up to them, so it can't check such a proof.
    exact: bool,
}

/// Why a search stopped, with the numbers that fit everything known.
enum Failure { Fits(Vec<(usize, i128)>), Other(Box<Error>) }

impl From<Box<Error>> for Failure { fn from(e: Box<Error>) -> Self { Failure::Other(e) } }
impl From<k::Error> for Failure { fn from(e: k::Error) -> Self { Failure::Other(e.into()) } }

pub(crate) fn up(t: &E, by: usize) -> k::Result<E> { shift_dag(&mut k::Fuel::new(GAS), t, by, 0) }

impl Problem<'_> {
    fn index_head(&mut self, term: &E, idx: usize) {
        if let Some(h) = constant(term) {
            let bucket = self.by_head.entry(h).or_default();
            if !bucket.contains(&idx) { bucket.push(idx); }
        }
    }

    fn unknown(&mut self, term: E, reduced: Option<E>, literal: Option<Vec<u64>>) -> E {
        if literal.is_some() {
            let found = self.unknowns.iter().position(|u| expr_eq_dag(&u.term, &term) || u.literal == literal);
            let i = match found {
                Some(i) => i,
                None => {
                    self.unknowns.push(Unknown { term, aliases: vec![], reduced: None, literal });
                    self.unknowns.len() - 1
                }
            };
            return Const(FIRST - i as u32, vec![]).expr()
        }
        let reduced = reduced.filter(|r| !expr_eq_dag(r, &term));
        let stripped_term = DagExpr(strip_proofs_dag(&term));
        let direct_hit = self.by_stripped.get(&stripped_term).copied();
        let stripped_red = if direct_hit.is_none() { reduced.as_ref().map(|r| DagExpr(strip_proofs_dag(r))) } else { None };
        let found = direct_hit
            .or_else(|| stripped_red.as_ref().and_then(|r| self.by_stripped.get(r).copied()))
            .or_else(|| self.convertible(&term).or_else(|| self.convertible(reduced.as_ref()?)));
        let i = match found {
            Some(i) => {
                self.by_stripped.entry(stripped_term).or_insert(i);
                if let Some(sr) = stripped_red { self.by_stripped.entry(sr).or_insert(i); }
                if direct_hit.is_none() {
                    let u = &mut self.unknowns[i];
                    if u.literal.is_none() && !expr_eq_dag(&u.term, &term) && !u.aliases.iter().any(|a| expr_eq_dag(a, &term)) {
                        u.aliases.push(term.clone());
                        self.index_head(&term, i);
                    }
                }
                i
            }
            None => {
                let i = self.unknowns.len();
                self.by_stripped.insert(stripped_term, i);
                if let Some(sr) = stripped_red { self.by_stripped.entry(sr).or_insert(i); }
                self.index_head(&term, i);
                if let Some(r) = &reduced { self.index_head(r, i); }
                self.unknowns.push(Unknown { term, aliases: vec![], reduced, literal: None });
                i
            }
        };
        Const(FIRST - i as u32, vec![]).expr()
    }

    /// An unknown with the same head and equal arguments. Give up on a hard comparison.
    fn convertible(&self, t: &E) -> Option<usize> {
        let Const(head, _) = **t.spine().0 else { return None };
        let candidates = self.by_head.get(&head)?;
        candidates.iter().copied().find(|&i| {
            let u = &self.unknowns[i];
            u.literal.is_none() && std::iter::once(&u.term).chain(&u.reduced).any(|x| {
                if constant(x) != Some(head) { return false }
                let mut fuel = k::Fuel::new(4_000);
                let mut saw_squash = false;
                match def_eq_dag(self.env, x, t, &mut fuel, &mut saw_squash, false, Some(&mut *self.irrel_masks.borrow_mut())) {
                    Ok(true) => return true,
                    Ok(false) if !saw_squash => return false,
                    Err(k::Error::Fuel | k::Error::Depth) => return false,
                    _ => {}
                }
                let scope = needed_scope(self.domains, &[x, t]);
                if self.pending_empty {
                    let mut kfuel = k::Fuel::new(SHORT);
                    match self.module.db.borrow_mut().agree(self.universes, &scope, x, t, &mut kfuel) {
                        Ok(yes) => return yes,
                        Err(k::Error::Fuel | k::Error::Depth) => return false,
                        Err(_) => {}
                    }
                }
                let close = |t: &E| bind(&scope, t.clone(), true);
                self.env.def_eq(self.universes, &close(x), &close(t), SHORT) == Ok(true)
            })
        })
    }

    /// Top-level predecessor / truncated subtraction check, caching constant classification.
    fn predecessors_head(&mut self, t: &E) -> k::Result<Option<E>> {
        Ok(match &**t {
            App(f, y) if let App(f, x) = &**f && classify_pred(&mut self.pred_kind, self.env, f) == 2 =>
                Some(nat_sub(x.clone(), y.clone())),
            App(f, x) if classify_pred(&mut self.pred_kind, self.env, f) == 1 =>
                Some(nat_sub(x.clone(), NatLit(1).expr())),
            // `x - 1`, as the elaborator writes it.
            ElimNat(_, base, step, x) if matches!(**base, Zero | NatLit(0))
                && matches!(&**step, Lam(_, b) if matches!(&**b, Lam(_, b) if matches!(**b, Var(1)))) =>
                Some(nat_sub(x.clone(), NatLit(1).expr())),
            _ => None,
        })
    }

    /// A theorem about this term, applied to it.
    fn applied(&self, kind: Use, t: &E, proof: Option<&E>) -> Result<Option<(E, E, usize)>> {
        if kind == Use::Term && !matches!(**t, App(..)) { return Ok(None) }
        let head = constant(t);
        for (at, rule) in self.rules.iter().enumerate().filter(|(_, r)| r.kind == kind) {
            if rule.head.is_some() && rule.head != head { continue }
            if let Some((claim, proof)) = applied(rule, t, proof)? { return Ok(Some((claim, proof, at))) }
        }
        Ok(None)
    }

    /// The value of a closed number, from the kernel that computes with
    /// literals of any size.
    fn value(&self, t: &E) -> Option<E> {
        let mut fuel = k::Fuel::new(GAS);
        let value = self.module.db.borrow_mut().evaluate_nat(self.universes, &[], t, &mut fuel);
        self.module.count_opened("facts");
        let value = value.ok()?;
        match &*value {
            Zero => Some(NatLit(0).expr()),
            NatLit(_) | NatBig(_) => Some(value),
            _ => None,
        }
    }

    /// A word's literal, for which a theorem says what it holds.
    fn stated_value(&mut self, t: &E, value: u64) -> Option<E> {
        let at = self.values.iter().position(|v| expr_eq_dag(&v.term, t)).or_else(|| {
            let [to_nat, of_nat] = ["BitVec::to_nat", "BitVec::of_nat"].map(|name| self.module.library("std::data::bitvec::core", name));
            let law = self.module.library("std::data::bitvec::facts", "BitVec::literal_value")?;
            let (width, word) = self.signature.pair(t, to_nat)?;
            let (_, x) = self.signature.pair(word, of_nat)?;
            let written = matches!(**x, NatLit(m) if m == value) || matches!(**x, Zero);
            let (NatLit(n), true) = (&**width, written) else { return None };
            let j = u64::from(u64::BITS - value.leading_zeros());
            if j > *n { return None }
            let yes = truth(&self.env.decl(law).ok()?.ty)?;
            let proof = Const(law, vec![]).expr().apps([NatLit(j).expr(), width.clone(), x.clone(), yes.clone(), yes]);
            self.values.push(Value { term: t.clone(), value, proof });
            Some(self.values.len() - 1)
        })?;
        Some(Const(VALUE - at as u32, vec![]).expr())
    }

    /// A factor or a summand, such as the two `pow(2, 9)` in what a shift by 9
    /// does. A theorem says what they are. Without it, the small kernel would
    /// open `x` to see that `mul(pow(2, 9), x)` is `mul(512, x)`.
    fn part(&mut self, t: &E, d: usize) -> Result<E> {
        let pow = self.module.library("std::num::nat", "pow");
        if let Some((base, n)) = self.signature.pair(t, pow) && let (NatLit(2), NatLit(_)) = (&**base, &**n)
            && let Some(law) = self.module.library("std::num::facts", "Nat::power_value")
            && let Some(v) = self.value(t) && let NatLit(value) = *v && value <= LARGE
        {
            let at = self.values.iter().position(|v| expr_eq_dag(&v.term, t)).unwrap_or_else(|| {
                let proof = Const(law, vec![]).expr().apps([n.clone(), v.clone(), Refl(Nat.expr(), v.clone()).expr()]);
                self.values.push(Value { term: t.clone(), value, proof });
                self.values.len() - 1
            });
            return Ok(Const(VALUE - at as u32, vec![]).expr())
        }
        self.number(t, d)
    }

    /// The value that stands for a term, if `t` is one of `values`.
    fn valued(&self, t: &E) -> Option<&Value> {
        if let Const(i, _) = **t { VALUE.checked_sub(i).and_then(|i| self.values.get(i as usize)) } else { None }
    }

    /// A relation with literals for those terms.
    fn plain(&self, t: &E) -> k::Result<E> {
        if self.values.is_empty() { return Ok(t.clone()) }
        fn go(p: &Problem<'_>, t: &E, memo: &mut heather_k1::hash::HashMap<*const k::Node, E>) -> k::Result<E> {
            if let Some(v) = p.valued(t) { return Ok(NatLit(v.value).expr()) }
            let ptr = std::ptr::from_ref(&**t);
            if let Some(hit) = memo.get(&ptr) { return Ok(hit.clone()) }
            let out = t.map(&mut (), |_, x, _| go(p, x, memo), |_, l| Ok(l.clone()))?.expr();
            memo.insert(ptr, out.clone());
            Ok(out)
        }
        go(self, t, &mut Default::default())
    }

    /// Convert an arithmetic claim (with `FIRST - u` unknowns and optional `VALUE - v`
    /// placeholders) directly into `solve::Arena` without allocating intermediate `k1::Expr`s.
    fn to_arena_claim(
        &self,
        arena: &mut crate::solve::Arena,
        root: &E,
        used: &[usize],
        depth: usize,
        plain: bool,
    ) -> Result<Local> {
        #[allow(clippy::too_many_arguments)]
        fn go(
            p: &Problem<'_>,
            arena: &mut crate::solve::Arena,
            t: &E,
            used: &[usize],
            depth: usize,
            plain: bool,
            memo: &mut heather_k1::hash::HashMap<(*const k::Node, usize), Local>,
        ) -> Result<Local> {
            use crate::solve::Node as SN;
            let key = (std::ptr::from_ref(&**t), depth);
            if let Some(&hit) = memo.get(&key) {
                return Ok(hit);
            }
            arena.tick(0)?;
            let out = match &**t {
                Const(i, ls) if ls.is_empty() => {
                    if *i > FIRST - (1 << 20)
                        && let Some(at) = used.iter().position(|&u| u == (FIRST - *i) as usize)
                    {
                        arena.put(SN::Var((depth + used.len() - 1 - at) as u32))?
                    } else if plain && let Some(v) = p.valued(t) {
                        arena.put(SN::Lit(v.value))?
                    } else if p.module.recursors.contains_key(i) {
                        arena.put(SN::Rec(*i, 0))?
                    } else {
                        arena.put(SN::Global(*i, 0))?
                    }
                }
                Const(i, ls) => {
                    let args = ls.iter().map(|l| arena.levels.proof_level(l)).collect::<Result<Vec<_>>>()?;
                    let args = arena.levels.list(args)?;
                    let node = if p.module.recursors.contains_key(i) {
                        SN::Rec(*i, args)
                    } else {
                        SN::Global(*i, args)
                    };
                    arena.put(node)?
                }
                Nat => Local::NAT,
                Zero => arena.put(SN::Zero)?,
                Succ(x) => {
                    let x = go(p, arena, x, used, depth, plain, memo)?;
                    arena.put(SN::Succ(x))?
                }
                NatLit(n) => arena.put(SN::Lit(*n))?,
                NatBig(n) => {
                    let node = arena.number(n.clone())?;
                    arena.put(node)?
                }
                Var(i) => arena.put(SN::Var(*i))?,
                Empty(l) => {
                    let l = arena.levels.proof_level(l)?;
                    arena.put(SN::Empty(l))?
                }
                Id(a, b, c) => {
                    let a = go(p, arena, a, used, depth, plain, memo)?;
                    let b = go(p, arena, b, used, depth, plain, memo)?;
                    let c = go(p, arena, c, used, depth, plain, memo)?;
                    arena.put(SN::Id(a, b, c))?
                }
                Refl(a, b) => {
                    let a = go(p, arena, a, used, depth, plain, memo)?;
                    let b = go(p, arena, b, used, depth, plain, memo)?;
                    arena.put(SN::Refl(a, b))?
                }
                Pi(a, b) => {
                    let a = go(p, arena, a, used, depth, plain, memo)?;
                    let b = go(p, arena, b, used, depth + 1, plain, memo)?;
                    arena.put(SN::Pi(a, b))?
                }
                Lam(a, b) => {
                    let a = go(p, arena, a, used, depth, plain, memo)?;
                    let b = go(p, arena, b, used, depth + 1, plain, memo)?;
                    arena.put(SN::Lam(a, b))?
                }
                App(a, b) => {
                    let a = go(p, arena, a, used, depth, plain, memo)?;
                    let b = go(p, arena, b, used, depth, plain, memo)?;
                    arena.put(SN::App(a, b))?
                }
                ElimNat(m, b, s, x) => {
                    let m = go(p, arena, m, used, depth, plain, memo)?;
                    let b = go(p, arena, b, used, depth, plain, memo)?;
                    let s = go(p, arena, s, used, depth, plain, memo)?;
                    let x = go(p, arena, x, used, depth, plain, memo)?;
                    arena.put(SN::ElimNat(m, b, s, x))?
                }
                _ => {
                    let t = numbered(t, used, depth)?;
                    let t = if plain { p.plain(&t)? } else { t };
                    arena.proof(p.module, &t, &mut Default::default(), 0)?
                }
            };
            memo.insert(key, out);
            Ok(out)
        }
        go(self, arena, root, used, depth, plain, &mut Default::default())
    }

    /// From a proof about the values to one about the terms, one at a time, in `solve::Arena`.
    fn along_values_local(
        &self,
        arena: &mut crate::solve::Arena,
        mut proof: Local,
        claim: Local,
        proof_memo: &mut heather_k1::hash::HashMap<*const k::Node, Local>,
    ) -> Result<Local> {
        use crate::solve::Node as SN;
        if self.values.is_empty() { return Ok(proof) }
        #[allow(clippy::too_many_arguments)]
        fn show(
            values: &[Value],
            value_terms: &[Local],
            arena: &mut crate::solve::Arena,
            t: Local,
            depth: u32,
            i: usize,
            there: &mut bool,
            memo: &mut heather_k1::hash::HashMap<(Local, u32), Local>,
        ) -> Result<Local> {
            use crate::solve::Node as SN;
            if let Some(&hit) = memo.get(&(t, depth)) { return Ok(hit) }
            arena.tick(0)?;
            let orig = arena.get(t);
            let out = match orig {
                SN::Global(c, 0) if let Some(j) = VALUE.checked_sub(c).filter(|&j| (j as usize) < values.len()) => {
                    let j = j as usize;
                    match j.cmp(&i) {
                        std::cmp::Ordering::Less => value_terms[j],
                        std::cmp::Ordering::Equal => {
                            *there = true;
                            arena.put(SN::Var(1 + depth))?
                        }
                        std::cmp::Ordering::Greater => arena.put(SN::Lit(values[j].value))?,
                    }
                }
                n => {
                    let mapped = n.map(|child, bind| {
                        show(values, value_terms, arena, child, depth + bind, i, there, memo)
                    })?;
                    if mapped == orig { t } else { arena.put(mapped)? }
                }
            };
            memo.insert((t, depth), out);
            Ok(out)
        }
        let value_terms: Vec<Local> = self.values.iter()
            .map(|v| arena.proof(self.module, &v.term, proof_memo, 0))
            .collect::<Result<_>>()?;
        let shifted = arena.shift(claim, 2)?;
        for (i, v) in self.values.iter().enumerate() {
            let mut there = false;
            let mut memo = Default::default();
            let goal = show(&self.values, &value_terms, arena, shifted, 0, i, &mut there, &mut memo)?;
            if !there { continue }
            let lit = arena.put(SN::Lit(v.value))?;
            let v0 = arena.put(SN::Var(0))?;
            let same = arena.put(SN::Id(Local::NAT, lit, v0))?;
            let inner = arena.put(SN::Lam(same, goal))?;
            let motive = arena.put(SN::Lam(Local::NAT, inner))?;
            let v_proof = arena.proof(self.module, &v.proof, proof_memo, 0)?;
            proof = arena.put(SN::J(motive, proof, v_proof))?;
        }
        Ok(proof)
    }

    /// Whether `t` can be `x` if the unknowns have these values. The search
    /// takes a product, quotient or remainder for a number of its own.
    fn fits(&self, t: &E, x: i128, values: &[(usize, i128)]) -> Result<bool> {
        let mut t = t.clone();
        let [div, rem] = ["div", "mod"].map(|name| self.module.library("std::num::nat", name));
        let of = |t: &E, id| self.signature.pair(t, id).map(|(a, b)| (self.valued_at(a, values), self.valued_at(b, values)));
        for _ in 0..NAMES {
            if let Some(factors) = of(&t, Some(self.signature.mul)) {
                return Ok(match factors {
                    (Some(a), Some(b)) => a.checked_mul(b) == Some(x),
                    (Some(a), None) | (None, Some(a)) => x == 0 || a != 0 && x % a == 0,
                    (None, None) => true,
                })
            }
            if let Some((a, b)) = of(&t, div) { return Ok(a.zip(b).is_none_or(|(a, b)| x == a.checked_div(b).unwrap_or(0))) }
            if let Some((a, b)) = of(&t, rem) { return Ok(a.zip(b).is_none_or(|(a, b)| x == a.checked_rem(b).unwrap_or(a))) }
            match unfolded(self.env, &t)? { Some(next) => t = next, None => break }
        }
        Ok(true)
    }

    fn valued_at(&self, t: &E, values: &[(usize, i128)]) -> Option<i128> {
        if let Some(&i) = self.by_stripped.get(&DagExpr(strip_proofs_dag(t)))
            && let Some(&(_, x)) = values.iter().find(|(idx, _)| *idx == i)
        {
            return Some(x)
        }
        if let Some(&(_, x)) = values.iter().find(|(i, _)| expr_eq_dag(&self.unknowns[*i].term, t) || self.unknowns[*i].aliases.iter().any(|a| expr_eq_dag(a, t))) { return Some(x) }
        match &**t {
            Zero => Some(0),
            NatLit(n) => Some((*n).into()),
            Succ(x) => self.valued_at(x, values)?.checked_add(1),
            _ => {
                let of = |id| self.signature.pair(t, Some(id)).and_then(|(a, b)| self.valued_at(a, values).zip(self.valued_at(b, values)));
                if let Some((a, b)) = of(self.signature.add) { return a.checked_add(b) }
                of(self.signature.mul).and_then(|(a, b)| a.checked_mul(b))
            }
        }
    }

    /// Whether this is arithmetic or a term that a theorem is about, maybe
    /// after some more names. A product of unknowns is arithmetic too: what it
    /// reduces to is of no use.
    fn about(&mut self, t: &E, d: usize) -> Result<bool> {
        let mut t = t.clone();
        for _ in 0..NAMES {
            if self.signature.pair(&t, Some(self.signature.mul)).is_some() || self.linear(&t, d)?.is_some() || self.applied(Use::Term, &t, None)?.is_some() { return Ok(true) }
            match unfolded(self.env, &t)? { Some(next) => t = next, None => return Ok(false) }
        }
        Ok(false)
    }

    fn number(&mut self, t: &E, d: usize) -> Result<E> {
        if d > 200 { return Err(Error::kernel(k::Error::Fuel, "omega: exhausted fuel or structural limit")) }
        let reduced_beta = if matches!(&**t, App(..) | Fst(_) | Snd(_)) {
            let mut bfuel = k::Fuel::new(SHORT);
            beta_only_dag(t, &mut bfuel)?
        } else {
            t.clone()
        };
        let t = &reduced_beta;
        if t.loose_bvars() == 0 && !matches!(**t, Zero | NatLit(_) | NatBig(_)) && let Some(value) = self.value(t) {
            // A large one keeps its spelling. Few proofs need its value.
            let large = match &*value {
                NatLit(n) if *n > LARGE => vec![*n],
                NatBig(n) => n.clone(),
                NatLit(n) if let Some(x) = self.stated_value(t, *n) => return Ok(x),
                _ => return self.number(&value, d + 1),
            };
            return Ok(self.unknown(t.clone(), None, Some(large)))
        }
        if let Some(t) = self.linear(t, d)? { return Ok(t) }
        // Before a theorem about every instance finds this one.
        if let Some(t) = known_field(self.env, t)? { return self.number(&t, d + 1) }
        if let Some(&i) = self.by_stripped.get(&DagExpr(strip_proofs_dag(t))) {
            return Ok(Const(FIRST - i as u32, vec![]).expr())
        }
        if self.applied(Use::Term, t, None)?.is_some() {
            return Ok(self.unknown(t.clone(), None, None))
        }
        // This would only take off one term after the other.
        if self.signature.pair(t, Some(self.signature.mul)).is_some() { return Ok(self.unknown(t.clone(), None, None)) }
        // A name for something known, such as a measure. Reducing it all the
        // way would unfold what is known as well.
        if let Some(t) = unfolded(self.env, t)? && self.about(&t, d)? { return self.number(&t, d + 1) }
        let ops = self.laws.ops();
        let reduced = if can_whnf(self.env, t) {
            let mut fuel = k::Fuel::new(SHORT);
            match whnf_dag(self.env, t, &mut fuel, Some(&ops)) {
                Ok(x) => match self.predecessors_head(&x)? {
                    Some(p) => p,
                    None => x,
                },
                Err(k::Error::Fuel | k::Error::Depth) => t.clone(),
                Err(e) => return Err(e.into()),
            }
        } else {
            t.clone()
        };
        let changed = !expr_eq_dag(&reduced, t);
        if changed && let Some(x) = self.linear(&reduced, d)? { return Ok(x) }
        Ok(self.unknown(t.clone(), changed.then_some(reduced), None))
    }

    /// `64 * n`, if reduction made `n + 63 * n` of it. Without this, the product
    /// would come apart into 64 sums, which the search can't handle.
    fn product(&self, n: &E, rest: &E) -> Result<Option<E>> {
        let ElimNat(_, _, _, count) = &**rest else { return Ok(None) };
        let NatLit(count) = **count else { return Ok(None) };
        let times = |k| Const(self.signature.mul, vec![]).expr().apps([NatLit(k).expr(), n.clone()]);
        let Some(whole) = count.checked_add(1) else { return Ok(None) };
        Ok(unfolded(self.env, &times(count))?.as_ref().is_some_and(|u| expr_eq_dag(u, rest)).then(|| times(whole)))
    }

    fn linear(&mut self, t: &E, d: usize) -> Result<Option<E>> {
        let binary = |id: u32, a: E, b: E| Const(id, vec![]).expr().apps([a, b]);
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.add)) {
            return Ok(Some(binary(self.signature.add, self.part(a, d + 1)?, self.part(b, d + 1)?)))
        }
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.mul)) {
            let (a, b) = (self.part(a, d + 1)?, self.part(b, d + 1)?);
            // A large factor counts with its value, unless the other one is large too.
            let factor = |t: &E| match **t {
                Const(i, _) => self.unknowns.get((FIRST - i) as usize).and_then(|u| match u.literal.as_deref() { Some(&[n]) => Some(NatLit(n).expr()), _ => None }),
                _ => None,
            };
            let (a, b) = match (factor(&a), factor(&b)) { (Some(a), None) => (a, b), (None, Some(b)) => (a, b), _ => (a, b) };
            let literal = |t: &E| matches!(**t, Zero | NatLit(_)) || self.valued(t).is_some();
            return Ok(if literal(&a) || literal(&b) { Some(binary(self.signature.mul, a, b)) } else { None })
        }
        Ok(Some(match &**t {
            Zero => t.clone(),
            NatLit(n) if *n <= LARGE => t.clone(),
            NatLit(n) => self.unknown(t.clone(), None, Some(vec![*n])),
            NatBig(n) => self.unknown(t.clone(), None, Some(n.clone())),
            Succ(x) => Succ(self.number(x, d + 1)?).expr(),
            App(f, a) if let ElimNat(_, _, _, b) = &**f && expr_eq_dag(&nat_sub(a.clone(), b.clone()), t) =>
                nat_sub(self.number(a, d + 1)?, self.number(b, d + 1)?),
            // An addition that reduction unfolded, known_field, and that is stuck on `n`.
            ElimNat(_, base, step, n) if matches!(&**step, Lam(_, x) if matches!(&**x, Lam(_, x)
                if matches!(&**x, Succ(x) if matches!(**x, Var(0))))) => {
                if let Some(whole) = self.product(n, base)? { return self.linear(&whole, d) }
                binary(self.signature.add, self.number(n, d + 1)?, self.number(base, d + 1)?)
            }
            _ => {
                let Some(plain) = self.predecessors_head(t)? else { return Ok(None) };
                return self.linear(&plain, d + 1)
            }
        }))
    }

    /// The relation of numbers that a proposition states.
    fn relation(&mut self, t: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        let mut t = el.beta_dag(t, true, self.domains)?;
        if let Some(open) = known_field(self.env, &t)? { t = el.beta_dag(&open, true, self.domains)?; }
        Ok(match &*t {
            Empty(_) => Some(t),
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&el.beta_dag(e, true, &[])?) =>
                self.relation(p, el)?.map(|p| Pi(p, Empty(L::zero()).expr()).expr()),
            Id(ty, a, b) => {
                if !matches!(**ty, Nat) && !matches!(*el.beta_dag(ty, true, self.domains)?, Nat) { return Ok(None) }
                Some(Id(Nat.expr(), self.number(a, 0)?, self.number(b, 0)?).expr())
            }
            _ => {
                let Some((id, (a, b))) = [self.signature.le, self.signature.lt].into_iter()
                    .find_map(|id| self.signature.pair(&t, Some(id)).map(|p| (id, p))) else { return Ok(None) };
                Some(Const(id, vec![]).expr().apps([self.number(a, 0)?, self.number(b, 0)?]))
            }
        })
    }

    /// Take apart what is assumed.
    fn read(&mut self, claim: &E, proof: &E, out: &mut Reading, el: &mut Elab<'_, '_>) -> Result<bool> {
        self.read_at(claim, proof, out, el, &mut vec![], 0)
    }

    fn read_at(&mut self, claim: &E, proof: &E, out: &mut Reading, el: &mut Elab<'_, '_>, seen: &mut Vec<E>, depth: usize) -> Result<bool> {
        if depth >= READ_DEPTH { return Ok(false) }
        // Catch `Bool::IsTrue(b)` before `stated` unfolds it to a `Bool::rec` over `Unit`/`Empty`.
        let whole = el.beta_dag(claim, false, self.domains)?;
        if let Some(b) = self.signature.unary(&whole, self.signature.is_true) {
            if !self.how.bools { self.saw_bool = true; return Ok(false) }
            if let (Some(bool_id), Some(tru), Some(law)) = (self.signature.bool_ty, self.signature.bool_const(true), self.module.library("std::core::bool", "eq_true_of_is_true")) {
                let eq_claim = Id(Const(bool_id, vec![]).expr(), b.clone(), tru).expr();
                let eq_proof = self.at_zero(law).apps([b.clone(), proof.clone()]);
                return self.read_at(&eq_claim, &eq_proof, out, el, seen, depth + 1)
            }
        }
        let stated = el.stated(claim, self.domains)?;
        if !seen.iter().any(|s| expr_eq_dag(s, &stated)) && let Some((claim, proof, _)) = self.applied(Use::Assumption, &stated, Some(proof))? {
            seen.push(stated);
            let res = self.read_at(&claim, &proof, out, el, seen, depth + 1);
            seen.pop();
            return res
        }
        if let Some((p, q)) = self.signature.pair(&whole, self.signature.and) {
            let Const(_, ls) = &**whole.spine().0 else { return Ok(false) };
            let mut found = false;
            for (field, part) in self.fields.into_iter().zip([p, q]) {
                let Some(field) = field else { return Ok(false) };
                let proof = Const(field, ls.clone()).expr().apps([p.clone(), q.clone(), proof.clone()]);
                found |= self.read_at(part, &proof, out, el, seen, depth + 1)?;
            }
            return Ok(found)
        }
        if let Some((p, q)) = self.signature.pair(&whole, self.signature.or) {
            let mut sides = [Reading::default(), Reading::default()];
            for (case, side) in [p, q].into_iter().zip(&mut sides) {
                if !self.read_at(case, &Const(CASE, vec![]).expr(), side, el, seen, depth + 1)? { return Ok(false) }
                out.unknowns.extend(&side.unknowns);
            }
            out.choices.push(Choice { claim: whole.clone(), proof: proof.clone(), sides: sides.into() });
            return Ok(true)
        }
        if let Some(parts) = self.denied(&whole, &stated, proof, el)? {
            let mut found = false;
            for (claim, proof) in parts { found |= self.read_at(&claim, &proof, out, el, seen, depth + 1)?; }
            return Ok(found)
        }
        if let Some((bit, yes, flipped)) = self.signature.bool_eq(&stated) && !seen.iter().any(|s| expr_eq_dag(s, &stated)) {
            if !self.how.bools { self.saw_bool = true; return Ok(false) }
            let Some(bool_id) = self.signature.bool_ty else { return Ok(false) };
            let bool_ty = Const(bool_id, vec![]).expr();
            let norm_proof = if flipped {
                let Some(symm) = self.module.library("std::core::logic", "Eq::symm") else { return Ok(false) };
                let Some(lit) = self.signature.bool_const(yes) else { return Ok(false) };
                self.at_zero(symm).apps([bool_ty.clone(), lit, bit.clone(), proof.clone()])
            } else { proof.clone() };
            if let Some(shape) = el.classify_bit(bit, self.signature, self.domains)? {
                seen.push(stated.clone());
                let res = self.read_bool_shape(shape, yes, &bool_ty, &norm_proof, out, el, seen, depth + 1);
                seen.pop();
                return res
            }
        }
        let Some(claim) = self.relation(&whole, el)? else { return Ok(false) };
        mentioned(&claim, &mut out.unknowns);
        out.known.push(Known { claim, proof: proof.clone() });
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_bool_shape(
        &mut self, shape: BitShape, yes: bool, bool_ty: &E, proof: &E,
        out: &mut Reading, el: &mut Elab<'_, '_>, seen: &mut Vec<E>, depth: usize,
    ) -> Result<bool> {
        let Some(tru) = self.signature.bool_const(true) else { return Ok(false) };
        let Some(fls) = self.signature.bool_const(false) else { return Ok(false) };
        let eq_bool = |x: &E, v: bool| Id(bool_ty.clone(), x.clone(), if v { tru.clone() } else { fls.clone() }).expr();
        let bool_law = |name| self.module.library("std::core::bool", name).map(|id| self.at_zero(id));
        match shape {
            BitShape::Literal(v) if v != yes => {
                let name = if v { "impossible_tf" } else { "impossible_ft" };
                let Some(id) = self.module.library("std::core::bool", name) else { return Ok(false) };
                let empty = Empty(L::zero()).expr();
                let absurd = self.at_zero(id).apps([empty.clone(), proof.clone()]);
                out.known.push(Known { claim: empty, proof: absurd });
                Ok(true)
            }
            BitShape::Literal(_) => Ok(false),
            BitShape::Decided(claim, dec, lvl) => {
                let name = if yes { "Decide::bit_true" } else { "Decide::bit_false" };
                let Some(id) = self.module.library("std::core::bool", name) else { return Ok(false) };
                let reflected_proof = self.at_level(id, &lvl).apps([claim.clone(), dec, proof.clone()]);
                let reflected_claim = if yes { claim } else { Pi(claim, Empty(L::zero()).expr()).expr() };
                self.read_at(&reflected_claim, &reflected_proof, out, el, seen, depth)
            }
            BitShape::Not(a) => {
                let Some(law) = bool_law(if yes { "Bool::not_true_split" } else { "Bool::not_false_split" }) else { return Ok(false) };
                let p = law.apps([a.clone(), proof.clone()]);
                self.read_at(&eq_bool(&a, !yes), &p, out, el, seen, depth)
            }
            BitShape::And(a, b) => {
                if yes {
                    let (Some(and_id), Some(law)) = (self.signature.and, bool_law("Bool::and_true_split")) else { return Ok(false) };
                    let c = self.at_zero(and_id).apps([eq_bool(&a, true), eq_bool(&b, true)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                } else {
                    let (Some(or_id), Some(law)) = (self.signature.or, bool_law("Bool::and_false_split")) else { return Ok(false) };
                    let c = self.at_zero(or_id).apps([eq_bool(&a, false), eq_bool(&b, false)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                }
            }
            BitShape::Or(a, b) => {
                if yes {
                    let (Some(or_id), Some(law)) = (self.signature.or, bool_law("Bool::or_true_split")) else { return Ok(false) };
                    let c = self.at_zero(or_id).apps([eq_bool(&a, true), eq_bool(&b, true)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                } else {
                    let (Some(and_id), Some(law)) = (self.signature.and, bool_law("Bool::or_false_split")) else { return Ok(false) };
                    let c = self.at_zero(and_id).apps([eq_bool(&a, false), eq_bool(&b, false)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                }
            }
            BitShape::Also(a, then) if yes => {
                let Some(left_law) = self.module.library("std::core::condition", "Condition::also_left").map(|id| self.at_zero(id)) else { return Ok(false) };
                let right_law = self.module.library("std::core::condition", "Condition::also_right").map(|id| self.at_zero(id));
                let left_p = left_law.apps([a.clone(), then.clone(), proof.clone()]);
                let mut found = self.read_at(&eq_bool(&a, true), &left_p, out, el, seen, depth)?;
                if !has_case(proof) && let Some(right_law) = right_law {
                    let right_p = right_law.apps([a, then.clone(), proof.clone()]);
                    let right_b = el.beta_dag(&then.app(left_p), false, self.domains)?;
                    found |= self.read_at(&eq_bool(&right_b, true), &right_p, out, el, seen, depth)?;
                }
                Ok(found)
            }
            BitShape::Unless(a, then) if !yes => {
                let Some(left_law) = self.module.library("std::core::condition", "Condition::unless_left").map(|id| self.at_zero(id)) else { return Ok(false) };
                let right_law = self.module.library("std::core::condition", "Condition::unless_right").map(|id| self.at_zero(id));
                let left_p = left_law.apps([a.clone(), then.clone(), proof.clone()]);
                let mut found = self.read_at(&eq_bool(&a, false), &left_p, out, el, seen, depth)?;
                if !has_case(proof) && let Some(right_law) = right_law {
                    let right_p = right_law.apps([a, then.clone(), proof.clone()]);
                    let right_b = el.beta_dag(&then.app(left_p), false, self.domains)?;
                    found |= self.read_at(&eq_bool(&right_b, false), &right_p, out, el, seen, depth)?;
                }
                Ok(found)
            }
            BitShape::Also(..) | BitShape::Unless(..) => Ok(false),
        }
    }

    /// What `¬(P ∨ Q)`, `¬(P ∧ Q)`, `¬¬P`, and negated `Bool` claims say without the `¬` outside.
    fn denied(&mut self, whole: &E, claim: &E, proof: &E, el: &Elab<'_, '_>) -> Result<Option<Vec<(E, E)>>> {
        // Catch `¬Bool::IsTrue(b)` before `Bool::IsTrue` unfolds.
        if let Some(raw_inner) = self.negated_shallow(whole, el)? {
            let raw_inner = el.beta_dag(&raw_inner, false, self.domains)?;
            if let Some(b) = self.signature.unary(&raw_inner, self.signature.is_true) {
                if !self.how.bools { self.saw_bool = true; return Ok(None) }
                if let (Some(bool_id), Some(fls), Some(law)) = (self.signature.bool_ty, self.signature.bool_const(false), self.module.library("std::core::bool", "eq_false_of_not_is_true")) {
                    let eq_claim = Id(Const(bool_id, vec![]).expr(), b.clone(), fls).expr();
                    let eq_proof = self.at_zero(law).apps([b.clone(), proof.clone()]);
                    return Ok(Some(vec![(eq_claim, eq_proof)]))
                }
            }
        }
        let Some(inner) = self.negated(claim, el)? else { return Ok(None) };
        let inner = el.beta_dag(&inner, false, self.domains)?;
        // `¬(b = true)` -> `b = false`; `¬(b = false)` -> `b = true` (including flipped).
        if let Some((b, yes, flipped)) = self.signature.bool_eq(&inner) {
            if !self.how.bools { self.saw_bool = true; return Ok(None) }
            if let (Some(bool_id), Some(tru), Some(fls)) = (self.signature.bool_ty, self.signature.bool_const(true), self.signature.bool_const(false)) {
                let bool_ty = Const(bool_id, vec![]).expr();
                let norm_proof = if flipped {
                    let Some(symm) = self.module.library("std::core::logic", "Eq::symm") else { return Ok(None) };
                    let lit = if yes { tru.clone() } else { fls.clone() };
                    // λ (e: b = lit) => proof(Eq::symm(Bool, b, lit, e))
                    let dom = Id(bool_ty.clone(), b.clone(), lit.clone()).expr();
                    let sym = self.at_zero(symm).apps([bool_ty.clone(), up(b, 1)?, lit, var(0)]);
                    Lam(dom, up(proof, 1)?.app(sym)).expr()
                } else { proof.clone() };
                if yes {
                    if let Some(law) = self.module.library("std::core::bool", "Bool::eq_false_of_not_true") {
                        return Ok(Some(vec![(Id(bool_ty, b.clone(), fls).expr(), self.at_zero(law).apps([b.clone(), norm_proof]))]))
                    }
                } else if let Some(p) = eq_true_of_not_false(self.module, self.signature, b, norm_proof) {
                    return Ok(Some(vec![(Id(bool_ty, b.clone(), tru).expr(), p)]))
                }
            }
        }
        let not = |p: &E| Pi(p.clone(), Empty(L::zero()).expr()).expr();
        let law = |name| self.module.library("std::core::condition", name).map(|id| self.at_zero(id));
        if let Some((p, q)) = self.signature.pair(&inner, self.signature.or) {
            let (Some(left), Some(right)) = (law("Condition::not_left"), law("Condition::not_right")) else { return Ok(None) };
            return Ok(Some([(p, left), (q, right)].map(|(part, law)| (not(part), law.apps([p.clone(), q.clone(), proof.clone()]))).to_vec()))
        }
        if let Some((p, q)) = self.signature.pair(&inner, self.signature.and) {
            let (Some(or), Some(law)) = (self.signature.or, law("Condition::not_both")) else { return Ok(None) };
            let Some(d) = self.decision(p, el)? else { return Ok(None) };
            return Ok(Some(vec![(self.at_zero(or).apps([not(p), not(q)]), law.apps([p.clone(), q.clone(), d, proof.clone()]))]))
        }
        if let Some(p) = self.negated(&inner, el)? {
            let (Some(law), Some(d)) = (law("Condition::not_not"), self.decision(&p, el)?) else { return Ok(None) };
            return Ok(Some(vec![(p.clone(), law.apps([p, d, proof.clone()]))]))
        }
        Ok(None)
    }

    /// `P`, for `¬P` without unfolding `P` itself.
    fn negated_shallow(&self, t: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        if let Some(not_id) = self.module.library("std::core::logic", "Not")
            && let Some(p) = self.signature.unary(t, Some(not_id))
        {
            return Ok(Some(p.clone()))
        }
        Ok(match &**t {
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&el.beta_dag(e, true, &[])?) => Some(p.clone()),
            _ => None,
        })
    }

    /// `P`, for `¬P`.
    fn negated(&self, t: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        let t = el.beta_dag(t, true, self.domains)?;
        Ok(match &*t {
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&el.beta_dag(e, true, &[])?) => Some(p.clone()),
            _ => None,
        })
    }

    fn at_zero(&self, id: u32) -> E { Const(id, vec![L::zero(); usize::from(self.module.arity(id))]).expr() }

    fn at_level(&self, id: u32, level: &L) -> E { Const(id, vec![level.clone(); usize::from(self.module.arity(id))]).expr() }

    /// The instance of `Decide` for a claim about numbers or booleans.
    fn decision(&self, claim: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        let known = |home: &str, name: &str| self.module.library(home, name).map(|id| self.at_zero(id));
        let whole = el.beta_dag(claim, false, self.domains)?;
        if let Some(b) = self.signature.unary(&whole, self.signature.is_true) {
            return Ok(known("std::core::bool", "Decide::bool_dec").map(|law| law.app(b.clone())))
        }
        for (id, name) in [(self.signature.and, "Decide::and_dec"), (self.signature.or, "Decide::or_dec")] {
            let Some((p, q)) = self.signature.pair(&whole, id) else { continue };
            let (Some(law), Some(a), Some(b)) = (known("std::core::bool", name), self.decision(p, el)?, self.decision(q, el)?) else { return Ok(None) };
            return Ok(Some(law.apps([p.clone(), q.clone(), a, b])))
        }
        if let Some(p) = self.negated(&whole, el)? {
            let (Some(law), Some(d)) = (known("std::core::bool", "Decide::not_dec"), self.decision(&p, el)?) else { return Ok(None) };
            return Ok(Some(law.apps([p, d])))
        }
        let t = el.beta_dag(claim, true, self.domains)?;
        let numbers = |a: &E, b: &E, name| Ok(known("std::core::condition", name).map(|law| law.apps([a.clone(), b.clone()])));
        if let Some((a, b)) = self.signature.pair(&t, Some(self.signature.le)) { return numbers(a, b, "Nat::le_decide") }
        if let Some((a, b)) = self.signature.pair(&t, Some(self.signature.lt)) { return numbers(&Succ(a.clone()).expr(), b, "Nat::le_decide") }
        match &*t {
            Id(ty, a, b) if matches!(**ty, Nat) || matches!(*el.beta_dag(ty, true, self.domains)?, Nat) => numbers(a, b, "Nat::eq_decide"),
            Id(ty, a, b) if self.signature.bool_ty.is_some()
                && (matches!(**ty, Const(id, _) if Some(id) == self.signature.bool_ty)
                    || matches!(*el.beta_dag(ty, true, self.domains)?, Const(id, _) if Some(id) == self.signature.bool_ty)) =>
                Ok(known("std::core::bool", "Decide::eq_dec").map(|law| law.apps([a.clone(), b.clone()]))),
            _ => Ok(None),
        }
    }

    /// What a number is in a model that has all of its unknowns.
    fn at(&self, t: &E, model: &Model) -> Option<i128> {
        if let Some(v) = self.valued(t) { return Some(v.value.into()) }
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.add)) { return self.at(a, model)?.checked_add(self.at(b, model)?) }
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.mul)) { return self.at(a, model)?.checked_mul(self.at(b, model)?) }
        match &**t {
            Zero => Some(0),
            NatLit(n) => Some((*n).into()),
            Succ(x) => self.at(x, model)?.checked_add(1),
            Const(i, _) => model.iter().find(|x| x.0 == (FIRST - i) as usize).map(|x| x.1),
            App(f, a) if let ElimNat(_, _, _, b) = &**f && expr_eq_dag(&nat_sub(a.clone(), b.clone()), t) =>
                Some((self.at(a, model)? - self.at(b, model)?).max(0)),
            _ => None,
        }
    }

    /// Whether a relation is seen to be true in a model.
    fn holds(&self, claim: &E, model: &Model) -> Option<bool> {
        let both = |a, b| Some((self.at(a, model)?, self.at(b, model)?));
        if let Some((a, b)) = self.signature.pair(claim, Some(self.signature.le)) { return both(a, b).map(|(a, b)| a <= b) }
        if let Some((a, b)) = self.signature.pair(claim, Some(self.signature.lt)) { return both(a, b).map(|(a, b)| a < b) }
        match &**claim {
            Pi(p, _) => self.holds(p, model).map(|yes| !yes),
            Id(_, a, b) => both(a, b).map(|(a, b)| a == b),
            Empty(_) => Some(false),
            _ => None,
        }
    }

    fn allows(&self, choice: &Choice, model: &Model) -> bool {
        choice.sides.iter().any(|side| side.known.iter().all(|x| self.holds(&x.claim, model) == Some(true))
            && side.choices.iter().all(|c| self.allows(c, model)))
    }

    /// The universe level of `goal` in `self.domains`, without re-checking value subterms.
    fn infer_level(&self, goal: &E) -> k::Result<L> {
        self.sort_level(goal, self.domains, 0)
    }

    fn sort_level(&self, t: &E, domains: &[E], depth: usize) -> k::Result<L> {
        if depth > 64 { return Ok(L::zero()) }
        match &**t {
            Nat => Ok(L::zero()),
            Empty(l) | SEmpty(l) | Unit(l) => Ok(l.clone()),
            Sort(l) => l.succ(),
            Squash(a) | Id(a, ..) | SEq(a, ..) => self.sort_level(a, domains, depth + 1),
            Pi(a, b) | Sigma(a, b) => {
                let l = self.sort_level(a, domains, depth + 1)?;
                let mut inner = domains.to_vec();
                inner.push(a.clone());
                let r = self.sort_level(b, &inner, depth + 1)?;
                Ok(l.max(&r))
            }
            Var(i) => {
                let Some(dom) = domains.len().checked_sub(1 + *i as usize).and_then(|at| domains.get(at)) else {
                    return Ok(L::zero())
                };
                if let Sort(l) = &**dom { return Ok(l.clone()) }
                let scope = needed_scope(domains, &[t]);
                let closed = bind(&scope, t.clone(), true);
                let mut ty = self.env.infer(self.universes, &closed, GAS)?;
                for _ in &scope {
                    let Pi(_, b) = &*ty else { return Ok(L::zero()) };
                    ty = b.clone();
                }
                let ty = self.env.whnf_in(self.universes, &scope, &ty, GAS)?;
                Ok(match &*ty {
                    Sort(l) => l.clone(),
                    _ => L::zero(),
                })
            }
            _ => {
                let (head, args) = t.spine();
                if let Lam(dom, body) = &**head && args.len() == 1 {
                    let mut inner = domains.to_vec();
                    inner.push(dom.clone());
                    return self.sort_level(body, &inner, depth + 1)
                }
                if let Const(id, ls) = &**head {
                    let mut ty = self.env.decl(*id)?.ty.clone();
                    let mut fuel = k::Fuel::new(GAS);
                    if !ls.is_empty() { ty = levels_dag(&mut fuel, &ty, ls)?; }
                    let mut peeled = 0;
                    while peeled < args.len() {
                        if !matches!(&*ty, Pi(..)) && ty.loose_bvars() == 0 {
                            ty = self.env.whnf(self.universes, &ty, SHORT)?;
                        }
                        let Pi(_, rest) = &*ty else { break };
                        ty = rest.clone();
                        peeled += 1;
                    }
                    if peeled == args.len() {
                        if !matches!(&*ty, Sort(_)) && ty.loose_bvars() == 0 {
                            ty = self.env.whnf(self.universes, &ty, SHORT)?;
                        }
                        if let Sort(l) = &*ty { return Ok(l.clone()) }
                    }
                }
                let scope = needed_scope(domains, &[t]);
                let closed = bind(&scope, t.clone(), true);
                let mut ty = self.env.infer(self.universes, &closed, GAS)?;
                for _ in &scope {
                    let Pi(_, b) = &*ty else { return Ok(L::zero()) };
                    ty = b.clone();
                }
                let ty = self.env.whnf_in(self.universes, &scope, &ty, GAS)?;
                Ok(match &*ty {
                    Sort(l) => l.clone(),
                    _ => L::zero(),
                })
            }
        }
    }

    /// Prove the goal from what is known, `under` binders for earlier cases.
    ///
    /// A model of what is known is a counterexample if every choice allows it.
    /// If one doesn't, its cases are next. So the choices that have
    /// nothing to do with the goal are never taken apart.
    fn settle(
        &mut self,
        arena: &mut crate::solve::Arena,
        known: &[Known],
        choices: &[Choice],
        (goal, wanted): (&E, &E),
        under: usize,
    ) -> std::result::Result<Local, Failure> {
        use crate::solve::Node as SN;
        self.cases += 1;
        let (failed, at) = match self.leaf(arena, known, (goal, wanted), under) {
            Err(Failure::Fits(model)) => {
                // Without numbers, any of them can help.
                let at = if model.is_empty() { 0 } else { choices.iter().position(|c| !self.allows(c, &model)).unwrap_or(choices.len()) };
                (Failure::Fits(model), at)
            }
            // Too hard as it is. Knowing which case it is can make it easy.
            Err(Failure::Other(e)) if e.message.starts_with("omega: exhausted fuel") => (Failure::Other(e), 0),
            done => return done,
        };
        let Some(choice) = choices.get(at) else { return Err(failed) };
        if self.cases > CASES { return Err(err(format!("omega: gave up after {CASES} cases")).into()) }
        let (head, sides) = choice.claim.spine();
        let (Const(id, ls), [p, q]) = (&**head, sides.as_slice()) else { return Err(failed) };
        let k::Kind::Ctor { rec, .. } = self.env.decl(id + 1)?.kind else { return Err(failed) };
        let level = match &self.goal_level {
            Some(l) => l.clone(),
            None => {
                let l = self.infer_level(goal)?;
                self.goal_level = Some(l.clone());
                l
            }
        };
        let mut arms = vec![];
        for (case, found) in [p, q].into_iter().zip(&*choice.sides) {
            let mut inside = known.iter().map(|x| Ok(Known { claim: x.claim.clone(), proof: up(&x.proof, 1)? })).collect::<k::Result<Vec<_>>>()?;
            for x in &found.known { inside.push(Known { claim: x.claim.clone(), proof: placed(&x.proof, under)? }) }
            let mut later = vec![];
            for c in &found.choices { later.push(Choice { claim: up(&c.claim, under + 1)?, proof: placed(&c.proof, under)?, sides: c.sides.clone() }) }
            for (i, c) in choices.iter().enumerate() {
                if i != at { later.push(Choice { claim: up(&c.claim, 1)?, proof: up(&c.proof, 1)?, sides: c.sides.clone() }) }
            }
            let proof = self.settle(arena, &inside, &later, (&up(goal, 1)?, wanted), under + 1)?;
            // Then it doesn't matter which case it is.
            if !arena.depends_on(proof, 0, 0)? {
                let zero = arena.put(SN::Zero)?;
                return Ok(arena.sub(proof, zero)?);
            }
            let case_local = arena.proof(self.module, case, &mut Default::default(), 0)?;
            arms.push(arena.put(SN::Lam(case_local, proof))?);
        }
        let mut ls = ls.clone();
        ls.push(level);
        let ls_ids = ls.iter().map(|l| arena.levels.proof_level(l)).collect::<Result<Vec<_>>>()?;
        let ls_list = arena.levels.list(ls_ids)?;
        let rec_head = arena.put(if self.module.recursors.contains_key(&rec) {
            SN::Rec(rec, ls_list)
        } else {
            SN::Global(rec, ls_list)
        })?;
        let mut memo = Default::default();
        let p_local = arena.proof(self.module, p, &mut memo, 0)?;
        let q_local = arena.proof(self.module, q, &mut memo, 0)?;
        let choice_claim_local = arena.proof(self.module, &choice.claim, &mut memo, 0)?;
        let goal_local = arena.proof(self.module, goal, &mut memo, 0)?;
        let shifted_goal = arena.shift(goal_local, 1)?;
        let motive = arena.put(SN::Lam(choice_claim_local, shifted_goal))?;
        let choice_proof_local = arena.proof(self.module, &choice.proof, &mut memo, 0)?;
        let mut out = arena.apply(rec_head, &[p_local, q_local, motive])?;
        out = arena.apply(out, &arms)?;
        Ok(arena.put(SN::App(out, choice_proof_local))?)
    }

    fn leaf(
        &self,
        arena: &mut crate::solve::Arena,
        known: &[Known],
        (orig_goal, goal): (&E, &E),
        under: usize,
    ) -> std::result::Result<Local, Failure> {
        use crate::solve::Node as SN;
        let higher_empty = matches!(&**goal, Empty(l) if *l != L::zero());
        let wanted = if higher_empty { Empty(L::zero()).expr() } else { goal.clone() };
        let mut used = vec![];
        for x in known { mentioned(&x.claim, &mut used) }
        mentioned(&wanted, &mut used);
        let n = used.len();
        let total = n + known.len();
        let leaf_mark = arena.mark();
        let mut plain = Vec::with_capacity(total);
        plain.resize(n, Local::NAT);
        for (i, x) in known.iter().enumerate() {
            plain.push(self.to_arena_claim(arena, &x.claim, &used, i, true)?);
        }
        let plain_goal = self.to_arena_claim(arena, &wanted, &used, known.len(), true)?;
        let proved = if self.how.exact {
            heather_k1_omega::prove_large_in(arena, self.laws, &plain, plain_goal, GAS)
        } else {
            heather_k1_omega::prove_in(arena, self.laws, &plain, plain_goal, GAS)
        };
        match proved {
            Ok(body) => {
                let (telescope, goal_local) = if self.values.is_empty() {
                    (None, plain_goal)
                } else {
                    let mut tele = Vec::with_capacity(total);
                    tele.resize(n, Local::NAT);
                    for (i, x) in known.iter().enumerate() {
                        tele.push(self.to_arena_claim(arena, &x.claim, &used, i, false)?);
                    }
                    let g = self.to_arena_claim(arena, &wanted, &used, known.len(), false)?;
                    (Some(tele), g)
                };
                let (proof, claim, used_vars) = needed_local(
                    arena,
                    body,
                    &plain,
                    telescope.as_deref(),
                    goal_local,
                )?;
                let mut proof_memo = Default::default();
                let proof = if let Some(claim) = claim {
                    self.along_values_local(arena, proof, claim, &mut proof_memo)?
                } else {
                    proof
                };
                let mut kept_args = Vec::with_capacity(used_vars.iter().filter(|&&b| b).count());
                for (j, &u) in used.iter().enumerate() {
                    if !used_vars[j] { continue }
                    let term_local = arena.proof(self.module, &self.unknowns[u].term, &mut proof_memo, 0)?;
                    kept_args.push(arena.shift(term_local, under as u32)?);
                }
                for (i, x) in known.iter().enumerate() {
                    if !used_vars[n + i] { continue }
                    kept_args.push(arena.proof(self.module, &x.proof, &mut proof_memo, 0)?);
                }
                let proof = arena.apply(proof, &kept_args)?;
                if higher_empty {
                    let orig_local = arena.proof(self.module, orig_goal, &mut proof_memo, 0)?;
                    let shifted_orig = arena.shift(orig_local, 1)?;
                    let empty0 = arena.put(SN::Empty(0))?;
                    let motive = arena.put(SN::Lam(empty0, shifted_orig))?;
                    Ok(arena.put(SN::ElimEmpty(motive, proof))?)
                } else {
                    Ok(proof)
                }
            }
            Err(e) => {
                arena.rollback(leaf_mark);
                match e {
                    OmegaError::Unproved(values) => Err(Failure::Fits(values.into_iter().flatten()
                        .filter_map(|(i, x)| used.get(total.checked_sub(1 + i as usize)?).copied().map(|u| (u, x))).collect())),
                    OmegaError::Kernel(e) => Err(e.into()),
                    OmegaError::Fuel => Err(Error::kernel(k::Error::Fuel, "omega: exhausted fuel or structural limit").into()),
                    OmegaError::Overflow => Err(Error::kernel(k::Error::Overflow, "omega: arithmetic overflow").into()),
                    OmegaError::Nonlinear => Err(err("omega: nonlinear Nat multiplication").into()),
                    OmegaError::Unsupported => Err(err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)").into()),
                }
            }
        }
    }
}

/// Mark every binder in `0..scope` (outermost-first) mentioned free in `t`.
fn collect_scope_vars_local(arena: &crate::solve::Arena, t: Local, scope: usize, used: &mut [bool]) {
    if scope == 0 { return }
    let about = arena.about[t.index()];
    if about.loose == 0 { return }
    if (about.free & (1 << 63)) == 0 {
        let mut bits = about.free;
        while bits != 0 {
            let rel = bits.trailing_zeros() as usize;
            if rel >= scope { break }
            used[scope - 1 - rel] = true;
            bits &= bits - 1;
        }
        return;
    }
    let mut seen = heather_k1::hash::HashSet::default();
    let mut stack = vec![(t, 0u32)];
    while let Some((x, depth)) = stack.pop() {
        if arena.about[x.index()].loose <= depth { continue }
        if !seen.insert((x, depth)) { continue }
        match arena.get(x) {
            crate::solve::Node::Var(i) => {
                let rel = (i - depth) as usize;
                if rel < scope { used[scope - 1 - rel] = true; }
            }
            n => {
                let _ = n.map(|child, bind| {
                    stack.push((child, depth + bind));
                    Ok(child)
                });
            }
        }
    }
}

/// Wrap open proof `body` over only the used entries of `plain` (and optional `telescope`
/// when value rewrites apply), returning `(lam_proof, optional_pi_claim, used_mask)`.
fn needed_local(
    arena: &mut crate::solve::Arena,
    body: Local,
    plain: &[Local],
    telescope: Option<&[Local]>,
    goal: Local,
) -> Result<(Local, Option<Local>, Vec<bool>)> {
    use crate::solve::Node as SN;
    let n = plain.len();
    let mut used = vec![false; n];
    collect_scope_vars_local(arena, body, n, &mut used);
    collect_scope_vars_local(arena, goal, n, &mut used);
    for j in (0..n).rev() {
        if used[j] {
            collect_scope_vars_local(arena, plain[j], j, &mut used);
            if let Some(tele) = telescope {
                collect_scope_vars_local(arena, tele[j], j, &mut used);
            }
        }
    }
    let mut pos = vec![0usize; n];
    let mut kept_count = 0usize;
    for j in 0..n {
        if used[j] {
            pos[j] = kept_count;
            kept_count += 1;
        }
    }
    if kept_count == n {
        let mut proof = body;
        for &dom in plain.iter().rev() {
            proof = arena.put(SN::Lam(dom, proof))?;
        }
        let claim = if let Some(tele) = telescope {
            let mut c = goal;
            for &t in tele.iter().rev() {
                c = arena.put(SN::Pi(t, c))?;
            }
            Some(c)
        } else {
            None
        };
        return Ok((proof, claim, used));
    }
    let zero = arena.put(SN::Zero)?;
    let make_map = |arena: &mut crate::solve::Arena, scope: usize, kept_in_scope: usize| -> Result<Vec<Local>> {
        let mut map = Vec::with_capacity(scope);
        for m in 0..scope {
            map.push(if used[m] {
                arena.put(SN::Var((kept_in_scope - 1 - pos[m]) as u32))?
            } else {
                zero
            });
        }
        Ok(map)
    };
    let body_map = make_map(arena, n, kept_count)?;
    debug_assert!(arena.loose(body) <= n as u32);
    let mut new_body = arena.replace_at(body, &body_map, 0)?;
    let mut new_claim = if telescope.is_some() {
        debug_assert!(arena.loose(goal) <= n as u32);
        Some(arena.replace_at(goal, &body_map, 0)?)
    } else {
        None
    };
    for j in (0..n).rev() {
        if !used[j] { continue }
        let k_before = pos[j];
        let (dom, shown) = if k_before == j {
            (plain[j], telescope.map(|tele| tele[j]))
        } else {
            let sub_map = make_map(arena, j, k_before)?;
            debug_assert!(arena.loose(plain[j]) <= j as u32);
            let dom = arena.replace_at(plain[j], &sub_map, 0)?;
            let shown = if let Some(tele) = telescope {
                debug_assert!(arena.loose(tele[j]) <= j as u32);
                Some(arena.replace_at(tele[j], &sub_map, 0)?)
            } else {
                None
            };
            (dom, shown)
        };
        new_body = arena.put(SN::Lam(dom, new_body))?;
        if let (Some(shown), Some(claim)) = (shown, new_claim) {
            new_claim = Some(arena.put(SN::Pi(shown, claim))?);
        }
    }
    Ok((new_body, new_claim, used))
}

/// A proof read outside of a case, `under` earlier ones and its own binder.
fn placed(t: &E, under: usize) -> k::Result<E> {
    fn case(t: &E, depth: usize, memo: &mut heather_k1::hash::HashMap<(*const k::Node, usize), E>) -> k::Result<E> {
        if matches!(**t, Const(CASE, _)) { return Ok(var(depth)) }
        let key = (std::ptr::from_ref(&**t), depth);
        if let Some(hit) = memo.get(&key) { return Ok(hit.clone()) }
        let out = t.map(&mut (), |_, x, d| case(x, depth + d as usize, memo), |_, l| Ok(l.clone()))?.expr();
        memo.insert(key, out.clone());
        Ok(out)
    }
    case(&up(t, under + 1)?, 0, &mut Default::default())
}

/// The unknowns in a relation, in order.
fn mentioned(t: &E, out: &mut Vec<usize>) {
    fn go(t: &E, out: &mut Vec<usize>, seen: &mut heather_k1::hash::HashSet<*const k::Node>) {
        if !seen.insert(std::ptr::from_ref(&**t)) { return }
        if let Const(i, ls) = &**t && ls.is_empty() && *i > FIRST - (1 << 20) {
            let i = (FIRST - i) as usize;
            if !out.contains(&i) { out.push(i) }
            return
        }
        for_children(t, |x, _| go(x, out, seen));
    }
    go(t, out, &mut Default::default());
}

/// The relation with variables for the unknowns, under `depth` more binders.
fn numbered(t: &E, used: &[usize], depth: usize) -> k::Result<E> {
    fn go(t: &E, used: &[usize], depth: usize, memo: &mut heather_k1::hash::HashMap<(*const k::Node, usize), E>) -> k::Result<E> {
        if let Const(i, _) = **t && let Some(at) = used.iter().position(|&u| u == (FIRST - i) as usize) {
            return Ok(var(depth + used.len() - 1 - at))
        }
        let key = (std::ptr::from_ref(&**t), depth);
        if let Some(hit) = memo.get(&key) { return Ok(hit.clone()) }
        let out = t.map(&mut (), |_, x, d| go(x, used, depth + d as usize, memo), |_, l| Ok(l.clone()))?.expr();
        memo.insert(key, out.clone());
        Ok(out)
    }
    go(t, used, depth, &mut Default::default())
}

fn applied(rule: &Rule, t: &E, proof: Option<&E>) -> Result<Option<(E, E)>> {
    let known = rule.params - usize::from(rule.kind != Use::Term);
    let mut found = Match { args: vec![None; known], levels: vec![None; rule.levels] };
    if !found.matches(&rule.trigger, t, known) { return Ok(None) }
    let (Some(mut args), Some(levels)) = (found.args.into_iter().collect::<Option<Vec<_>>>(), found.levels.into_iter().collect::<Option<Vec<_>>>())
        else { return Ok(None) };
    if rule.kind == Use::Assumption { args.extend(proof.cloned()) }
    let mut fuel = k::Fuel::new(GAS);
    let claim = levels_dag(&mut fuel, &rule.claim, &levels)?;
    Ok(Some((replace_dag(&mut fuel, &claim, &args, 0, 0)?, Const(rule.id, levels).expr().apps(args))))
}

fn is_atomic_nat(signature: Signature, t: &E) -> bool {
    match &**t {
        Id(ty, ..) => matches!(**ty, Nat),
        _ => signature.pair(t, Some(signature.le)).is_some() || signature.pair(t, Some(signature.lt)).is_some(),
    }
}

impl Elab<'_, '_> {
    /// Prove a goal that needs to know more about its terms than arithmetic.
    pub(super) fn omega_facts(&mut self, goal: &E, domains: &[E]) -> Result<Local> {
        self.module.reads.borrow_mut().record_table("omega");
        let ids = self.module.facts();
        self.module.settled()?;
        let signature = Signature::of(self.module).ok_or_else(|| err(super::super::omega::MISSING_ARITHMETIC))?;
        let rules = {
            let _s = trace::span("omega:rules", None, String::new);
            let mut cache = self.state().omega_rules.borrow_mut();
            let mut rules = Vec::with_capacity(ids.len());
            for id in ids {
                if let Some(rule) = cache.get(&id) {
                    rules.push(std::sync::Arc::clone(rule));
                    continue;
                }
                let db = self.module.db.borrow();
                let ty = db.export(db.decl_type(id)?)?;
                drop(db);
                let rule = std::sync::Arc::new(signature.rule(id, usize::from(self.module.arity(id)), &ty)?);
                cache.insert(id, std::sync::Arc::clone(&rule));
                rules.push(rule);
            }
            rules
        };
        self.solve_goal(goal, &rules, signature, domains, 0)
    }

    /// Push a local assumption onto both `domains` and `self.ctx` while `f` runs.
    fn under_domain<T>(
        &mut self, domains: &[E], dom: E, f: impl FnOnce(&mut Self, &[E]) -> Result<T>,
    ) -> Result<T> {
        let local = self.a.proof(self.module, &dom, &mut Default::default(), 0)?;
        let mut inner = domains.to_vec();
        inner.push(dom);
        self.ctx.push((None, local));
        let res = f(self, &inner);
        self.ctx.pop();
        res
    }

    fn const_at(&self, id: u32, level: &L) -> E {
        Const(id, vec![level.clone(); usize::from(self.module.arity(id))]).expr()
    }

    /// DAG-preserving weak-head reduction for `omega` terms without re-typechecking `domains` or `MkSquash` proofs.
    pub(crate) fn beta_dag(&self, t: &E, arithmetic: bool, domains: &[E]) -> Result<E> {
        self.beta_dag_budget(t, arithmetic, domains, GAS)
    }

    /// Like `beta_dag`, with an explicit fuel budget for speculative reduction.
    pub(crate) fn beta_dag_budget(&self, t: &E, arithmetic: bool, _domains: &[E], budget: u64) -> Result<E> {
        use heather_k1_tactics::KernelEnv;
        let state = self.state();
        let mut fuel = k::Fuel::new(budget);
        let mut args = vec![];
        let mut head = t.clone();
        loop {
            fuel.tick()?;
            match &*head {
                App(f, x) => { args.push(x.clone()); head = f.clone(); }
                Lam(_, _) if !args.is_empty() => {
                    let mut inner = &head;
                    let mut batch = Vec::new();
                    while let Lam(_, b) = &**inner && let Some(arg) = args.pop() {
                        batch.push(arg);
                        inner = b;
                    }
                    head = replace_dag(&mut fuel, inner, &batch, 0, 0)?;
                }
                Const(id, ls) if arithmetic => {
                    if state.omega.as_ref().is_some_and(|o| o.ops().contains(id)) { break }
                    let entry = self.module.decl(*id)?;
                    let Kind::Def(body) = &entry.kind else { break };
                    let mut inner = body;
                    let mut batch = Vec::new();
                    while let Lam(_, b) = &**inner && let Some(arg) = args.pop() {
                        batch.push(arg);
                        inner = b;
                    }
                    let inst = levels_dag(&mut fuel, inner, ls)?;
                    head = if batch.is_empty() { inst } else { replace_dag(&mut fuel, &inst, &batch, 0, 0)? };
                }
                _ => break,
            }
        }
        let reduce = arithmetic && (matches!(*head, ElimNat(..) | Fst(_) | Snd(_) | J(..))
            || matches!(&*head, Const(i, _) if self.module.recursors.contains_key(i)));
        let term = head.apps(args.into_iter().rev());
        if reduce {
            let ops = state.omega.as_ref().map(NatPrelude::ops);
            whnf_dag(self.module, &term, &mut fuel, ops.as_ref()).map_err(Into::into)
        } else { Ok(term) }
    }

    /// `P`, for `¬P` without unfolding `P` itself.
    fn shallow_negation(&self, t: &E, signature: Signature) -> Result<Option<E>> {
        if let Some(not_id) = self.module.library("std::core::logic", "Not")
            && let Some(p) = signature.unary(t, Some(not_id))
        {
            return Ok(Some(p.clone()))
        }
        Ok(match &**t {
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&self.beta_dag(e, true, &[])?) => Some(p.clone()),
            _ => None,
        })
    }

    /// Fast path and `std::num::nat`-only fallback for `Nat::le_bool`/`Nat::eq_bool` without requiring `std::core::condition`.
    fn decide_nat_bit(&self, bit: &E, signature: Signature) -> Option<(E, E, L)> {
        let leb = self.module.library("std::num::nat", "Nat::le_bool");
        if let Some((a, b)) = signature.pair(bit, leb) {
            let claim = Const(signature.le, vec![]).expr().apps([a.clone(), b.clone()]);
            if let Some(inst) = self.module.library("std::core::condition", "Nat::le_decide") {
                return Some((claim, self.const_at(inst, &L::zero()).apps([a.clone(), b.clone()]), L::zero()))
            }
            let decide_id = self.module.library("std::core::bool", "Decide")?;
            let mk = self.module.families.get(&decide_id)?.first_ctor;
            let dec_fn = self.module.library("std::num::nat", "le_decb")?;
            let refl_fn = self.module.library("std::num::nat", "leb_reflects")?;
            let dec = self.const_at(mk, &L::zero()).apps([
                claim.clone(),
                self.const_at(dec_fn, &L::zero()).apps([a.clone(), b.clone()]),
                bit.clone(),
                self.const_at(refl_fn, &L::zero()).apps([a.clone(), b.clone()]),
            ]);
            return Some((claim, dec, L::zero()))
        }
        let same = self.module.library("std::num::nat", "Nat::eq_bool");
        if let Some((a, b)) = signature.pair(bit, same) {
            let claim = Id(Nat.expr(), a.clone(), b.clone()).expr();
            if let Some(inst) = self.module.library("std::core::condition", "Nat::eq_decide") {
                return Some((claim, self.const_at(inst, &L::zero()).apps([a.clone(), b.clone()]), L::zero()))
            }
            let decide_id = self.module.library("std::core::bool", "Decide")?;
            let mk = self.module.families.get(&decide_id)?.first_ctor;
            let dec_fn = self.module.library("std::num::nat", "eq_dec")?;
            let refl_fn = self.module.library("std::num::nat", "same_reflects")?;
            let dec = self.const_at(mk, &L::zero()).apps([
                claim.clone(),
                self.const_at(dec_fn, &L::zero()).apps([a.clone(), b.clone()]),
                bit.clone(),
                self.const_at(refl_fn, &L::zero()).apps([a.clone(), b.clone()]),
            ]);
            return Some((claim, dec, L::zero()))
        }
        None
    }

    fn classify_bit(&mut self, bit: &E, signature: Signature, domains: &[E]) -> Result<Option<BitShape>> {
        self.classify_bit_at(bit, signature, domains, true)
    }

    fn classify_bit_at(&mut self, bit: &E, signature: Signature, domains: &[E], can_canon: bool) -> Result<Option<BitShape>> {
        let bit = self.beta_dag(bit, false, domains)?;
        if let Some(v) = signature.bool_lit(&bit) { return Ok(Some(BitShape::Literal(v))) }
        if let Some(a) = signature.unary(&bit, signature.bool_not) { return Ok(Some(BitShape::Not(a.clone()))) }
        if let Some((a, b)) = signature.pair(&bit, signature.bool_and) { return Ok(Some(BitShape::And(a.clone(), b.clone()))) }
        if let Some((a, b)) = signature.pair(&bit, signature.bool_or) { return Ok(Some(BitShape::Or(a.clone(), b.clone()))) }
        if let Some((a, then)) = signature.pair(&bit, signature.also) { return Ok(Some(BitShape::Also(a.clone(), then.clone()))) }
        if let Some((a, then)) = signature.pair(&bit, signature.unless) { return Ok(Some(BitShape::Unless(a.clone(), then.clone()))) }
        if let Some((claim, dec, lvl)) = self.decide_nat_bit(&bit, signature) {
            return Ok(Some(BitShape::Decided(claim, dec, lvl)))
        }
        let Const(head_id, _) = **bit.spine().0 else { return Ok(None) };
        if !self.module.may_classify_bit(head_id) { return Ok(None) }
        enum Found { Decided(E, E, L), Canon(E), None }
        let found = self.peeked(|el| {
            let local_bit = el.a.proof(el.module, &bit, &mut Default::default(), 0)?;
            let mut hit = el.decided_by(local_bit, 0)?;
            let mut canon = local_bit;
            if hit.is_none() && can_canon {
                canon = el.canonical_bit(local_bit, 0)?;
                if canon != local_bit { hit = el.decided_by(canon, 0)?; }
            }
            if let Some((claim_local, dec_local)) = hit {
                let level_id = el.carrier_level(claim_local, 0)?;
                el.a.levels.settle(level_id)?;
                let lvl = el.a.levels.tactic_level(level_id)?;
                let claim = el.kernel_term(claim_local)?;
                let dec = el.kernel_term(dec_local)?;
                return Ok(Found::Decided(claim, dec, lvl))
            }
            if can_canon && canon != local_bit {
                let canon_k = el.kernel_term(canon)?;
                return Ok(Found::Canon(canon_k))
            }
            Ok(Found::None)
        });
        match found {
            Ok(Found::Decided(claim, dec, lvl)) => {
                // Skip trivial circular reflections (`b = true` or `Bool::IsTrue(b)`).
                if signature.unary(&claim, signature.is_true).is_some_and(|u| expr_eq_dag(u, &bit))
                    || matches!(&*claim, Id(_, l, r) if expr_eq_dag(l, &bit) && signature.bool_lit(r) == Some(true))
                {
                    return Ok(None)
                }
                Ok(Some(BitShape::Decided(claim, dec, lvl)))
            }
            Ok(Found::Canon(canon_k)) => self.classify_bit_at(&canon_k, signature, domains, false),
            Ok(Found::None) => Ok(None),
            Err(e) if e.is_resource_error() || e.wants_more() => Err(e),
            Err(_) => Ok(None),
        }
    }

    fn local_expr(&mut self, e: &E) -> Result<Local> {
        self.a.proof(self.module, e, &mut Default::default(), 0)
    }

    fn apply_local_k(&mut self, head: &E, args: &[Local]) -> Result<Local> {
        let h = self.local_expr(head)?;
        self.a.apply(h, args)
    }

    #[allow(clippy::too_many_arguments)]
    fn solve_bool_shape(
        &mut self, shape: BitShape, bit: &E, yes: bool, bool_ty: &E,
        rules: &[std::sync::Arc<Rule>], signature: Signature, domains: &[E], depth: usize,
    ) -> Result<Local> {
        use crate::solve::Node as SN;
        let tru = signature.bool_const(true).ok_or_else(|| err("omega: missing Bool::true"))?;
        let fls = signature.bool_const(false).ok_or_else(|| err("omega: missing Bool::false"))?;
        let eq_bool = |x: &E, v: bool| Id(bool_ty.clone(), x.clone(), if v { tru.clone() } else { fls.clone() }).expr();
        match shape {
            BitShape::Literal(v) if v == yes => {
                let refl = Refl(bool_ty.clone(), bit.clone()).expr();
                self.local_expr(&refl)
            }
            BitShape::Literal(_) => {
                let target = eq_bool(bit, yes);
                let absurd = self.with_facts(&Empty(L::zero()).expr(), rules, signature, domains)?;
                let target_l = self.local_expr(&target)?;
                let shifted = self.a.shift(target_l, 1)?;
                let empty0 = self.a.put(SN::Empty(0))?;
                let motive = self.a.put(SN::Lam(empty0, shifted))?;
                self.a.put(SN::ElimEmpty(motive, absurd))
            }
            BitShape::Decided(claim, dec, lvl) => {
                if yes {
                    if signature.pair(&claim, signature.or).is_some()
                        && let Some(wrapper) = eq_true_of_not_false_fn(self.module, signature, bit)
                    {
                        let hyp = eq_bool(bit, false);
                        let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                            el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                        })?;
                        let hyp_l = self.local_expr(&hyp)?;
                        let lam = self.a.put(SN::Lam(hyp_l, absurd))?;
                        return self.apply_local_k(&wrapper, &[lam]);
                    }
                    let id = self.module.library("std::core::bool", "Decide::bit_of")
                        .ok_or_else(|| err("omega: missing Decide::bit_of"))?;
                    let p = self.solve_goal(&claim, rules, signature, domains, depth)?;
                    let head = self.const_at(id, &lvl).apps([claim, dec]);
                    self.apply_local_k(&head, &[p])
                } else {
                    let id = self.module.library("std::core::bool", "Decide::bit_of_not")
                        .ok_or_else(|| err("omega: missing Decide::bit_of_not"))?;
                    let neg = Pi(claim.clone(), Empty(L::zero()).expr()).expr();
                    let np = self.solve_goal(&neg, rules, signature, domains, depth)?;
                    let head = self.const_at(id, &lvl).apps([claim, dec]);
                    self.apply_local_k(&head, &[np])
                }
            }
            BitShape::Not(a) => {
                let not_id = signature.bool_not.ok_or_else(|| err("omega: missing Bool::not"))?;
                let symm_id = self.module.library("std::core::logic", "Eq::symm")
                    .ok_or_else(|| err("omega: missing Eq::symm"))?;
                let pa = self.solve_goal(&eq_bool(&a, !yes), rules, signature, domains, depth)?;
                let (from, to) = if yes { (fls, tru) } else { (tru, fls) };
                let symm_head = self.const_at(symm_id, &L::zero()).apps([bool_ty.clone(), a, from.clone()]);
                let symm = self.apply_local_k(&symm_head, &[pa])?;
                let motive = Lam(bool_ty.clone(), Lam(
                    Id(bool_ty.clone(), from, var(0)).expr(),
                    Id(bool_ty.clone(), Const(not_id, vec![]).expr().app(var(1)), to.clone()).expr(),
                ).expr()).expr();
                let motive_l = self.local_expr(&motive)?;
                let refl_l = self.local_expr(&Refl(bool_ty.clone(), to).expr())?;
                self.a.put(SN::J(motive_l, refl_l, symm))
            }
            BitShape::And(a, b) if yes => {
                let law = self.module.library("std::core::bool", "Bool::and_true_of")
                    .ok_or_else(|| err("omega: missing Bool::and_true_of"))?;
                let pa = self.solve_goal(&eq_bool(&a, true), rules, signature, domains, depth)?;
                let pb = self.solve_goal(&eq_bool(&b, true), rules, signature, domains, depth)?;
                let head = self.const_at(law, &L::zero()).apps([a, b]);
                self.apply_local_k(&head, &[pa, pb])
            }
            BitShape::And(..) => {
                let law = self.module.library("std::core::bool", "Bool::eq_false_of_not_true")
                    .ok_or_else(|| err("omega: missing Bool::eq_false_of_not_true"))?;
                let hyp = eq_bool(bit, true);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                let hyp_l = self.local_expr(&hyp)?;
                let lam = self.a.put(SN::Lam(hyp_l, absurd))?;
                let head = self.const_at(law, &L::zero()).app(bit.clone());
                self.apply_local_k(&head, &[lam])
            }
            BitShape::Or(a, b) if !yes => {
                let law = self.module.library("std::core::bool", "Bool::or_false_of")
                    .ok_or_else(|| err("omega: missing Bool::or_false_of"))?;
                let pa = self.solve_goal(&eq_bool(&a, false), rules, signature, domains, depth)?;
                let pb = self.solve_goal(&eq_bool(&b, false), rules, signature, domains, depth)?;
                let head = self.const_at(law, &L::zero()).apps([a, b]);
                self.apply_local_k(&head, &[pa, pb])
            }
            BitShape::Or(..) => {
                let hyp = eq_bool(bit, false);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                let wrapper = eq_true_of_not_false_fn(self.module, signature, bit)
                    .ok_or_else(|| err("omega: missing Bool recursor"))?;
                let hyp_l = self.local_expr(&hyp)?;
                let lam = self.a.put(SN::Lam(hyp_l, absurd))?;
                self.apply_local_k(&wrapper, &[lam])
            }
            BitShape::Also(a, then) if yes => {
                let law = self.module.library("std::core::condition", "Condition::also_yes")
                    .ok_or_else(|| err("omega: missing Condition::also_yes"))?;
                let h = self.solve_goal(&eq_bool(&a, true), rules, signature, domains, depth)?;
                let h_expr = self.a.kernel_expr(h, &mut Default::default(), 0)?;
                let right_b = self.beta_dag(&then.app(h_expr), false, domains)?;
                let holds = self.solve_goal(&eq_bool(&right_b, true), rules, signature, domains, depth)?;
                let head = self.const_at(law, &L::zero()).apps([a, then]);
                self.apply_local_k(&head, &[h, holds])
            }
            BitShape::Also(..) => {
                let law = self.module.library("std::core::bool", "Bool::eq_false_of_not_true")
                    .ok_or_else(|| err("omega: missing Bool::eq_false_of_not_true"))?;
                let hyp = eq_bool(bit, true);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                let hyp_l = self.local_expr(&hyp)?;
                let lam = self.a.put(SN::Lam(hyp_l, absurd))?;
                let head = self.const_at(law, &L::zero()).app(bit.clone());
                self.apply_local_k(&head, &[lam])
            }
            BitShape::Unless(..) if yes => {
                let hyp = eq_bool(bit, false);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                let wrapper = eq_true_of_not_false_fn(self.module, signature, bit)
                    .ok_or_else(|| err("omega: missing Bool recursor"))?;
                let hyp_l = self.local_expr(&hyp)?;
                let lam = self.a.put(SN::Lam(hyp_l, absurd))?;
                self.apply_local_k(&wrapper, &[lam])
            }
            BitShape::Unless(..) => Err(err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)")),
        }
    }

    fn solve_goal(&mut self, goal: &E, rules: &[std::sync::Arc<Rule>], signature: Signature, domains: &[E], depth: usize) -> Result<Local> {
        use crate::solve::Node as SN;
        if depth >= READ_DEPTH {
            let shown = self.stated(goal, domains)?;
            return self.with_facts(&shown, rules, signature, domains)
        }
        let whole = self.beta_dag(goal, false, domains)?;
        // Catch `Bool::IsTrue(b)` before `stated` unfolds it to a `Bool::rec` over `Unit`/`Empty`.
        if let Some(b) = signature.unary(&whole, signature.is_true)
            && let (Some(bool_id), Some(tru), Some(law)) = (signature.bool_ty, signature.bool_const(true), self.module.library("std::core::bool", "Bool::is_true_of_eq"))
        {
            let eq_goal = Id(Const(bool_id, vec![]).expr(), b.clone(), tru).expr();
            let eq_proof = self.solve_goal(&eq_goal, rules, signature, domains, depth + 1)?;
            let head = self.const_at(law, &L::zero()).app(b.clone());
            return self.apply_local_k(&head, &[eq_proof]);
        }
        if let Some((p, q)) = signature.pair(&whole, signature.and)
            && let Some(and_id) = signature.and
            && let Some(family) = self.module.families.get(&and_id)
            && let Const(_, ls) = &**whole.spine().0
        {
            let pa = self.solve_goal(p, rules, signature, domains, depth + 1)?;
            let pb = self.solve_goal(q, rules, signature, domains, depth + 1)?;
            let head = Const(family.first_ctor, ls.clone()).expr().apps([p.clone(), q.clone()]);
            return self.apply_local_k(&head, &[pa, pb]);
        }
        // Catch `¬Bool::IsTrue(b)` before `stated` unfolds `Bool::IsTrue`.
        if let Some(p) = self.shallow_negation(&whole, signature)? {
            let p_whole = self.beta_dag(&p, false, domains)?;
            if signature.unary(&p_whole, signature.is_true).is_some() {
                let absurd = self.under_domain(domains, p.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth + 1)
                })?;
                let p_l = self.local_expr(&p)?;
                return self.a.put(SN::Lam(p_l, absurd));
            }
        }
        let shown = self.stated(goal, domains)?;
        // Reflect `Id(Bool, ...)` before `Use::Goal` rules (which can match any `Bool` equality,
        // e.g. `bit_equal_if`), falling back to `Use::Goal` if reflection does not apply or fails.
        let mut bool_err = None;
        if let Id(ty, lhs, rhs) = &*shown && signature.bool_ty.is_some()
            && matches!(**ty, Const(id, _) if Some(id) == signature.bool_ty)
        {
            if let (Some(a), Some(b)) = (signature.bool_lit(lhs), signature.bool_lit(rhs)) {
                if a == b { return self.local_expr(&Refl(ty.clone(), lhs.clone()).expr()) }
                match self.with_facts(&Empty(L::zero()).expr(), rules, signature, domains) {
                    Ok(absurd) => {
                        let shown_l = self.local_expr(&shown)?;
                        let shifted = self.a.shift(shown_l, 1)?;
                        let empty0 = self.a.put(SN::Empty(0))?;
                        let motive = self.a.put(SN::Lam(empty0, shifted))?;
                        return self.a.put(SN::ElimEmpty(motive, absurd));
                    }
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(e) => bool_err = Some(e),
                }
            } else if let Some((bit, yes, flipped)) = signature.bool_eq(&shown)
                && let Some(shape) = self.classify_bit(bit, signature, domains)?
            {
                match self.solve_bool_shape(shape, bit, yes, ty, rules, signature, domains, depth + 1) {
                    Ok(proof) => {
                        if !flipped { return Ok(proof) }
                        if let Some(symm) = self.module.library("std::core::logic", "Eq::symm")
                            && let Some(lit) = signature.bool_const(yes)
                        {
                            let head = self.const_at(symm, &L::zero()).apps([ty.clone(), bit.clone(), lit]);
                            return self.apply_local_k(&head, &[proof]);
                        }
                    }
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(e) => bool_err = Some(e),
                }
            }
        }
        // An equality of words is one of the numbers they hold.
        let shown_head = constant(&shown);
        for rule in rules.iter().filter(|r| r.kind == Use::Goal) {
            if rule.head.is_some() && rule.head != shown_head { continue }
            if let Some((claim, proof)) = applied(rule, &shown, None)? {
                match self.solve_goal(&claim, rules, signature, domains, depth + 1) {
                    Ok(known) => return self.apply_local_k(&proof, &[known]),
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(e) => return Err(bool_err.unwrap_or(e)),
                }
            }
        }
        if let Some(e) = bool_err { return Err(e) }
        // To refute a compound, `Bool`, or rule-handled proposition, assume it and prove `Empty`.
        let neg_hyp = if let Some(p) = self.shallow_negation(&whole, signature)? {
            Some(p)
        } else if let Pi(p, e) = &*shown && never(e) {
            Some(p.clone())
        } else {
            None
        };
        if let Some(p) = neg_hyp {
            let p_beta = self.beta_dag(&p, true, domains)?;
            if !is_atomic_nat(signature, &p_beta) {
                let p_whole = self.beta_dag(&p, false, domains)?;
                let p_stated = self.stated(&p, domains)?;
                let worth_refuting = signature.pair(&p_whole, signature.and).is_some()
                    || signature.pair(&p_whole, signature.or).is_some()
                    || signature.unary(&p_whole, signature.is_true).is_some()
                    || signature.bool_eq(&p_stated).is_some()
                    || self.shallow_negation(&p_whole, signature)?.is_some()
                    || rules.iter().any(|r| r.kind == Use::Assumption || r.kind == Use::Goal);
                if worth_refuting {
                    let absurd = self.under_domain(domains, p.clone(), |el, inner| {
                        el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth + 1)
                    })?;
                    let p_l = self.local_expr(&p)?;
                    return self.a.put(SN::Lam(p_l, absurd));
                }
            }
        }
        self.with_facts(&shown, rules, signature, domains)
    }

    /// A proposition without names for it or for the type of an equality.
    fn stated(&self, t: &E, domains: &[E]) -> Result<E> {
        let t = self.beta_dag(t, true, domains)?;
        Ok(match &*t {
            Id(ty, a, b) => Id(self.beta_dag(ty, true, &[])?, a.clone(), b.clone()).expr(),
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&self.beta_dag(e, true, &[])?) =>
                Pi(self.stated(p, domains)?, Empty(L::zero()).expr()).expr(),
            _ => t,
        })
    }

    fn with_facts(&mut self, goal: &E, rules: &[std::sync::Arc<Rule>], signature: Signature, domains: &[E]) -> Result<Local> {
        let (mut how, mut more, mut read) = (How::default(), How::default(), None);
        let mut found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
        if self.one_try { return found }
        let retryable = |r: &Result<Local>| r.as_ref().is_err_and(|e| !e.wants_more());
        // A fact can link the others to the goal, and numbers that break them
        // are no counterexample. Neither are numbers for which a literal would
        // have another value.
        if more.all && retryable(&found) {
            how.all = true;
            found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
        }
        if more.bools && retryable(&found) {
            how.bools = true;
            how.all = false;
            more.all = false;
            read = None;
            found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
            if more.all && retryable(&found) {
                how.all = true;
                found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
            }
        }
        if more.exact && retryable(&found) {
            how.exact = true;
            found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
        }
        found
    }

    /// `more` says what else could help if this fails. The assumptions are only
    /// read if `read` doesn't have them.
    #[allow(clippy::too_many_arguments)]
    fn with_assumptions(&mut self, goal: &E, rules: &[std::sync::Arc<Rule>], signature: Signature, domains: &[E], how: How, more: &mut How, read: &mut Option<Read>) -> Result<Local> {
        let compare = self.module.library("std::num::nat", "le_of_leb");
        let [large_power, power_gap] = ["large_power", "power_gap"].map(|n| self.module.library("std::num::facts", &format!("Nat::{n}")));
        let pow = self.module.library("std::num::nat", "pow");
        let power = |t: &E| match signature.pair(t, pow) {
            Some((b, n)) if matches!(**b, NatLit(2)) => if let NatLit(n) = **n { Some(n) } else { None },
            _ => None,
        };
        let module = self.module;
        let state = module.tactics.as_ref().unwrap();
        let Some(laws) = state.omega.as_ref() else {
            module.asked.set(true);
            return Err(err("omega needs Nat arithmetic"));
        };
        let env: &dyn heather_k1_tactics::KernelEnv = module;
        let pending_empty = state.pending.is_empty();
        let universes = self.a.levels.tactic_params();
        let fields = signature.and.map_or([None; 2], |id| [0, 1].map(|i| {
            (0..).map_while(|n| env.decl(id + n).ok().map(|d| (id + n, d)))
                .find(|(_, d)| matches!(d.kind, k::Kind::StructProj { field, .. } if field == i)).map(|(id, _)| id)
        }));
        let mut p = Problem {
            laws, env, signature, rules, domains, universes,
            unknowns: vec![], by_stripped: Default::default(), by_head: Default::default(),
            pred_kind: Default::default(), irrel_masks: Default::default(), pending_empty,
            values: vec![], module, fields, cases: 0, how, goal_level: None, saw_bool: false,
        };
        let unsupported = || err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)");
        let mut deferred = false;
        let (mut assumed, wanted) = {
            let _s = trace::span("omega:read", None, String::new);
            if let Some(read) = read {
                (p.unknowns, p.by_stripped, p.by_head, p.values, p.saw_bool) = (
                    read.unknowns.clone(), read.by_stripped.clone(), read.by_head.clone(),
                    read.values.clone(), read.saw_bool,
                );
                let wanted = match &read.wanted { Some(x) => x.clone(), None => p.relation(goal, self)?.ok_or_else(unsupported)? };
                (read.assumed.clone(), wanted)
            } else {
                let cached = if pending_empty { self.read_before.borrow().best_prefix(domains, universes) } else { None };
                let cached_len = cached.as_ref().map_or(0, |c| c.domains.len());
                let (mut assumed, mut done, mut saw_bool_at) = match cached {
                    Some(c) => c.load_into(&mut p, domains.len(), how.bools)?,
                    None => (vec![], vec![false; domains.len()], vec![false; domains.len()]),
                };
                let wanted = p.relation(goal, self)?.ok_or_else(unsupported)?;
                let keep = if !self.one_try && !self.guessing_kept && !how.all && !matches!(&*wanted, Empty(_)) {
                    let mut goal_u = vec![];
                    mentioned(&wanted, &mut goal_u);
                    let mut seeds: Vec<&E> = vec![goal];
                    for &i in &goal_u {
                        seeds.push(&p.unknowns[i].term);
                        if let Some(r) = &p.unknowns[i].reduced { seeds.push(r); }
                    }
                    let (mask, _) = variable_cone(domains, &seeds);
                    Some(mask)
                } else {
                    None
                };
                let mut any_new = false;
                for (level, t) in domains.iter().enumerate() {
                    if done[level] { continue }
                    if matches!(**t, Nat | Sort(_)) { done[level] = true; continue }
                    if let Some(mask) = &keep && !mask[level] {
                        deferred = true;
                        continue
                    }
                    let by = domains.len() - level;
                    let mut r = Reading::default();
                    let prev_bool = p.saw_bool;
                    p.saw_bool = false;
                    let ok = p.read(&up(t, by)?, &var(by - 1), &mut r, self)?;
                    let hit_bool = p.saw_bool;
                    p.saw_bool |= prev_bool;
                    if ok { assumed.push(r) }
                    if !how.bools { saw_bool_at[level] = hit_bool; }
                    done[level] = true;
                    any_new = true;
                }
                if !how.bools && pending_empty && (cached_len < domains.len() || any_new) {
                    self.read_before.borrow_mut().record(CachedRead {
                        domains: domains.to_vec(),
                        universes,
                        done,
                        saw_bool_at,
                        unknowns: p.unknowns.clone(),
                        by_stripped: p.by_stripped.clone(),
                        by_head: p.by_head.clone(),
                        values: p.values.clone(),
                        assumed: assumed.clone(),
                        saw_bool: p.saw_bool,
                    });
                }
                (assumed, wanted)
            }
        };
        if !deferred {
            *read = Some(Read {
                unknowns: p.unknowns.clone(),
                by_stripped: p.by_stripped.clone(),
                by_head: p.by_head.clone(),
                values: p.values.clone(),
                assumed: assumed.clone(),
                wanted: Some(wanted.clone()),
                saw_bool: p.saw_bool,
            });
        }
        let (mut known, mut choices) = (vec![], vec![]);
        let (mut live, mut fired, mut fired_total) = (vec![], vec![], 0usize);
        mentioned(&wanted, &mut live);
        let all = how.all || matches!(&*wanted, Empty(_));
        {
            let _s = trace::span("omega:rounds", None, String::new);
            for _ in 0..ROUNDS {
                let before = (live.len(), assumed.len(), fired_total);
                assumed.retain_mut(|r| {
                    if !all && !r.unknowns.is_empty() && !r.unknowns.iter().any(|u| live.contains(u)) { return true }
                    known.append(&mut r.known);
                    choices.append(&mut r.choices);
                    for u in std::mem::take(&mut r.unknowns) { if !live.contains(&u) { live.push(u) } }
                    false
                });
                let mut idx = 0;
                while idx < live.len() && fired_total < ROUNDS {
                    let u = live[idx];
                    if fired.len() <= u { fired.resize(u + 1, 0); }
                    let total = 1 + p.unknowns[u].aliases.len();
                    if fired[u] < total {
                        let term = if fired[u] == 0 {
                            p.unknowns[u].term.clone()
                        } else {
                            p.unknowns[u].aliases[fired[u] - 1].clone()
                        };
                        fired[u] += 1;
                        fired_total += 1;
                        if matches!(*term, App(..)) {
                            let term_head = constant(&term);
                            for rule in rules.iter().filter(|r| r.kind == Use::Term) {
                                if rule.head.is_some() && rule.head != term_head { continue }
                                let Some((claim, proof)) = applied(rule, &term, None)? else { continue };
                                let mut r = Reading::default();
                                p.read(&claim, &proof, &mut r, self)?;
                                known.append(&mut r.known);
                                choices.append(&mut r.choices);
                                for u in r.unknowns { if !live.contains(&u) { live.push(u) } }
                            }
                        }
                        continue
                    }
                    idx += 1;
                }
                if before == (live.len(), assumed.len(), fired_total) { break }
            }
        }
        // How the large literals compare. Each is more than the one before it by
        // more than the small numbers here add up to.
        let mut large: Vec<_> = live.iter().filter_map(|&i| p.unknowns[i].literal.clone().map(|n| (n, i))).collect();
        large.sort_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())));
        let mut most = 16;
        for t in known.iter().map(|x| &x.claim).chain(choices.iter().map(|x| &x.claim)).chain([&wanted]) { largest(t, &mut most) }
        most = p.values.iter().fold(most, |most, v| most.max(v.value));
        let j = u64::from((8 * most).ilog2());
        let mut last: Option<(Vec<u64>, E, E)> = None;
        more.exact = p.unknowns.iter().any(|u| u.literal.is_some());
        more.bools = !how.bools && p.saw_bool;
        for (n, i) in large {
            let (here, term) = (Const(FIRST - i as u32, vec![]).expr(), p.unknowns[i].term.clone());
            if how.exact && n.len() <= 2 {
                let value = if let [n] = n[..] { NatLit(n) } else { NatBig(n) }.expr();
                known.push(Known { claim: Id(Nat.expr(), here, value).expr(), proof: Refl(Nat.expr(), term).expr() });
                continue
            }
            let sum = |x: Option<&E>, k: u64| match x {
                Some(x) => Const(signature.add, vec![]).expr().apps([NatLit(k).expr(), x.clone()]),
                None => NatLit(k).expr(),
            };
            let (unknown, before) = (last.as_ref().map(|l| &l.1), last.as_ref().map(|l| &l.2));
            let gap = k1_arena::nat::sub(&n, last.as_ref().map_or(&[], |l| &l.0)).unwrap_or_default();
            if let [k] = gap[..] && k < 1 << j {
                known.push(Known { claim: Id(Nat.expr(), sum(unknown, k), here.clone()).expr(), proof: Refl(Nat.expr(), term.clone()).expr() });
            } else if let Some(law) = compare {
                let ty = env.decl(law)?.ty.clone();
                let yes = truth(&ty).ok_or_else(|| err("omega: le_of_leb"))?;
                let call = |law, numbers: &[u64], shown: usize| Const(law, vec![]).expr()
                    .apps(numbers.iter().map(|&n| NatLit(n).expr())).apps(vec![yes.clone(); shown]);
                // The kernel would count to a power of two to find its value.
                let proof = match (before.map(power), power(&term), large_power, power_gap) {
                    (None, Some(n), Some(law), _) if n >= j => call(law, &[j, n], 1),
                    (Some(Some(m)), Some(n), _, Some(law)) if m >= j && n > m => call(law, &[j, m, n], 2),
                    _ => Const(law, vec![]).expr().apps([sum(before, 1 << j), term.clone(), yes]),
                };
                known.push(Known { claim: Const(signature.le, vec![]).expr().apps([sum(unknown, 1 << j), here.clone()]), proof });
            }
            last = Some((n, here, term));
        }
        let settle_mark = self.a.mark();
        let settled = {
            let _s = trace::span("omega:settle", None, String::new);
            p.settle(self.a, &known, &choices, (goal, &wanted), 0)
        };
        match settled {
            Ok(proof) => Ok(proof),
            Err(e) => {
                self.a.rollback(settle_mark);
                match e {
                    Failure::Other(e) => Err(e),
                    Failure::Fits(values) => {
                        more.all = !assumed.is_empty() || deferred;
                        let will_retry = !self.one_try
                            && ((!how.all && more.all) || (!how.bools && more.bools) || (!how.exact && more.exact));
                        if will_retry { return Err(err("omega: unproved")) }
                        let goal = self.tactic_term(goal);
                        let mut wrong = vec![];
                        for &(i, x) in &values {
                            let term = &p.unknowns[i].term;
                            if !p.fits(term, x, &values)? { wrong.push(self.tactic_term(term)) }
                        }
                        if !wrong.is_empty() { return Err(err(format!("omega: unproved: {goal}. It can't work out {} from the other numbers", wrong.join(", ")))) }
                        let values = values.iter().filter(|(i, _)| p.unknowns[*i].literal.is_none())
                            .map(|(i, x)| format!("{} = {x}", self.tactic_term(&p.unknowns[*i].term))).collect::<Vec<_>>().join(", ");
                        Err(if values.is_empty() { err(format!("omega: unproved: {goal}")) }
                            else { err(format!("omega: counterexample to {goal} [{values}]")) })
                    }
                }
            }
        }
    }
}

/// The largest of the literals that the search computes with.
fn largest(t: &E, most: &mut u64) {
    fn go(t: &E, most: &mut u64, seen: &mut heather_k1::hash::HashSet<*const k::Node>) {
        if !seen.insert(std::ptr::from_ref(&**t)) { return }
        if let NatLit(n) = **t && n <= LARGE { *most = n.max(*most) }
        for_children(t, |x, _| go(x, most, seen));
    }
    go(t, most, &mut Default::default());
}

/// `Refl(true)`, taken from the last assumption of `(a, b, Nat::le_bool(a, b) == true): a <= b`.
fn truth(ty: &E) -> Option<E> {
    let mut t = ty;
    while let Pi(a, b) = &**t {
        if let Id(bool, _, yes) = &**a { return Some(Refl(bool.clone(), yes.clone()).expr()) }
        t = b;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unary_nat_budget_tripwire_and_deny_mode() {
        assert!(check_unary_nat_budget_with("ok_decl", 500, 64, (0, 0), 10_000, true).is_ok());
        assert!(check_unary_nat_budget_with("warn_only", 20_000, 512, (0, 0), 10_000, false).is_ok());
        let err_k = check_unary_nat_budget_with("hot_kernel", 20_000, 512, (0, 0), 10_000, true).unwrap_err();
        assert!(err_k.message.contains("20000 kernel ElimNat steps"));
        let err_t = check_unary_nat_budget_with("hot_tactic", 0, 0, (3, 64), 10_000, true).unwrap_err();
        assert!(err_t.message.contains("tactic unary Nat guard tripped"));
    }

    #[test]
    fn beta_only_dag_and_whnf_unary_guard() {
        let env = k::Draft::default();
        let nat = Nat.expr();
        // Pure beta exposes `Const(42, [])(NatLit(64))` without unfolding `Const(42)`.
        let redex = Lam(nat.clone(), Const(42, vec![]).expr().app(var(0))).expr().app(NatLit(64).expr());
        let mut bfuel = k::Fuel::new(1_000);
        assert_eq!(beta_only_dag(&redex, &mut bfuel).unwrap(), Const(42, vec![]).expr().app(NatLit(64).expr()));

        let motive = Lam(nat.clone(), nat.clone()).expr();
        // Fast-path addition: `10_000 + 7` in O(1) without tripping unary guard.
        let _ = take_tactic_unary_trips();
        let add_step = Lam(nat.clone(), Lam(nat.clone(), Succ(var(0)).expr()).expr()).expr();
        let sum = ElimNat(motive.clone(), NatLit(7).expr(), add_step, NatLit(10_000).expr()).expr();
        let mut fuel = k::Fuel::new(500);
        assert_eq!(whnf_dag(&env, &sum, &mut fuel, None).unwrap(), NatLit(10_007).expr());
        assert_eq!(take_tactic_unary_trips(), (0, 0));

        // Fast-path predecessor: `pred(10_000) == 9_999` in O(1) without tripping unary guard.
        let pred_step = Lam(nat.clone(), Lam(nat.clone(), var(1)).expr()).expr();
        let pred = ElimNat(motive.clone(), Zero.expr(), pred_step, NatLit(10_000).expr()).expr();
        let mut fuel = k::Fuel::new(500);
        assert_eq!(whnf_dag(&env, &pred, &mut fuel, None).unwrap(), NatLit(9_999).expr());
        assert_eq!(take_tactic_unary_trips(), (0, 0));

        // Unrecognized unary recursion on `NatLit(10_000)` stops immediately and records a trip.
        let double_step = Lam(nat.clone(), Lam(nat, Succ(Succ(var(0)).expr()).expr()).expr()).expr();
        let slow = ElimNat(motive, Zero.expr(), double_step, NatLit(10_000).expr()).expr();
        let mut fuel = k::Fuel::new(500);
        let stuck = whnf_dag(&env, &slow, &mut fuel, None).unwrap();
        assert_eq!(stuck, slow);
        let (trips, max_lit) = take_tactic_unary_trips();
        assert_eq!(trips, 1);
        assert_eq!(max_lit, 10_000);
    }
}

