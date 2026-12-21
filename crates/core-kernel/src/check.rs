//! Type synthesis (`infer`), checking (`check`), and sound fuel-skipping
//! environment verification (`check_env`) for `K0`.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::io::Write as _;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use crate::conv::{is_def_eq_ty, same_expr};
use crate::expr::{Decl, Env, Expr, Level, Node, app, fst, mk_fin, mk_nth, mk_vec, pi, rc, sort, var};
use crate::hash::{FastMap, FastSet};
use crate::reduce::{Budget, whnf};
use crate::subst::{for_each_child, lift, lift_b, subst_b, subst_many_b, subst2_b};
use crate::wire::WireProgram;

/// Local typing context. `entries.last()` is the innermost binder (`Var(0)`).
/// Each entry lives in the prefix of the context strictly before it, so
/// `lookup(i)` lifts by `i + 1`.
///
/// Carries a monotonic per-context scope ID (`id_stack`) and a per-declaration
/// DAG memo table `infer_memo` keyed by `(scope_id, expr.ptr_id())` (`scope_id = 0`
/// for closed expressions, typed in the empty context; `scope_id >= 1` for open
/// expressions under the exact active context). Every `push` mints a fresh ID
/// and `pop` restores the enclosing scope ID, so `(cid, ptr)` uniquely identifies
/// `(ctx, e)` in O(1) without hashing or comparing full `Expr` trees.
#[derive(Clone)]
pub struct Ctx {
    entries: Vec<Expr>,
    id_stack: Vec<u64>,
    saved_empty_ids: Vec<u64>,
    next_id: u64,
    revision: Option<std::rc::Rc<()>>,
    closed_infer_memo: FastMap<u64, (Expr, Expr)>,
    open_infer_memo: FastMap<(u64, usize), (Expr, Expr)>,
    lookup_memo: FastMap<(u64, u32), Expr>,
    conv_ty_memo: FastMap<(u64, u64, u64), (Expr, Expr)>,
}

impl Default for Ctx {
    fn default() -> Self {
        Self::new()
    }
}

impl Ctx {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            id_stack: vec![1],
            saved_empty_ids: vec![1],
            next_id: 2,
            revision: None,
            closed_infer_memo: FastMap::default(),
            open_infer_memo: FastMap::default(),
            lookup_memo: FastMap::default(),
            conv_ty_memo: FastMap::default(),
        }
    }

    // A caller can reuse the same Ctx with a different global environment.
    // Lookup only lifts local entries, so it needs no invalidation.
    #[inline]
    pub(crate) fn enter_env(&mut self, env: &Env) {
        if env.sync_revision(&mut self.revision) {
            self.closed_infer_memo.clear();
            self.open_infer_memo.clear();
            self.conv_ty_memo.clear();
        }
    }

    #[inline]
    pub(crate) fn conv_ty_hit(&self, a: &Expr, b: &Expr) -> bool {
        let scope = if a.loose_bvars() == 0 && b.loose_bvars() == 0 {
            0u64
        } else {
            self.id()
        };
        let (ha, hb) = (a.hash_u64(), b.hash_u64());
        let (key, e1, e2) = if ha <= hb {
            ((scope, ha, hb), a, b)
        } else {
            ((scope, hb, ha), b, a)
        };
        if let Some((oa, ob)) = self.conv_ty_memo.get(&key) {
            same_expr(oa, e1) && same_expr(ob, e2)
        } else {
            false
        }
    }

    #[inline]
    pub(crate) fn conv_ty_record(&mut self, a: &Expr, b: &Expr) {
        if self.conv_ty_memo.len() < 16_384 {
            let scope = if a.loose_bvars() == 0 && b.loose_bvars() == 0 {
                0u64
            } else {
                self.id()
            };
            let (ha, hb) = (a.hash_u64(), b.hash_u64());
            if ha <= hb {
                self.conv_ty_memo
                    .insert((scope, ha, hb), (a.clone(), b.clone()));
            } else {
                self.conv_ty_memo
                    .insert((scope, hb, ha), (b.clone(), a.clone()));
            }
        }
    }

    #[inline]
    pub fn id(&self) -> u64 {
        *self.id_stack.last().unwrap_or(&1)
    }

    pub fn push(&mut self, ty: Expr) {
        self.entries.push(ty);
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1).max(2);
        self.id_stack.push(id);
    }

    pub fn pop(&mut self) {
        self.entries.pop();
        if self.id_stack.len() > 1 {
            self.id_stack.pop();
        }
    }

    pub fn lookup(&mut self, i: u32) -> Option<Expr> {
        let cid = self.id();
        if let Some(cached) = self.lookup_memo.get(&(cid, i)) {
            return Some(cached.clone());
        }
        let len = self.entries.len();
        let idx = len.checked_sub(1 + i as usize)?;
        let lifted = lift(&self.entries[idx], i + 1, 0);
        self.lookup_memo.insert((cid, i), lifted.clone());
        Some(lifted)
    }
}

/// Kernel refusal reasons.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    OutOfFuel,
    DepthLimit,
    UnboundVar(u32),
    UnknownConst(u32),
    ExpectedSort(String),
    ExpectedFormer { expected: &'static str, got: String },
    TypeMismatch { expected: String, got: String },
    LevelMismatch { expected: Level, got: Level },
    AxiomDisallowed(String),
    LevelOverflow,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::OutOfFuel => write!(f, "out of fuel"),
            Error::DepthLimit => write!(f, "recursion depth limit exceeded"),
            Error::UnboundVar(i) => write!(f, "unbound local variable #{i}"),
            Error::UnknownConst(c) => write!(f, "unknown or skipped global @{c}"),
            Error::ExpectedSort(got) => write!(f, "expected a Sort, got {got}"),
            Error::ExpectedFormer { expected, got } => {
                write!(f, "expected {expected}, got {got}")
            }
            Error::TypeMismatch { expected, got } => {
                write!(f, "type mismatch: expected {expected}, got {got}")
            }
            Error::LevelMismatch { expected, got } => {
                write!(f, "universe level mismatch: expected {expected}, got {got}")
            }
            Error::AxiomDisallowed(name) => write!(f, "bodyless axiom `{name}` disallowed"),
            Error::LevelOverflow => write!(f, "universe level overflow"),
        }
    }
}

/// Infer the universe level of a type expression (`e : Sort(l)`).
pub fn infer_sort(env: &Env, ctx: &mut Ctx, e: &Expr, budget: &mut Budget) -> Result<Level, Error> {
    let ty = infer(env, ctx, e, budget)?;
    let ty_w = whnf(env, &ty, true, budget)?;
    match &*ty_w {
        Node::Sort(l) => Ok(*l),
        _ => Err(Error::ExpectedSort(format!("{ty_w:?}"))),
    }
}

/// Check that `e` has type `expected` (which must already be well-formed).
pub fn check(
    env: &Env,
    ctx: &mut Ctx,
    e: &Expr,
    expected: &Expr,
    budget: &mut Budget,
) -> Result<(), Error> {
    let got = infer(env, ctx, e, budget)?;
    if is_def_eq_ty(env, ctx, &got, expected, budget)? {
        Ok(())
    } else {
        Err(Error::TypeMismatch {
            expected: format!("{expected:?}"),
            got: format!("{got:?}"),
        })
    }
}

/// Synthesize the unique type of `e` in `(env, ctx)`.
pub fn infer(env: &Env, ctx: &mut Ctx, e: &Expr, budget: &mut Budget) -> Result<Expr, Error> {
    ctx.enter_env(env);
    if e.loose_bvars() == 0 {
        let h = e.hash_u64();
        if let Some((orig, ty)) = ctx.closed_infer_memo.get(&h) {
            if same_expr(orig, e) {
                return Ok(ty.clone());
            }
        }
        let ty = if !ctx.entries.is_empty() {
            // Temporarily switch to the empty context so the inferred type is
            // valid in `[]` (and hence in every well-formed context by weakening),
            // while reusing the same `closed_infer_memo` table!
            let saved_entries = std::mem::take(&mut ctx.entries);
            let mut empty_ids = std::mem::take(&mut ctx.saved_empty_ids);
            if empty_ids.is_empty() {
                empty_ids.push(1);
            }
            let saved_ids = std::mem::replace(&mut ctx.id_stack, empty_ids);
            let res = budget.with_depth(|budget| infer_inner(env, ctx, e, budget));
            ctx.entries = saved_entries;
            let used_empty_ids = std::mem::replace(&mut ctx.id_stack, saved_ids);
            ctx.saved_empty_ids = used_empty_ids;
            res?
        } else {
            budget.with_depth(|budget| infer_inner(env, ctx, e, budget))?
        };
        if !is_atomic_leaf(e) && ty.loose_bvars() == 0 {
            if ctx.closed_infer_memo.len() >= 65_536 {
                ctx.closed_infer_memo.clear();
            }
            ctx.closed_infer_memo.insert(h, (e.clone(), ty.clone()));
        }
        return Ok(ty);
    }

    let memo_key = (ctx.id(), e.ptr_id());
    if let Some((orig, ty)) = ctx.open_infer_memo.get(&memo_key) {
        if Expr::ptr_eq(orig, e) {
            return Ok(ty.clone());
        }
    }
    let ty = budget.with_depth(|budget| infer_inner(env, ctx, e, budget))?;
    // On long proofs, release stale open scopes while preserving closed terms.
    if ctx.open_infer_memo.len() >= 8_192 {
        ctx.open_infer_memo.clear();
        ctx.lookup_memo.clear();
        ctx.conv_ty_memo.clear();
    }
    if !is_atomic_leaf(e) {
        ctx.open_infer_memo.insert(memo_key, (e.clone(), ty.clone()));
    }
    Ok(ty)
}

fn infer_inner(env: &Env, ctx: &mut Ctx, e: &Expr, budget: &mut Budget) -> Result<Expr, Error> {
    budget.spend()?;
    match &**e {
        Node::Var(i) => ctx.lookup(*i).ok_or(Error::UnboundVar(*i)),

        Node::Const(id) => env
            .get(*id)
            .map(|d| d.ty.clone())
            .ok_or(Error::UnknownConst(*id)),

        Node::Sort(l) => l.checked_add(1).map(sort).ok_or(Error::LevelOverflow),

        // ---- Dependent functions ----
        Node::Pi(dom, cod) => {
            let l1 = infer_sort(env, ctx, dom, budget)?;
            ctx.push(dom.clone());
            let l2 = infer_sort(env, ctx, cod, budget);
            ctx.pop();
            Ok(sort(l1.max(l2?)))
        }

        Node::Lam(dom, body) => {
            let _ = infer_sort(env, ctx, dom, budget)?;
            ctx.push(dom.clone());
            let cod = infer(env, ctx, body, budget);
            ctx.pop();
            Ok(pi(dom.clone(), cod?))
        }

        Node::App(f0, a0) => {
            // Zero-allocation fast path for single-argument applications.
            if !matches!(&**f0, Node::App(_, _)) {
                let mut cur_ty = infer(env, ctx, f0, budget)?;
                if !matches!(&*cur_ty, Node::Pi(_, _)) {
                    cur_ty = whnf(env, &cur_ty, true, budget)?;
                }
                let Node::Pi(dom, cod) = &*cur_ty else {
                    return Err(Error::ExpectedFormer {
                        expected: "Pi",
                        got: format!("{cur_ty:?}"),
                    });
                };
                check(env, ctx, a0, dom, budget)?;
                return subst_b(cod, a0, budget);
            }
            // Unroll the application spine `head a_0 a_1 ... a_{m-1}` and
            // batch Pi-codomain substitutions via `subst_many_b` ($O(m)$ instead
            // of $O(m^2)$ on multi-argument constructors and recursors).
            let mut args_rev: Vec<&Expr> = Vec::new();
            let mut head = e;
            while let Node::App(f, a) = &**head {
                args_rev.push(a);
                head = f;
            }
            // Match single-step fuel accounting for inner `App` nodes (outermost
            // `App` already spent 1 fuel at entry to `infer_inner`).
            for _ in 1..args_rev.len() {
                budget.spend()?;
            }
            let mut cur_ty = infer(env, ctx, head, budget)?;
            let mut pending: Vec<Expr> = Vec::new();
            for arg in args_rev.into_iter().rev() {
                if !matches!(&*cur_ty, Node::Pi(_, _)) {
                    if !pending.is_empty() {
                        cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
                        pending.clear();
                    }
                    cur_ty = whnf(env, &cur_ty, true, budget)?;
                }
                let Node::Pi(dom, cod) = &*cur_ty else {
                    return Err(Error::ExpectedFormer {
                        expected: "Pi",
                        got: format!("{cur_ty:?}"),
                    });
                };
                let dom_inst = if pending.is_empty() {
                    dom.clone()
                } else {
                    subst_many_b(dom, &pending, budget)?
                };
                check(env, ctx, arg, &dom_inst, budget)?;
                pending.push(arg.clone());
                cur_ty = cod.clone();
            }
            if !pending.is_empty() {
                cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
            }
            Ok(cur_ty)
        }

        // ---- Dependent pairs ----
        Node::Sigma(fst_ty, snd_ty) => {
            let l1 = infer_sort(env, ctx, fst_ty, budget)?;
            ctx.push(fst_ty.clone());
            let l2 = infer_sort(env, ctx, snd_ty, budget);
            ctx.pop();
            Ok(sort(l1.max(l2?)))
        }

        Node::Pair(fst_ty, snd_ty, a, b) => {
            let got_a = infer(env, ctx, a, budget)?;
            if !(is_small_type_head(fst_ty) && same_expr(&got_a, fst_ty)) {
                let _ = infer_sort(env, ctx, fst_ty, budget)?;
                if !is_def_eq_ty(env, ctx, &got_a, fst_ty, budget)? {
                    return Err(Error::TypeMismatch {
                        expected: format!("{fst_ty:?}"),
                        got: format!("{got_a:?}"),
                    });
                }
            }
            if snd_ty.loose_bvars() == 0 {
                let got_b = infer(env, ctx, b, budget)?;
                if !(is_small_type_head(snd_ty) && same_expr(&got_b, snd_ty)) {
                    ctx.push(fst_ty.clone());
                    let snd_ok = infer_sort(env, ctx, snd_ty, budget);
                    ctx.pop();
                    let _ = snd_ok?;
                    if !is_def_eq_ty(env, ctx, &got_b, snd_ty, budget)? {
                        return Err(Error::TypeMismatch {
                            expected: format!("{snd_ty:?}"),
                            got: format!("{got_b:?}"),
                        });
                    }
                }
            } else {
                ctx.push(fst_ty.clone());
                let snd_ok = infer_sort(env, ctx, snd_ty, budget);
                ctx.pop();
                let _ = snd_ok?;
                let b_expected = subst_b(snd_ty, a, budget)?;
                check(env, ctx, b, &b_expected, budget)?;
            }
            Ok(rc(Node::Sigma(fst_ty.clone(), snd_ty.clone())))
        }

        Node::Fst(p) => {
            // Unroll `Fst(Snd^k(base))` (record field #k projection) so we
            // peel `k` nested `Sigma`s and substitute `[Fst(base), Fst(Snd(base)), ...]`
            // ONCE into `fst_ty` instead of $O(k^2)$ intermediate tail substitutions!
            let mut snd_spine_rev: Vec<&Expr> = Vec::new();
            let mut base = p;
            while let Node::Snd(inner) = &**base {
                snd_spine_rev.push(inner);
                base = inner;
            }
            for _ in 0..snd_spine_rev.len() {
                budget.spend()?;
            }
            let mut cur_ty = infer(env, ctx, base, budget)?;
            let mut pending: Vec<Expr> = Vec::new();
            for proj_base in snd_spine_rev.into_iter().rev() {
                if !matches!(&*cur_ty, Node::Sigma(_, _)) {
                    if !pending.is_empty() {
                        cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
                        pending.clear();
                    }
                    cur_ty = whnf(env, &cur_ty, true, budget)?;
                }
                let Node::Sigma(_, snd_ty) = &*cur_ty else {
                    return Err(Error::ExpectedFormer {
                        expected: "Sigma",
                        got: format!("{cur_ty:?}"),
                    });
                };
                pending.push(fst(proj_base.clone()));
                cur_ty = snd_ty.clone();
            }
            if !matches!(&*cur_ty, Node::Sigma(_, _)) {
                if !pending.is_empty() {
                    cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
                    pending.clear();
                }
                cur_ty = whnf(env, &cur_ty, true, budget)?;
            }
            let Node::Sigma(fst_ty, _) = &*cur_ty else {
                return Err(Error::ExpectedFormer {
                    expected: "Sigma",
                    got: format!("{cur_ty:?}"),
                });
            };
            if pending.is_empty() {
                Ok(fst_ty.clone())
            } else {
                subst_many_b(fst_ty, &pending, budget)
            }
        }

        Node::Snd(_) => {
            let mut snd_spine_rev: Vec<&Expr> = Vec::new();
            let mut base = e;
            while let Node::Snd(inner) = &**base {
                snd_spine_rev.push(inner);
                base = inner;
            }
            for _ in 1..snd_spine_rev.len() {
                budget.spend()?;
            }
            let mut cur_ty = infer(env, ctx, base, budget)?;
            let mut pending: Vec<Expr> = Vec::new();
            for proj_base in snd_spine_rev.into_iter().rev() {
                if !matches!(&*cur_ty, Node::Sigma(_, _)) {
                    if !pending.is_empty() {
                        cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
                        pending.clear();
                    }
                    cur_ty = whnf(env, &cur_ty, true, budget)?;
                }
                let Node::Sigma(_, snd_ty) = &*cur_ty else {
                    return Err(Error::ExpectedFormer {
                        expected: "Sigma",
                        got: format!("{cur_ty:?}"),
                    });
                };
                pending.push(fst(proj_base.clone()));
                cur_ty = snd_ty.clone();
            }
            if pending.is_empty() {
                Ok(cur_ty)
            } else {
                subst_many_b(&cur_ty, &pending, budget)
            }
        }

        // ---- Unit and Empty ----
        Node::Unit(l) => Ok(sort(*l)),
        Node::Triv(l) => Ok(rc(Node::Unit(*l))),
        Node::Empty(l) => Ok(sort(*l)),

        Node::ElimEmpty(motive, scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            if !matches!(&*s_ty_w, Node::Empty(_)) {
                return Err(Error::ExpectedFormer {
                    expected: "Empty",
                    got: format!("{s_ty_w:?}"),
                });
            }
            ctx.push(s_ty_w);
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;
            subst_b(motive, scrut, budget)
        }

        // ---- Binary sums ----
        Node::Sum(a, b) => {
            let l1 = infer_sort(env, ctx, a, budget)?;
            let l2 = infer_sort(env, ctx, b, budget)?;
            Ok(sort(l1.max(l2)))
        }

        Node::Inl(a, b, x) => {
            let got = infer(env, ctx, x, budget)?;
            if !(is_small_type_head(a) && same_expr(&got, a)) {
                let _ = infer_sort(env, ctx, a, budget)?;
                if !is_def_eq_ty(env, ctx, &got, a, budget)? {
                    return Err(Error::TypeMismatch {
                        expected: format!("{a:?}"),
                        got: format!("{got:?}"),
                    });
                }
            }
            let _ = infer_sort(env, ctx, b, budget)?;
            Ok(rc(Node::Sum(a.clone(), b.clone())))
        }

        Node::Inr(a, b, y) => {
            let _ = infer_sort(env, ctx, a, budget)?;
            let got = infer(env, ctx, y, budget)?;
            if !(is_small_type_head(b) && same_expr(&got, b)) {
                let _ = infer_sort(env, ctx, b, budget)?;
                if !is_def_eq_ty(env, ctx, &got, b, budget)? {
                    return Err(Error::TypeMismatch {
                        expected: format!("{b:?}"),
                        got: format!("{got:?}"),
                    });
                }
            }
            Ok(rc(Node::Sum(a.clone(), b.clone())))
        }

        Node::Case(motive, case_l, case_r, scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::Sum(l_ty, r_ty) = &*s_ty_w else {
                return Err(Error::ExpectedFormer {
                    expected: "Sum",
                    got: format!("{s_ty_w:?}"),
                });
            };
            ctx.push(s_ty_w.clone());
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;

            // Left branch under x : l_ty
            ctx.push(l_ty.clone());
            let inl_x = rc(Node::Inl(lift_b(l_ty, 1, 0, budget)?, lift_b(r_ty, 1, 0, budget)?, var(0)));
            let ml = subst_b(&lift_b(motive, 1, 1, budget)?, &inl_x, budget)?;
            let l_ok = check(env, ctx, case_l, &ml, budget);
            ctx.pop();
            l_ok?;

            // Right branch under y : r_ty
            ctx.push(r_ty.clone());
            let inr_y = rc(Node::Inr(lift_b(l_ty, 1, 0, budget)?, lift_b(r_ty, 1, 0, budget)?, var(0)));
            let mr = subst_b(&lift_b(motive, 1, 1, budget)?, &inr_y, budget)?;
            let r_ok = check(env, ctx, case_r, &mr, budget);
            ctx.pop();
            r_ok?;

            subst_b(motive, scrut, budget)
        }

        // ---- Natural numbers ----
        Node::Nat => Ok(sort(0)),
        Node::Zero | Node::NatLit(_) => Ok(rc(Node::Nat)),
        Node::Succ(n) => {
            let mut cur = n;
            while let Node::Succ(inner) = &**cur {
                budget.spend()?;
                cur = inner;
            }
            check(env, ctx, cur, &rc(Node::Nat), budget)?;
            Ok(rc(Node::Nat))
        }

        Node::ElimNat(motive, base, step, scrut) => {
            let nat = rc(Node::Nat);
            ctx.push(nat.clone());
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;

            let base_ty = subst_b(motive, &rc(Node::Zero), budget)?;
            check(env, ctx, base, &base_ty, budget)?;

            ctx.push(nat.clone());
            ctx.push(motive.clone());
            let step_ty = subst_b(&lift_b(motive, 2, 1, budget)?, &rc(Node::Succ(var(1))), budget)?;
            let step_ok = check(env, ctx, step, &step_ty, budget);
            ctx.pop();
            ctx.pop();
            step_ok?;

            check(env, ctx, scrut, &nat, budget)?;
            subst_b(motive, scrut, budget)
        }

        // ---- Identity (Paulin-Mohring J, no K) ----
        Node::Id(ty, lhs, rhs) => {
            let l = infer_sort(env, ctx, ty, budget)?;
            check(env, ctx, lhs, ty, budget)?;
            check(env, ctx, rhs, ty, budget)?;
            Ok(sort(l))
        }

        Node::Refl(ty, a) => {
            let got = infer(env, ctx, a, budget)?;
            if !(is_small_type_head(ty) && same_expr(&got, ty)) {
                let _ = infer_sort(env, ctx, ty, budget)?;
                if !is_def_eq_ty(env, ctx, &got, ty, budget)? {
                    return Err(Error::TypeMismatch {
                        expected: format!("{ty:?}"),
                        got: format!("{got:?}"),
                    });
                }
            }
            Ok(rc(Node::Id(ty.clone(), a.clone(), a.clone())))
        }

        Node::J(motive, base, eq) => {
            let eq_ty = infer(env, ctx, eq, budget)?;
            let eq_ty_w = whnf(env, &eq_ty, true, budget)?;
            let Node::Id(a_ty, lhs, rhs) = &*eq_ty_w else {
                return Err(Error::ExpectedFormer {
                    expected: "Id",
                    got: format!("{eq_ty_w:?}"),
                });
            };
            ctx.push(a_ty.clone());
            let id_a_y = rc(Node::Id(lift_b(a_ty, 1, 0, budget)?, lift_b(lhs, 1, 0, budget)?, var(0)));
            ctx.push(id_a_y);
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            ctx.pop();
            let _ = m_ok?;

            let base_ty = subst2_b(motive, lhs, &rc(Node::Refl(a_ty.clone(), lhs.clone())), budget)?;
            check(env, ctx, base, &base_ty, budget)?;
            subst2_b(motive, rhs, eq, budget)
        }

        // ---- Irrelevant / strict formers ----
        Node::SEq(ty, lhs, rhs) => {
            let l = infer_sort(env, ctx, ty, budget)?;
            check(env, ctx, lhs, ty, budget)?;
            check(env, ctx, rhs, ty, budget)?;
            Ok(sort(l))
        }

        Node::SRefl(ty, a) => {
            let got = infer(env, ctx, a, budget)?;
            if !(is_small_type_head(ty) && same_expr(&got, ty)) {
                let _ = infer_sort(env, ctx, ty, budget)?;
                if !is_def_eq_ty(env, ctx, &got, ty, budget)? {
                    return Err(Error::TypeMismatch {
                        expected: format!("{ty:?}"),
                        got: format!("{got:?}"),
                    });
                }
            }
            Ok(rc(Node::SEq(ty.clone(), a.clone(), a.clone())))
        }

        Node::SEmpty(l) => Ok(sort(*l)),

        Node::ElimSEmpty(motive, scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            if !matches!(&*s_ty_w, Node::SEmpty(_)) {
                return Err(Error::ExpectedFormer {
                    expected: "SEmpty",
                    got: format!("{s_ty_w:?}"),
                });
            }
            ctx.push(s_ty_w);
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;
            subst_b(motive, scrut, budget)
        }

        Node::Squash(ty) => {
            let l = infer_sort(env, ctx, ty, budget)?;
            Ok(sort(l))
        }

        Node::MkSquash(ty, a) => {
            let got = infer(env, ctx, a, budget)?;
            if !(is_small_type_head(ty) && same_expr(&got, ty)) {
                let _ = infer_sort(env, ctx, ty, budget)?;
                if !is_def_eq_ty(env, ctx, &got, ty, budget)? {
                    return Err(Error::TypeMismatch {
                        expected: format!("{ty:?}"),
                        got: format!("{got:?}"),
                    });
                }
            }
            Ok(rc(Node::Squash(ty.clone())))
        }

        Node::ElimSquash(motive, case, scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::Squash(src_ty) = &*s_ty_w else {
                return Err(Error::ExpectedFormer {
                    expected: "Squash",
                    got: format!("{s_ty_w:?}"),
                });
            };
            ctx.push(s_ty_w.clone());
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;

            ctx.push(src_ty.clone());
            let packed = rc(Node::MkSquash(lift_b(src_ty, 1, 0, budget)?, var(0)));
            let case_inner = subst_b(&lift_b(motive, 1, 1, budget)?, &packed, budget)?;
            let case_ty = rc(Node::Squash(case_inner));
            let c_ok = check(env, ctx, case, &case_ty, budget);
            ctx.pop();
            c_ok?;

            Ok(rc(Node::Squash(subst_b(motive, scrut, budget)?)))
        }

        Node::UnsquashEmpty(scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::Squash(inner) = &*s_ty_w else {
                return Err(Error::ExpectedFormer {
                    expected: "Squash(Empty)",
                    got: format!("{s_ty_w:?}"),
                });
            };
            let inner_w = whnf(env, inner, true, budget)?;
            if !matches!(&*inner_w, Node::Empty(_)) {
                return Err(Error::ExpectedFormer {
                    expected: "Empty",
                    got: format!("{inner_w:?}"),
                });
            }
            Ok(inner_w)
        }

        // ---- Well-founded trees (W) ----
        Node::W(shape, pos) => {
            let l1 = infer_sort(env, ctx, shape, budget)?;
            ctx.push(shape.clone());
            let l2 = infer_sort(env, ctx, pos, budget);
            ctx.pop();
            Ok(sort(l1.max(l2?)))
        }

        Node::Sup(shape, pos, a, f) => {
            let _ = infer_sort(env, ctx, shape, budget)?;
            ctx.push(shape.clone());
            let p_ok = infer_sort(env, ctx, pos, budget);
            ctx.pop();
            let _ = p_ok?;
            check(env, ctx, a, shape, budget)?;
            let w_ty = rc(Node::W(shape.clone(), pos.clone()));
            let f_expected = pi(subst_b(pos, a, budget)?, lift_b(&w_ty, 1, 0, budget)?);
            check(env, ctx, f, &f_expected, budget)?;
            Ok(w_ty)
        }

        Node::ElimW(motive, step, scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::W(shape, pos) = &*s_ty_w else {
                return Err(Error::ExpectedFormer {
                    expected: "W",
                    got: format!("{s_ty_w:?}"),
                });
            };
            ctx.push(s_ty_w.clone());
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;

            // Step under (a : shape, f : Π(y : pos[a]). W, ih : Π(y : pos[a]). motive[f y])
            ctx.push(shape.clone());
            let f_ty = pi(pos.clone(), lift_b(&s_ty_w, 2, 0, budget)?);
            ctx.push(f_ty);
            let ih_cod = subst_b(&lift_b(motive, 3, 1, budget)?, &app(var(1), var(0)), budget)?;
            let ih_ty = pi(lift_b(pos, 1, 0, budget)?, ih_cod);
            ctx.push(ih_ty);
            let sup_af = rc(Node::Sup(
                lift_b(shape, 3, 0, budget)?,
                lift_b(pos, 3, 1, budget)?,
                var(2),
                var(1),
            ));
            let step_ty = subst_b(&lift_b(motive, 3, 1, budget)?, &sup_af, budget)?;
            let st_ok = check(env, ctx, step, &step_ty, budget);
            ctx.pop();
            ctx.pop();
            ctx.pop();
            st_ok?;

            subst_b(motive, scrut, budget)
        }

        // ---- Finitary branching trees (Wf) ----
        Node::Wf(l, shape, arity) => {
            if *l == u64::MAX {
                return Err(Error::LevelOverflow);
            }
            let sl = infer_sort(env, ctx, shape, budget)?;
            if sl != *l {
                return Err(Error::LevelMismatch { expected: *l, got: sl });
            }
            ctx.push(shape.clone());
            let a_ok = check(env, ctx, arity, &rc(Node::Nat), budget);
            ctx.pop();
            a_ok?;
            Ok(sort(*l))
        }

        Node::Supf(l, shape, arity, a, cs) => {
            if *l == u64::MAX {
                return Err(Error::LevelOverflow);
            }
            let sl = infer_sort(env, ctx, shape, budget)?;
            if sl != *l {
                return Err(Error::LevelMismatch { expected: *l, got: sl });
            }
            ctx.push(shape.clone());
            let a_ok = check(env, ctx, arity, &rc(Node::Nat), budget);
            ctx.pop();
            a_ok?;
            check(env, ctx, a, shape, budget)?;
            let wf_ty = rc(Node::Wf(*l, shape.clone(), arity.clone()));
            let cs_expected = mk_vec(*l, &wf_ty, &subst_b(arity, a, budget)?);
            check(env, ctx, cs, &cs_expected, budget)?;
            Ok(wf_ty)
        }

        Node::ElimWf(motive, step, scrut) => {
            let s_ty = infer(env, ctx, scrut, budget)?;
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::Wf(l, shape, arity) = &*s_ty_w else {
                return Err(Error::ExpectedFormer {
                    expected: "Wf",
                    got: format!("{s_ty_w:?}"),
                });
            };
            ctx.push(s_ty_w.clone());
            let m_ok = infer_sort(env, ctx, motive, budget);
            ctx.pop();
            let _ = m_ok?;

            // Step under (a : shape, cs : Vec(W, arity[a]), ih : Π(i : Fin(arity[a])). motive[nth cs i])
            ctx.push(shape.clone());
            let cs_ty = mk_vec(*l, &lift_b(&s_ty_w, 1, 0, budget)?, arity);
            ctx.push(cs_ty);
            let nth_call = mk_nth(
                *l,
                &lift_b(&s_ty_w, 3, 0, budget)?,
                &lift_b(arity, 2, 0, budget)?,
                &var(1),
                &var(0),
            );
            let ih_cod = subst_b(&lift_b(motive, 3, 1, budget)?, &nth_call, budget)?;
            let ih_ty = pi(mk_fin(&lift_b(arity, 1, 0, budget)?), ih_cod);
            ctx.push(ih_ty);
            let supf_acs = rc(Node::Supf(
                *l,
                lift_b(shape, 3, 0, budget)?,
                lift_b(arity, 3, 1, budget)?,
                var(2),
                var(1),
            ));
            let step_ty = subst_b(&lift_b(motive, 3, 1, budget)?, &supf_acs, budget)?;
            let st_ok = check(env, ctx, step, &step_ty, budget);
            ctx.pop();
            ctx.pop();
            ctx.pop();
            st_ok?;

            subst_b(motive, scrut, budget)
        }
    }
}

// ---- Environment checking with sound fuel-skipping ----

/// Policy for checking a sequence of declarations.
#[derive(Debug, Clone, Copy)]
pub struct CheckConfig {
    /// Maximum reduction/conversion/typing steps per declaration.
    pub fuel_per_decl: u64,
    /// Whether bodyless declarations (`body: None`) may be admitted as axioms.
    /// Defaults to `false` (sound closed environment).
    pub allow_axioms: bool,
    /// Optional enclosing top universe sort bound (e.g. `Some(3)` restricts
    /// terms to levels `0..2` inside enclosing top sort `3`, matching
    /// `k0_lean`'s `ZFSet.{4}` consistency model). `None` allows all `u64`
    /// levels up to `u64::MAX - 1`.
    pub max_level: Option<Level>,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            fuel_per_decl: 1_000_000,
            allow_axioms: false,
            max_level: None,
        }
    }
}

/// True when every universe level syntactically occurring in `e` fits within
/// enclosing top sort `max_level`: `Sort`/`Wf`/`Supf` levels are `< max_level`
/// and `Unit`/`Triv`/`Empty`/`SEmpty` levels are `<= max_level` (DAG-aware).
pub fn expr_levels_within(e: &Expr, max_level: Level, seen: &mut HashSet<usize>) -> bool {
    if !seen.insert(e.ptr_id()) {
        return true;
    }
    match &**e {
        Node::Sort(l) => *l < max_level,
        Node::Unit(l) | Node::Triv(l) | Node::Empty(l) | Node::SEmpty(l) => *l <= max_level,
        Node::Wf(l, a, b) => {
            *l < max_level
                && expr_levels_within(a, max_level, seen)
                && expr_levels_within(b, max_level, seen)
        }
        Node::Supf(l, a, b, c, d) => {
            *l < max_level
                && expr_levels_within(a, max_level, seen)
                && expr_levels_within(b, max_level, seen)
                && expr_levels_within(c, max_level, seen)
                && expr_levels_within(d, max_level, seen)
        }
        _ => {
            let mut ok = true;
            for_each_child(e, |c, _| {
                if ok && !expr_levels_within(c, max_level, seen) {
                    ok = false;
                }
            });
            ok
        }
    }
}

/// True when both `decl.ty` and optional `decl.body` fit within `max_level`.
pub fn decl_levels_within(decl: &Decl, max_level: Level) -> bool {
    let mut seen = HashSet::new();
    if !expr_levels_within(&decl.ty, max_level, &mut seen) {
        return false;
    }
    if let Some(body) = &decl.body {
        if !expr_levels_within(body, max_level, &mut seen) {
            return false;
        }
    }
    true
}

/// Outcome for one declaration in `check_env`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeclStatus {
    /// Checked and added to the trusted `Env`.
    Verified,
    /// Admitted as an axiom (only when `allow_axioms` is true and `body` is `None`).
    Axiom,
    /// Exceeded `fuel_per_decl`; NOT added to `Env`. Any later declaration
    /// mentioning it is poisoned (`SkippedDependsOn`).
    SkippedFuel,
    /// Not checked because it references one or more skipped/rejected
    /// declarations; NOT added to `Env`.
    SkippedDependsOn(Vec<u32>),
    /// Ill-typed or malformed; NOT added to `Env`.
    Rejected(Error),
}

/// Result of checking a full declaration sequence.
pub struct CheckReport {
    pub env: Env,
    pub statuses: Vec<DeclStatus>,
    /// Fuel consumed per declaration (`0` when skipped before checking).
    pub fuel_used: Vec<u64>,
    /// Substitution-node budget consumed per declaration.
    pub subst_used: Vec<u64>,
    /// Wall-clock microseconds spent per declaration (`0` when skipped before checking).
    pub elapsed_us: Vec<u64>,
}

impl CheckReport {
    pub fn verified_count(&self) -> usize {
        self.statuses.iter().filter(|s| matches!(s, DeclStatus::Verified)).count()
    }

    pub fn skipped_fuel_count(&self) -> usize {
        self.statuses.iter().filter(|s| matches!(s, DeclStatus::SkippedFuel)).count()
    }

    pub fn skipped_dep_count(&self) -> usize {
        self.statuses.iter().filter(|s| matches!(s, DeclStatus::SkippedDependsOn(_))).count()
    }

    pub fn rejected_count(&self) -> usize {
        self.statuses.iter().filter(|s| matches!(s, DeclStatus::Rejected(_))).count()
    }
}

/// Collect every `Const(id)` reachable in `e` (DAG-aware via pointer set).
fn collect_consts(e: &Expr, seen: &mut FastSet<usize>, out: &mut Vec<u32>) {
    if !seen.insert(e.ptr_id()) {
        return;
    }
    if let Node::Const(id) = &**e {
        out.push(*id);
        return;
    }
    for_each_child(e, |c, _| collect_consts(c, seen, out));
}

/// True when any `IsType` judgment for `e` guarantees `∃ l, HasType e (Sort l)`
/// (i.e. `e` cannot be top universe `Sort(u64::MAX)` or a top-universe `Pi`).
/// Used to soundly elide redundant `infer_sort(ty)` when `infer(a) == ty`.
#[inline]
fn is_small_type_head(e: &Expr) -> bool {
    !matches!(&**e, Node::Sort(_) | Node::Pi(_, _))
}

/// True for atomic leaf nodes whose `infer` is already O(1) (no cache needed).
#[inline]
fn is_atomic_leaf(e: &Expr) -> bool {
    matches!(
        &**e,
        Node::Var(_)
            | Node::Const(_)
            | Node::Sort(_)
            | Node::Unit(_)
            | Node::Triv(_)
            | Node::Empty(_)
            | Node::SEmpty(_)
            | Node::Nat
            | Node::Zero
            | Node::NatLit(_)
    )
}

/// Single-declaration checker shared identically by serial and speculative parallel paths.
fn check_one_decl(
    env: &Env,
    idx: usize,
    decl: &Decl,
    config: CheckConfig,
    subst_limit: u64,
) -> (Option<Decl>, DeclStatus, u64, u64, u64) {
    let mut refs = Vec::new();
    let mut seen = FastSet::default();
    collect_consts(&decl.ty, &mut seen, &mut refs);
    if let Some(body) = &decl.body {
        collect_consts(body, &mut seen, &mut refs);
    }

    // Check dependency scope and poison propagation first.
    let mut bad_deps = Vec::new();
    let mut out_of_scope = None;
    for &r in &refs {
        if (r as usize) >= idx {
            out_of_scope = Some(r);
            break;
        }
        if env.get(r).is_none() {
            bad_deps.push(r);
        }
    }
    if let Some(r) = out_of_scope {
        return (None, DeclStatus::Rejected(Error::UnknownConst(r)), 0, 0, 0);
    }
    if !bad_deps.is_empty() {
        bad_deps.sort_unstable();
        bad_deps.dedup();
        return (None, DeclStatus::SkippedDependsOn(bad_deps), 0, 0, 0);
    }

    if decl.body.is_none() && !config.allow_axioms {
        return (
            None,
            DeclStatus::Rejected(Error::AxiomDisallowed(decl.name.clone())),
            0,
            0,
            0,
        );
    }

    if let Some(max_level) = config.max_level {
        if !decl_levels_within(decl, max_level) {
            return (None, DeclStatus::Rejected(Error::LevelOverflow), 0, 0, 0);
        }
    }

    let t0 = Instant::now();
    let mut budget = Budget::new(config.fuel_per_decl);
    budget.subst_fuel = config
        .fuel_per_decl
        .saturating_mul(crate::reduce::SUBST_FUEL_PER_STEP)
        .min(subst_limit);
    let init_subst = budget.subst_fuel;
    let mut ctx = Ctx::new();
    let verdict = infer_sort(env, &mut ctx, &decl.ty, &mut budget).and_then(|_| {
        if let Some(body) = &decl.body {
            check(env, &mut ctx, body, &decl.ty, &mut budget)
        } else {
            Ok(())
        }
    });
    let fuel_u = config.fuel_per_decl.saturating_sub(budget.fuel);
    let subst_u = init_subst.saturating_sub(budget.subst_fuel);
    let us = t0.elapsed().as_micros() as u64;

    match verdict {
        Ok(()) => {
            let status = if decl.body.is_some() {
                DeclStatus::Verified
            } else {
                DeclStatus::Axiom
            };
            (Some(decl.clone()), status, fuel_u, subst_u, us)
        }
        Err(Error::OutOfFuel) => (None, DeclStatus::SkippedFuel, fuel_u, subst_u, us),
        Err(err) => (None, DeclStatus::Rejected(err), fuel_u, subst_u, us),
    }
}

/// Check declarations `0..decls.len()` in order with sound fuel-skipping.
///
/// Every accepted declaration is guaranteed well-typed in the verified prefix
/// of `Env`, with empty local context. Any declaration that hits `OutOfFuel`
/// or fails type checking leaves its slot as `None` so nothing can depend on it.
pub fn check_env(decls: &[Decl], config: CheckConfig) -> CheckReport {
    check_env_with_subst_limit(decls, config, crate::reduce::MAX_SUBST_FUEL)
}

/// Explicit per-declaration substitution cap for resource-limited batch runs.
/// Step fuel and the proportional limit on substitution visits still apply.
pub fn check_env_with_subst_limit(
    decls: &[Decl],
    config: CheckConfig,
    subst_limit: u64,
) -> CheckReport {
    check_env_serial_inner(decls, config, subst_limit, false)
}

fn fmt_sec_ms(ms: u64) -> String {
    let tenths = ms / 100;
    format!("{}.{}s", tenths / 10, tenths % 10)
}

struct ActiveDecl {
    name: String,
    start: Instant,
}

struct ProgressState {
    done: usize,
    verified: usize,
    failed: usize,
    slowest_us: u64,
    slowest_name: String,
    last_report: Instant,
    reported_final: bool,
    active: HashMap<usize, ActiveDecl>,
}

impl ProgressState {
    fn new(start: Instant) -> Self {
        Self {
            done: 0,
            verified: 0,
            failed: 0,
            slowest_us: 0,
            slowest_name: String::new(),
            last_report: start,
            reported_final: false,
            active: HashMap::new(),
        }
    }

    fn format_line(&self, total: usize, start_all: Instant, now: Instant) -> String {
        let elapsed = fmt_sec_ms(now.duration_since(start_all).as_millis() as u64);
        let counts = if self.failed == 0 {
            format!("{}/{total} verified", self.verified)
        } else {
            format!(
                "{}/{total} done ({} verified, {} non-verified)",
                self.done, self.verified, self.failed
            )
        };
        let slowest = if self.slowest_name.is_empty() {
            "none".to_string()
        } else {
            format!("{} ({})", self.slowest_name, fmt_sec_ms(self.slowest_us / 1000))
        };
        let mut active_list: Vec<(usize, &ActiveDecl)> =
            self.active.iter().map(|(&idx, a)| (idx, a)).collect();
        active_list.sort_by(|a, b| a.1.start.cmp(&b.1.start).then_with(|| a.0.cmp(&b.0)));
        let active_str = if active_list.is_empty() {
            "none".to_string()
        } else {
            let parts: Vec<String> = active_list
                .iter()
                .take(4)
                .map(|(idx, act)| {
                    format!(
                        "#{idx} {} ({})",
                        act.name,
                        fmt_sec_ms(now.duration_since(act.start).as_millis() as u64)
                    )
                })
                .collect();
            let base = parts.join(", ");
            if active_list.len() > 4 {
                format!("{base}, ... (+{})", active_list.len() - 4)
            } else {
                base
            }
        };
        format!("[k0-check] {counts} ({elapsed}) | slowest: {slowest} | active: {active_str}")
    }
}

fn emit_progress_line(line: &str) {
    let mut err = std::io::stderr().lock();
    let _ = writeln!(err, "{line}");
    let _ = err.flush();
}

fn check_env_serial_inner(
    decls: &[Decl],
    config: CheckConfig,
    subst_limit: u64,
    progress: bool,
) -> CheckReport {
    let mut env = Env::new();
    let n = decls.len();
    let mut statuses = Vec::with_capacity(n);
    let mut fuel_used = Vec::with_capacity(n);
    let mut subst_used = Vec::with_capacity(n);
    let mut elapsed_us = Vec::with_capacity(n);

    let start_all = Instant::now();
    let mut prog_state = ProgressState::new(start_all);

    for (idx, decl) in decls.iter().enumerate() {
        let (slot, status, fuel_u, subst_u, us) =
            check_one_decl(&env, idx, decl, config, subst_limit);
        let is_verified = matches!(status, DeclStatus::Verified);
        env.push(slot);
        statuses.push(status);
        fuel_used.push(fuel_u);
        subst_used.push(subst_u);
        elapsed_us.push(us);

        if progress {
            prog_state.done += 1;
            if is_verified {
                prog_state.verified += 1;
            } else {
                prog_state.failed += 1;
            }
            if us > prog_state.slowest_us || prog_state.slowest_name.is_empty() {
                prog_state.slowest_us = us;
                prog_state.slowest_name = decl.name.clone();
            }
            let now = Instant::now();
            if now.duration_since(prog_state.last_report) >= Duration::from_secs(2) || idx + 1 == n
            {
                prog_state.last_report = now;
                emit_progress_line(&prog_state.format_line(n, start_all, now));
            }
        }
    }

    CheckReport {
        env,
        statuses,
        fuel_used,
        subst_used,
        elapsed_us,
    }
}

/// Bounded speculative parallel environment check over a parsed `WireProgram`.
///
/// Mirrors `k0_lean`'s `FastParallel` architecture:
/// - Spawns `jobs` (bounded, default 4) worker threads via `std::thread::scope`.
/// - Each worker materializes its own thread-local `Rc`-backed DAG once (~0.05s,
///   zero atomic RC contention, `#![forbid(unsafe_code)]`) and reuses a single
///   O(1)-prefix `Env` (`env.set_limit(idx)`).
/// - Workers steal declaration indices in descending order so heavy late theorems
///   start at `t = 0`.
/// - Results are joined in ascending order; if any declaration `k` fails to enter
///   `Env` (neither `Verified` nor `Axiom`), checking finishes serially from `k + 1`,
///   guaranteeing exact status/fuel/subst parity with `check_env_with_subst_limit`.
pub fn check_wire_parallel(
    prog: &WireProgram,
    config: CheckConfig,
    subst_limit: u64,
    jobs: usize,
    progress: bool,
) -> CheckReport {
    let n = prog.decls.len();
    if jobs <= 1 || n <= 1 {
        let decls = prog.materialize();
        return check_env_serial_inner(&decls, config, subst_limit, progress);
    }

    let worker_count = jobs.max(1).min(n);
    let next_idx = AtomicUsize::new(n);
    let finished = AtomicBool::new(false);
    let start_all = Instant::now();
    let progress_state = Mutex::new(ProgressState::new(start_all));

    type WorkerItem = (usize, DeclStatus, u64, u64, u64);
    let mut chunks: Vec<Vec<WorkerItem>> = Vec::with_capacity(worker_count);

    std::thread::scope(|scope| {
        let heartbeat = if progress {
            Some(scope.spawn(|| {
                while !finished.load(Ordering::Acquire) {
                    std::thread::sleep(Duration::from_millis(150));
                    if finished.load(Ordering::Acquire) {
                        break;
                    }
                    let line_opt = {
                        let mut st = progress_state.lock().unwrap();
                        let now = Instant::now();
                        if now.duration_since(st.last_report) >= Duration::from_secs(5) {
                            st.last_report = now;
                            Some(st.format_line(n, start_all, now))
                        } else {
                            None
                        }
                    };
                    if let Some(line) = line_opt {
                        emit_progress_line(&line);
                    }
                }
            }))
        } else {
            None
        };

        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            handles.push(scope.spawn(|| {
                let local_decls = prog.materialize();
                let full_slots: Vec<Option<Decl>> =
                    local_decls.iter().cloned().map(Some).collect();
                let mut env = Env::from_slots(full_slots, 0);
                let mut local_res: Vec<WorkerItem> = Vec::new();

                loop {
                    let mut cur = next_idx.load(Ordering::Acquire);
                    let idx = loop {
                        let Some(idx) = cur.checked_sub(1) else { break None };
                        match next_idx.compare_exchange_weak(
                            cur, idx, Ordering::AcqRel, Ordering::Acquire,
                        ) {
                            Ok(_) => break Some(idx),
                            Err(actual) => cur = actual,
                        }
                    };
                    let Some(idx) = idx else { break };
                    let decl = &local_decls[idx];
                    if progress {
                        let mut st = progress_state.lock().unwrap();
                        st.active.insert(
                            idx,
                            ActiveDecl {
                                name: decl.name.clone(),
                                start: Instant::now(),
                            },
                        );
                    }
                    env.set_limit(idx);
                    let (_slot, status, fuel_u, subst_u, us) =
                        check_one_decl(&env, idx, decl, config, subst_limit);
                    if progress {
                        let is_verified = matches!(status, DeclStatus::Verified);
                        let line_opt = {
                            let mut st = progress_state.lock().unwrap();
                            st.active.remove(&idx);
                            st.done += 1;
                            if is_verified {
                                st.verified += 1;
                            } else {
                                st.failed += 1;
                            }
                            if us > st.slowest_us || st.slowest_name.is_empty() {
                                st.slowest_us = us;
                                st.slowest_name = decl.name.clone();
                            }
                            let now = Instant::now();
                            if now.duration_since(st.last_report) >= Duration::from_secs(2) {
                                st.last_report = now;
                                if st.done == n {
                                    st.reported_final = true;
                                }
                                Some(st.format_line(n, start_all, now))
                            } else {
                                None
                            }
                        };
                        if let Some(line) = line_opt {
                            emit_progress_line(&line);
                        }
                    }
                    local_res.push((idx, status, fuel_u, subst_u, us));
                }

                local_res
            }));
        }

        for h in handles {
            chunks.push(h.join().expect("k0-check worker thread panicked"));
        }
        finished.store(true, Ordering::Release);
        if let Some(hb) = heartbeat {
            let _ = hb.join();
        }
    });

    let mut statuses: Vec<Option<DeclStatus>> = vec![None; n];
    let mut fuel_used: Vec<u64> = vec![0; n];
    let mut subst_used: Vec<u64> = vec![0; n];
    let mut elapsed_us: Vec<u64> = vec![0; n];

    for chunk in chunks {
        for (idx, status, fuel_u, subst_u, us) in chunk {
            statuses[idx] = Some(status);
            fuel_used[idx] = fuel_u;
            subst_used[idx] = subst_u;
            elapsed_us[idx] = us;
        }
    }

    let mut final_statuses: Vec<DeclStatus> = statuses
        .into_iter()
        .map(|s| s.expect("internal error: missing parallel check result"))
        .collect();

    let first_missing = final_statuses
        .iter()
        .position(|s| !matches!(s, DeclStatus::Verified | DeclStatus::Axiom));

    let main_decls = prog.materialize();
    match first_missing {
        None => {
            if progress {
                let st = progress_state.lock().unwrap();
                if !st.reported_final {
                    let now = Instant::now();
                    emit_progress_line(&st.format_line(n, start_all, now));
                }
            }
            let env = Env::from_slots(main_decls.into_iter().map(Some).collect(), n);
            CheckReport {
                env,
                statuses: final_statuses,
                fuel_used,
                subst_used,
                elapsed_us,
            }
        }
        Some(k) => {
            if progress {
                let elapsed = fmt_sec_ms(start_all.elapsed().as_millis() as u64);
                emit_progress_line(&format!(
                    "[k0-check] first non-admitted at #{k} {} ({elapsed}); finishing serially from #{}",
                    main_decls[k].name,
                    k + 1
                ));
            }
            let mut slots: Vec<Option<Decl>> = Vec::with_capacity(n);
            for d in &main_decls[..k] {
                slots.push(Some(d.clone()));
            }
            slots.push(None);
            let mut env = Env::from_slots(slots, k + 1);
            for idx in (k + 1)..n {
                let (slot, status, fuel_u, subst_u, us) =
                    check_one_decl(&env, idx, &main_decls[idx], config, subst_limit);
                env.push(slot);
                final_statuses[idx] = status;
                fuel_used[idx] = fuel_u;
                subst_used[idx] = subst_u;
                elapsed_us[idx] = us;
            }
            CheckReport {
                env,
                statuses: final_statuses,
                fuel_used,
                subst_used,
                elapsed_us,
            }
        }
    }
}
