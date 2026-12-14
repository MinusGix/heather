//! Fuel-bounded weak-head reduction (`whnf`) for `K0`.
//!
//! Substitution reduction with a bounded per-environment memo table.
//! The outer loop is iterative so long tail-reduction chains
//! run in constant stack space.

use crate::check::Error;
use crate::expr::{Env, Expr, Node, lam, mk_fin, mk_nth, rc, var};
use crate::hash::FastMap;
use crate::subst::{lift_b, subst_b, subst_many_b, subst2_b, subst3_b};

/// Default maximum recursion depth across `whnf`, `conv`, and `check`.
pub const DEFAULT_MAX_DEPTH: u32 = 1024;

/// Default substitution-node budget multiplier per unit of step fuel.
pub const SUBST_FUEL_PER_STEP: u64 = 64;

/// Each visit can allocate a new expression, which may remain reachable
/// through the per-declaration memo tables. Raising the reduction budget
/// must not also permit billions of live substitution nodes.
pub const MAX_SUBST_FUEL: u64 = 32_000_000;

/// Shared step, recursion-depth, and per-declaration WHNF memoization budget.
#[derive(Debug, Clone)]
pub struct Budget {
    pub fuel: u64,
    /// Separate open-node visit budget for `lift_b`/`subst_at_b` (`O(fuel)`),
    /// preventing shared-DAG substitution blowup without disturbing step-fuel
    /// accounting on normal proofs.
    pub subst_fuel: u64,
    pub depth: u32,
    pub max_depth: u32,
    revision: Option<std::rc::Rc<()>>,
    /// Structural equality also finds independently lifted copies of the same
    /// term. Expr hashes are cached and collisions are checked by exact equality.
    /// WHNF is independent of the local context, but not of the global revision.
    whnf_memo: FastMap<(Expr, bool), Expr>,
    memo_start: u64,
}

impl Budget {
    pub fn new(fuel: u64) -> Self {
        Self::with_max_depth(fuel, DEFAULT_MAX_DEPTH)
    }

    pub fn with_max_depth(fuel: u64, max_depth: u32) -> Self {
        Self {
            fuel,
            subst_fuel: fuel.saturating_mul(SUBST_FUEL_PER_STEP).min(MAX_SUBST_FUEL),
            depth: 0,
            max_depth,
            revision: None,
            whnf_memo: FastMap::default(),
            memo_start: 0,
        }
    }

    #[inline]
    pub fn spend(&mut self) -> Result<(), Error> {
        if self.fuel == 0 {
            return Err(Error::OutOfFuel);
        }
        self.fuel -= 1;
        Ok(())
    }

    /// Consume 1 open-node visit from `subst_fuel`. Returns `false` on exhaustion.
    #[inline]
    pub fn spend_subst_node(&mut self) -> bool {
        if self.subst_fuel == 0 {
            return false;
        }
        self.subst_fuel -= 1;
        true
    }

    /// Run `f` with recursion depth incremented by 1, rejecting past `max_depth`.
    #[inline]
    pub fn with_depth<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        if self.depth >= self.max_depth {
            return Err(Error::DepthLimit);
        }
        self.depth += 1;
        let res = f(self);
        self.depth -= 1;
        res
    }
}

/// True for expressions already in WHNF regardless of `unfold_delta`.
#[inline]
fn is_immediate_whnf(e: &Expr, unfold_delta: bool) -> bool {
    match &**e {
        Node::Var(_)
        | Node::Sort(_)
        | Node::Pi(_, _)
        | Node::Lam(_, _)
        | Node::Sigma(_, _)
        | Node::Pair(_, _, _, _)
        | Node::Unit(_)
        | Node::Triv(_)
        | Node::Empty(_)
        | Node::Sum(_, _)
        | Node::Inl(_, _, _)
        | Node::Inr(_, _, _)
        | Node::Nat
        | Node::Zero
        | Node::NatLit(_)
        | Node::Succ(_)
        | Node::Id(_, _, _)
        | Node::Refl(_, _)
        | Node::SEq(_, _, _)
        | Node::SRefl(_, _)
        | Node::SEmpty(_)
        | Node::Squash(_)
        | Node::MkSquash(_, _)
        | Node::W(_, _)
        | Node::Sup(_, _, _, _)
        | Node::Wf(_, _, _)
        | Node::Supf(_, _, _, _, _) => true,
        Node::Const(_) => !unfold_delta,
        _ => false,
    }
}

/// Weak-head normalize `e`. When `unfold_delta` is false, global definitions
/// (`Const`) stay folded so conversion can attempt a same-head meet first.
pub fn whnf(env: &Env, e: &Expr, unfold_delta: bool, budget: &mut Budget) -> Result<Expr, Error> {
    if is_immediate_whnf(e, unfold_delta) {
        return Ok(e.clone());
    }
    // Release old reduction graphs periodically. Counting visits as well as
    // keys matters when a small number of entries retain very large results.
    if env.sync_revision(&mut budget.revision)
        || budget.whnf_memo.len() >= 16_384
        || budget.memo_start.abs_diff(budget.subst_fuel) >= 1_000_000
    {
        budget.whnf_memo.clear();
        budget.memo_start = budget.subst_fuel;
    }
    let key = (e.clone(), unfold_delta);
    if let Some(cached) = budget.whnf_memo.get(&key) {
        return Ok(cached.clone());
    }
    let res = budget.with_depth(|budget| whnf_inner(env, e, unfold_delta, budget))?;
    budget.whnf_memo.insert(key, res.clone());
    Ok(res)
}

fn whnf_inner(env: &Env, e: &Expr, unfold_delta: bool, budget: &mut Budget) -> Result<Expr, Error> {
    let mut cur = e.clone();
    loop {
        budget.spend()?;
        match &*cur {
            Node::Const(id) if unfold_delta => {
                if let Some(body) = env.body(*id) {
                    cur = body.clone();
                    continue;
                }
                return Ok(cur);
            }

            Node::App(f0, a0) => {
                // Zero-allocation fast path for single-argument applications.
                if !matches!(&**f0, Node::App(_, _)) {
                    let f = whnf(env, f0, unfold_delta, budget)?;
                    if let Node::Lam(_, body) = &*f {
                        cur = subst_b(body, a0, budget)?;
                        continue;
                    }
                    return Ok(if Expr::ptr_eq(&f, f0) {
                        cur
                    } else {
                        rc(Node::App(f, a0.clone()))
                    });
                }
                // Unroll application spine and batch multi-arg β-redexes via `subst_many_b`.
                let mut args_rev: Vec<Expr> = Vec::new();
                let mut head = cur.clone();
                while let Node::App(f, a) = &*head {
                    args_rev.push(a.clone());
                    head = f.clone();
                }
                args_rev.reverse();
                let f = whnf(env, &head, unfold_delta, budget)?;
                let mut body = f.clone();
                let mut consumed = 0usize;
                while consumed < args_rev.len() {
                    if let Node::Lam(_, b) = &*body {
                        body = b.clone();
                        consumed += 1;
                    } else {
                        break;
                    }
                }
                if consumed > 0 {
                    let mut next = subst_many_b(&body, &args_rev[..consumed], budget)?;
                    for rem_arg in &args_rev[consumed..] {
                        next = rc(Node::App(next, rem_arg.clone()));
                    }
                    cur = next;
                    continue;
                }
                if Expr::ptr_eq(&f, &head) {
                    return Ok(cur);
                }
                let mut rebuilt = f;
                for arg in args_rev {
                    rebuilt = rc(Node::App(rebuilt, arg));
                }
                return Ok(rebuilt);
            }

            Node::Fst(p) => {
                let p_w = whnf(env, p, unfold_delta, budget)?;
                if let Node::Pair(_, _, a, _) = &*p_w {
                    cur = a.clone();
                    continue;
                }
                return Ok(if Expr::ptr_eq(&p_w, p) {
                    cur
                } else {
                    rc(Node::Fst(p_w))
                });
            }

            Node::Snd(p) => {
                let p_w = whnf(env, p, unfold_delta, budget)?;
                if let Node::Pair(_, _, _, b) = &*p_w {
                    cur = b.clone();
                    continue;
                }
                return Ok(if Expr::ptr_eq(&p_w, p) {
                    cur
                } else {
                    rc(Node::Snd(p_w))
                });
            }

            Node::ElimNat(motive, base, step, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                match &*s {
                    Node::Zero | Node::NatLit(0) => {
                        cur = base.clone();
                        continue;
                    }
                    Node::NatLit(n) => {
                        let k = rc(if *n == 1 { Node::Zero } else { Node::NatLit(*n - 1) });
                        let ih = rc(Node::ElimNat(
                            motive.clone(),
                            base.clone(),
                            step.clone(),
                            k.clone(),
                        ));
                        cur = subst2_b(step, &k, &ih, budget)?;
                        continue;
                    }
                    Node::Succ(k) => {
                        let ih = rc(Node::ElimNat(
                            motive.clone(),
                            base.clone(),
                            step.clone(),
                            k.clone(),
                        ));
                        cur = subst2_b(step, k, &ih, budget)?;
                        continue;
                    }
                    _ => {
                        return Ok(if Expr::ptr_eq(&s, scrut) {
                            cur
                        } else {
                            rc(Node::ElimNat(motive.clone(), base.clone(), step.clone(), s))
                        });
                    }
                }
            }

            Node::Case(motive, case_l, case_r, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                match &*s {
                    Node::Inl(_, _, a) => {
                        cur = subst_b(case_l, a, budget)?;
                        continue;
                    }
                    Node::Inr(_, _, b) => {
                        cur = subst_b(case_r, b, budget)?;
                        continue;
                    }
                    _ => {
                        return Ok(if Expr::ptr_eq(&s, scrut) {
                            cur
                        } else {
                            rc(Node::Case(motive.clone(), case_l.clone(), case_r.clone(), s))
                        });
                    }
                }
            }

            Node::J(motive, base, eq) => {
                let s = whnf(env, eq, unfold_delta, budget)?;
                if let Node::Refl(_, _) = &*s {
                    cur = base.clone();
                    continue;
                }
                return Ok(if Expr::ptr_eq(&s, eq) {
                    cur
                } else {
                    rc(Node::J(motive.clone(), base.clone(), s))
                });
            }

            Node::ElimSquash(motive, case, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                if let Node::MkSquash(_, a) = &*s {
                    cur = subst_b(case, a, budget)?;
                    continue;
                }
                return Ok(if Expr::ptr_eq(&s, scrut) {
                    cur
                } else {
                    rc(Node::ElimSquash(motive.clone(), case.clone(), s))
                });
            }

            Node::UnsquashEmpty(scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                if let Node::MkSquash(_, a) = &*s {
                    cur = a.clone();
                    continue;
                }
                return Ok(if Expr::ptr_eq(&s, scrut) {
                    cur
                } else {
                    rc(Node::UnsquashEmpty(s))
                });
            }

            Node::ElimW(motive, step, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                if let Node::Sup(_, pos, a, f) = &*s {
                    // ih := λ(y : pos[a]). elim_W(motive↑¹, step↑¹, f↑¹ y)
                    let dom = subst_b(pos, a, budget)?;
                    let ih_body = rc(Node::ElimW(
                        lift_b(motive, 1, 1, budget)?,
                        lift_b(step, 1, 3, budget)?,
                        rc(Node::App(lift_b(f, 1, 0, budget)?, var(0))),
                    ));
                    let ih = lam(dom, ih_body);
                    cur = subst3_b(step, a, f, &ih, budget)?;
                    continue;
                }
                return Ok(if Expr::ptr_eq(&s, scrut) {
                    cur
                } else {
                    rc(Node::ElimW(motive.clone(), step.clone(), s))
                });
            }

            Node::ElimWf(motive, step, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                if let Node::Supf(l, shape, arity, a, cs) = &*s {
                    // ih := λ(i : Fin(arity[a])). elim_Wf(motive↑¹, step↑¹, nth(Wf↑¹, arity[a]↑¹, cs↑¹, i))
                    let wf_ty = rc(Node::Wf(*l, shape.clone(), arity.clone()));
                    let n_a = subst_b(arity, a, budget)?;
                    let dom = mk_fin(&n_a);
                    let child = mk_nth(
                        *l,
                        &lift_b(&wf_ty, 1, 0, budget)?,
                        &lift_b(&n_a, 1, 0, budget)?,
                        &lift_b(cs, 1, 0, budget)?,
                        &var(0),
                    );
                    let ih_body = rc(Node::ElimWf(
                        lift_b(motive, 1, 1, budget)?,
                        lift_b(step, 1, 3, budget)?,
                        child,
                    ));
                    let ih = lam(dom, ih_body);
                    cur = subst3_b(step, a, cs, &ih, budget)?;
                    continue;
                }
                return Ok(if Expr::ptr_eq(&s, scrut) {
                    cur
                } else {
                    rc(Node::ElimWf(motive.clone(), step.clone(), s))
                });
            }

            _ => return Ok(cur),
        }
    }
}

/// If `e` is a spine headed by a defined `Const(id)`, return `Some(id)`.
pub fn delta_head(env: &Env, e: &Expr) -> Option<u32> {
    let mut cur = e;
    loop {
        match &**cur {
            Node::Const(id) => return env.body(*id).map(|_| *id),
            Node::App(f, _) => cur = f,
            Node::Fst(p) | Node::Snd(p) => cur = p,
            Node::ElimEmpty(_, s)
            | Node::ElimSEmpty(_, s)
            | Node::Case(_, _, _, s)
            | Node::ElimNat(_, _, _, s)
            | Node::J(_, _, s)
            | Node::ElimSquash(_, _, s)
            | Node::UnsquashEmpty(s)
            | Node::ElimW(_, _, s)
            | Node::ElimWf(_, _, s) => cur = s,
            _ => return None,
        }
    }
}

/// Replace the defined `Const` at the head of `e`'s elimination spine with its
/// body once (one δ-step).
pub fn unfold_head_once(env: &Env, e: &Expr) -> Option<Expr> {
    match &**e {
        Node::Const(id) => env.body(*id).cloned(),
        Node::App(f, a) => Some(rc(Node::App(unfold_head_once(env, f)?, a.clone()))),
        Node::Fst(p) => Some(rc(Node::Fst(unfold_head_once(env, p)?))),
        Node::Snd(p) => Some(rc(Node::Snd(unfold_head_once(env, p)?))),
        Node::ElimEmpty(m, s) => Some(rc(Node::ElimEmpty(m.clone(), unfold_head_once(env, s)?))),
        Node::ElimSEmpty(m, s) => Some(rc(Node::ElimSEmpty(m.clone(), unfold_head_once(env, s)?))),
        Node::Case(m, cl, cr, s) => Some(rc(Node::Case(
            m.clone(),
            cl.clone(),
            cr.clone(),
            unfold_head_once(env, s)?,
        ))),
        Node::ElimNat(m, b, st, s) => Some(rc(Node::ElimNat(
            m.clone(),
            b.clone(),
            st.clone(),
            unfold_head_once(env, s)?,
        ))),
        Node::J(m, b, s) => Some(rc(Node::J(m.clone(), b.clone(), unfold_head_once(env, s)?))),
        Node::ElimSquash(m, c, s) => {
            Some(rc(Node::ElimSquash(m.clone(), c.clone(), unfold_head_once(env, s)?)))
        }
        Node::UnsquashEmpty(s) => Some(rc(Node::UnsquashEmpty(unfold_head_once(env, s)?))),
        Node::ElimW(m, st, s) => {
            Some(rc(Node::ElimW(m.clone(), st.clone(), unfold_head_once(env, s)?)))
        }
        Node::ElimWf(m, st, s) => {
            Some(rc(Node::ElimWf(m.clone(), st.clone(), unfold_head_once(env, s)?)))
        }
        _ => None,
    }
}
