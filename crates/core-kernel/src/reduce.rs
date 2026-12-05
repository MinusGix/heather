//! Fuel-bounded weak-head reduction (`whnf`) for `K0`.
//!
//! Straightforward substitution reduction with no closures, runs, transducers,
//! or memo tables. The outer loop is iterative so long tail-reduction chains
//! run in constant stack space.

use crate::check::Error;
use crate::expr::{Env, Expr, Node, lam, mk_fin, mk_nth, rc, var};
use crate::subst::{lift, subst, subst2, subst3};

/// Default maximum recursion depth across `whnf`, `conv`, and `check`.
pub const DEFAULT_MAX_DEPTH: u32 = 1024;

/// Shared step and recursion-depth budget for reduction, conversion, and typing.
#[derive(Debug, Clone, Copy)]
pub struct Budget {
    pub fuel: u64,
    pub depth: u32,
    pub max_depth: u32,
}

impl Budget {
    pub fn new(fuel: u64) -> Self {
        Self {
            fuel,
            depth: 0,
            max_depth: DEFAULT_MAX_DEPTH,
        }
    }

    pub fn with_max_depth(fuel: u64, max_depth: u32) -> Self {
        Self {
            fuel,
            depth: 0,
            max_depth,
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

/// Weak-head normalize `e`. When `unfold_delta` is false, global definitions
/// (`Const`) stay folded so conversion can attempt a same-head meet first.
pub fn whnf(env: &Env, e: &Expr, unfold_delta: bool, budget: &mut Budget) -> Result<Expr, Error> {
    budget.with_depth(|budget| whnf_inner(env, e, unfold_delta, budget))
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

            Node::App(fun, arg) => {
                let f = whnf(env, fun, unfold_delta, budget)?;
                if let Node::Lam(_, body) = &*f {
                    cur = subst(body, arg);
                    continue;
                }
                return Ok(if std::rc::Rc::ptr_eq(&f, fun) {
                    cur
                } else {
                    rc(Node::App(f, arg.clone()))
                });
            }

            Node::Fst(p) => {
                let p_w = whnf(env, p, unfold_delta, budget)?;
                if let Node::Pair(_, _, a, _) = &*p_w {
                    cur = a.clone();
                    continue;
                }
                return Ok(if std::rc::Rc::ptr_eq(&p_w, p) {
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
                return Ok(if std::rc::Rc::ptr_eq(&p_w, p) {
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
                        cur = subst2(step, &k, &ih);
                        continue;
                    }
                    Node::Succ(k) => {
                        let ih = rc(Node::ElimNat(
                            motive.clone(),
                            base.clone(),
                            step.clone(),
                            k.clone(),
                        ));
                        cur = subst2(step, k, &ih);
                        continue;
                    }
                    _ => {
                        return Ok(if std::rc::Rc::ptr_eq(&s, scrut) {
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
                        cur = subst(case_l, a);
                        continue;
                    }
                    Node::Inr(_, _, b) => {
                        cur = subst(case_r, b);
                        continue;
                    }
                    _ => {
                        return Ok(if std::rc::Rc::ptr_eq(&s, scrut) {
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
                return Ok(if std::rc::Rc::ptr_eq(&s, eq) {
                    cur
                } else {
                    rc(Node::J(motive.clone(), base.clone(), s))
                });
            }

            Node::ElimSquash(motive, case, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                if let Node::MkSquash(_, a) = &*s {
                    cur = subst(case, a);
                    continue;
                }
                return Ok(if std::rc::Rc::ptr_eq(&s, scrut) {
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
                return Ok(if std::rc::Rc::ptr_eq(&s, scrut) {
                    cur
                } else {
                    rc(Node::UnsquashEmpty(s))
                });
            }

            Node::ElimW(motive, step, scrut) => {
                let s = whnf(env, scrut, unfold_delta, budget)?;
                if let Node::Sup(_, pos, a, f) = &*s {
                    // ih := λ(y : pos[a]). elim_W(motive↑¹, step↑¹, f↑¹ y)
                    let dom = subst(pos, a);
                    let ih_body = rc(Node::ElimW(
                        lift(motive, 1, 1),
                        lift(step, 1, 3),
                        rc(Node::App(lift(f, 1, 0), var(0))),
                    ));
                    let ih = lam(dom, ih_body);
                    cur = subst3(step, a, f, &ih);
                    continue;
                }
                return Ok(if std::rc::Rc::ptr_eq(&s, scrut) {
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
                    let n_a = subst(arity, a);
                    let dom = mk_fin(&n_a);
                    let child = mk_nth(
                        *l,
                        &lift(&wf_ty, 1, 0),
                        &lift(&n_a, 1, 0),
                        &lift(cs, 1, 0),
                        &var(0),
                    );
                    let ih_body = rc(Node::ElimWf(
                        lift(motive, 1, 1),
                        lift(step, 1, 3),
                        child,
                    ));
                    let ih = lam(dom, ih_body);
                    cur = subst3(step, a, cs, &ih);
                    continue;
                }
                return Ok(if std::rc::Rc::ptr_eq(&s, scrut) {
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
