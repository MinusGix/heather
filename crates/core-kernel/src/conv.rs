//! Type-directed definitional equality (`is_def_eq`) for `K0`.
//!
//! Decides β/ι/δ conversion with:
//! - η for `Pi`, `Sigma`, and `Unit`,
//! - definitional proof irrelevance for `SEq`, `SEmpty`, and `Squash`,
//! - simple δ-lazy same-head rendezvous (newer global unfolds first).

use std::rc::Rc;

use crate::check::{Ctx, Error, infer};
use crate::expr::{Env, Expr, Node, app, fst, mk_fin, mk_nth, mk_vec, pi, rc, snd, var};
use crate::reduce::{Budget, delta_head, unfold_head_once, whnf};
use crate::subst::{lift, subst, subst2};

/// Compare two well-typed types `a` and `b` for definitional equality.
pub fn is_def_eq_ty(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<bool, Error> {
    budget.with_depth(|budget| is_def_eq_ty_inner(env, ctx, a, b, budget))
}

fn is_def_eq_ty_inner(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<bool, Error> {
    budget.spend()?;
    if Rc::ptr_eq(a, b) {
        return Ok(true);
    }
    let Some((a, b)) = reduce_for_eq(env, ctx, a, b, budget)? else {
        return Ok(true);
    };
    match (&*a, &*b) {
        (Node::Sort(l1), Node::Sort(l2)) => Ok(l1 == l2),
        (Node::Nat, Node::Nat) => Ok(true),
        (Node::Unit(l1), Node::Unit(l2)) => Ok(l1 == l2),
        (Node::Empty(l1), Node::Empty(l2)) => Ok(l1 == l2),
        (Node::SEmpty(l1), Node::SEmpty(l2)) => Ok(l1 == l2),

        (Node::Pi(d1, c1), Node::Pi(d2, c2))
        | (Node::Sigma(d1, c1), Node::Sigma(d2, c2))
        | (Node::W(d1, c1), Node::W(d2, c2)) => {
            if !is_def_eq_ty(env, ctx, d1, d2, budget)? {
                return Ok(false);
            }
            ctx.push(d1.clone());
            let eq = is_def_eq_ty(env, ctx, c1, c2, budget);
            ctx.pop();
            eq
        }

        (Node::Sum(a1, b1), Node::Sum(a2, b2)) => {
            Ok(is_def_eq_ty(env, ctx, a1, a2, budget)? && is_def_eq_ty(env, ctx, b1, b2, budget)?)
        }

        (Node::Id(t1, l1, r1), Node::Id(t2, l2, r2))
        | (Node::SEq(t1, l1, r1), Node::SEq(t2, l2, r2)) => Ok(
            is_def_eq_ty(env, ctx, t1, t2, budget)?
                && is_def_eq(env, ctx, l1, l2, t1, budget)?
                && is_def_eq(env, ctx, r1, r2, t1, budget)?,
        ),

        (Node::Squash(t1), Node::Squash(t2)) => is_def_eq_ty(env, ctx, t1, t2, budget),

        (Node::Wf(l1, s1, n1), Node::Wf(l2, s2, n2)) => {
            if l1 != l2 || !is_def_eq_ty(env, ctx, s1, s2, budget)? {
                return Ok(false);
            }
            ctx.push(s1.clone());
            let eq = is_def_eq(env, ctx, n1, n2, &rc(Node::Nat), budget);
            ctx.pop();
            eq
        }

        _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
    }
}

/// Compare two well-typed terms `a` and `b` at their common type `ty`.
pub fn is_def_eq(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    ty: &Expr,
    budget: &mut Budget,
) -> Result<bool, Error> {
    budget.with_depth(|budget| is_def_eq_inner(env, ctx, a, b, ty, budget))
}

fn is_def_eq_inner(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    ty: &Expr,
    budget: &mut Budget,
) -> Result<bool, Error> {
    budget.spend()?;
    if Rc::ptr_eq(a, b) {
        return Ok(true);
    }

    let ty_w = whnf(env, ty, true, budget)?;
    match &*ty_w {
        // Proof-irrelevant types and Unit η: any two inhabitants convert.
        Node::Unit(_) | Node::SEq(..) | Node::SEmpty(_) | Node::Squash(_) => Ok(true),

        // Type-level terms (universe elements): delegate to type comparison.
        Node::Sort(_) => is_def_eq_ty(env, ctx, a, b, budget),

        // Function η: chase newer defined heads for a same-head meet before
        // η-expanding into `a x ≈ b x` under `x : dom`.
        Node::Pi(dom, cod) => {
            let Some((a0, b0)) = try_meet_before_eta(env, ctx, a, b, budget)? else {
                return Ok(true);
            };
            let lhs = match &*a0 {
                Node::Lam(_, body) => body.clone(),
                _ => app(lift(&a0, 1, 0), var(0)),
            };
            let rhs = match &*b0 {
                Node::Lam(_, body) => body.clone(),
                _ => app(lift(&b0, 1, 0), var(0)),
            };
            ctx.push(dom.clone());
            let eq = is_def_eq(env, ctx, &lhs, &rhs, cod, budget);
            ctx.pop();
            eq
        }

        // Pair η: chase newer defined heads for a same-head meet before
        // projecting (avoids quadratic expansion on neutral tuples/records),
        // then fall back to componentwise projections.
        Node::Sigma(fst_ty, snd_ty) => {
            let Some((a0, b0)) = try_meet_before_eta(env, ctx, a, b, budget)? else {
                return Ok(true);
            };
            let fa = match &*a0 {
                Node::Pair(_, _, x, _) => x.clone(),
                _ => fst(a0.clone()),
            };
            let fb = match &*b0 {
                Node::Pair(_, _, x, _) => x.clone(),
                _ => fst(b0.clone()),
            };
            if !is_def_eq(env, ctx, &fa, &fb, fst_ty, budget)? {
                return Ok(false);
            }
            let sa = match &*a0 {
                Node::Pair(_, _, _, y) => y.clone(),
                _ => snd(a0.clone()),
            };
            let sb = match &*b0 {
                Node::Pair(_, _, _, y) => y.clone(),
                _ => snd(b0.clone()),
            };
            let snd_expected = subst(snd_ty, &fa);
            is_def_eq(env, ctx, &sa, &sb, &snd_expected, budget)
        }

        // Positive and neutral types: reduce both sides and compare heads.
        _ => {
            let Some((a, b)) = reduce_for_eq(env, ctx, a, b, budget)? else {
                return Ok(true);
            };
            match &*ty_w {
                Node::Nat => match (&*a, &*b) {
                    (Node::Zero, Node::Zero)
                    | (Node::Zero, Node::NatLit(0))
                    | (Node::NatLit(0), Node::Zero) => Ok(true),
                    (Node::NatLit(x), Node::NatLit(y)) => Ok(x == y),
                    (Node::Succ(x), Node::Succ(y)) => is_def_eq(env, ctx, x, y, &ty_w, budget),
                    (Node::NatLit(n), Node::Succ(y)) | (Node::Succ(y), Node::NatLit(n))
                        if *n > 0 =>
                    {
                        let pred = rc(if *n == 1 { Node::Zero } else { Node::NatLit(*n - 1) });
                        is_def_eq(env, ctx, &pred, y, &ty_w, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                Node::Sum(l_ty, r_ty) => match (&*a, &*b) {
                    (Node::Inl(_, _, x), Node::Inl(_, _, y)) => {
                        is_def_eq(env, ctx, x, y, l_ty, budget)
                    }
                    (Node::Inr(_, _, x), Node::Inr(_, _, y)) => {
                        is_def_eq(env, ctx, x, y, r_ty, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                Node::Id(elem_ty, _, _) => match (&*a, &*b) {
                    (Node::Refl(_, x), Node::Refl(_, y)) => {
                        is_def_eq(env, ctx, x, y, elem_ty, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                Node::W(shape, pos) => match (&*a, &*b) {
                    (Node::Sup(_, _, a1, f1), Node::Sup(_, _, a2, f2)) => {
                        if !is_def_eq(env, ctx, a1, a2, shape, budget)? {
                            return Ok(false);
                        }
                        let f_ty = pi(subst(pos, a1), lift(&ty_w, 1, 0));
                        is_def_eq(env, ctx, f1, f2, &f_ty, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                Node::Wf(l, shape, arity) => match (&*a, &*b) {
                    (Node::Supf(_, _, _, a1, cs1), Node::Supf(_, _, _, a2, cs2)) => {
                        if !is_def_eq(env, ctx, a1, a2, shape, budget)? {
                            return Ok(false);
                        }
                        let cs_ty = mk_vec(*l, &ty_w, &subst(arity, a1));
                        is_def_eq(env, ctx, cs1, cs2, &cs_ty, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
            }
        }
    }
}

/// Before η-expanding `Pi` or `Sigma`, chase newer defined heads when both
/// sides are δ-stuck so wrappers meet their callees without projecting.
/// Stops as soon as one side has no defined head or a same-head meet fails.
fn try_meet_before_eta(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<Option<(Expr, Expr)>, Error> {
    let mut a = whnf(env, a, false, budget)?;
    let mut b = whnf(env, b, false, budget)?;
    loop {
        if Rc::ptr_eq(&a, &b) {
            return Ok(None);
        }
        match (delta_head(env, &a), delta_head(env, &b)) {
            (Some(ca), Some(cb)) if ca == cb => {
                if eq_neutral(env, ctx, &a, &b, budget)?.is_some() {
                    return Ok(None);
                }
                return Ok(Some((a, b)));
            }
            (Some(ca), Some(cb)) if ca > cb => {
                let a_next = unfold_head_once(env, &a).expect("delta_head was Some");
                a = whnf(env, &a_next, false, budget)?;
            }
            (Some(_), Some(_)) => {
                let b_next = unfold_head_once(env, &b).expect("delta_head was Some");
                b = whnf(env, &b_next, false, budget)?;
            }
            _ => return Ok(Some((a, b))),
        }
    }
}

/// δ-lazy reduction loop: attempts same-head structural meets before unfolding
/// definitions, unfolding the newer global (`higher id`) first.
///
/// Returns `Ok(None)` if the two sides already met, or `Ok(Some((a, b)))` with
/// both sides in full δ-WHNF.
fn reduce_for_eq(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<Option<(Expr, Expr)>, Error> {
    let mut a = whnf(env, a, false, budget)?;
    let mut b = whnf(env, b, false, budget)?;
    loop {
        if Rc::ptr_eq(&a, &b) {
            return Ok(None);
        }
        match (delta_head(env, &a), delta_head(env, &b)) {
            (Some(ca), Some(cb)) if ca == cb => {
                if eq_neutral(env, ctx, &a, &b, budget)?.is_some() {
                    return Ok(None);
                }
                let a_next = unfold_head_once(env, &a).expect("delta_head was Some");
                let b_next = unfold_head_once(env, &b).expect("delta_head was Some");
                a = whnf(env, &a_next, false, budget)?;
                b = whnf(env, &b_next, false, budget)?;
            }
            (Some(ca), Some(cb)) if ca > cb => {
                let a_next = unfold_head_once(env, &a).expect("delta_head was Some");
                a = whnf(env, &a_next, false, budget)?;
            }
            (Some(_), Some(_)) => {
                let b_next = unfold_head_once(env, &b).expect("delta_head was Some");
                b = whnf(env, &b_next, false, budget)?;
            }
            (Some(_), None) => {
                a = whnf(env, &a, true, budget)?;
                return Ok(Some((a, b)));
            }
            (None, Some(_)) => {
                b = whnf(env, &b, true, budget)?;
                return Ok(Some((a, b)));
            }
            (None, None) => return Ok(Some((a, b))),
        }
    }
}

/// Structural comparison of two neutral terms. Returns `Ok(Some(ty))` with the
/// neutral's inferred type if convertible, or `Ok(None)` if not convertible.
fn eq_neutral(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<Option<Expr>, Error> {
    budget.with_depth(|budget| eq_neutral_inner(env, ctx, a, b, budget))
}

fn eq_neutral_inner(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<Option<Expr>, Error> {
    budget.spend()?;
    match (&**a, &**b) {
        (Node::Var(i), Node::Var(j)) if i == j => Ok(ctx.lookup(*i)),

        (Node::Const(c1), Node::Const(c2)) if c1 == c2 => {
            Ok(env.get(*c1).map(|d| d.ty.clone()))
        }

        (Node::App(f1, a1), Node::App(f2, a2)) => {
            let Some(f_ty) = eq_neutral(env, ctx, f1, f2, budget)? else {
                return Ok(None);
            };
            let Node::Pi(dom, cod) = &*whnf(env, &f_ty, true, budget)? else {
                return Ok(None);
            };
            if !is_def_eq(env, ctx, a1, a2, dom, budget)? {
                return Ok(None);
            }
            Ok(Some(subst(cod, a1)))
        }

        (Node::Fst(p1), Node::Fst(p2)) => {
            let Some(p_ty) = eq_neutral(env, ctx, p1, p2, budget)? else {
                return Ok(None);
            };
            let Node::Sigma(fst_ty, _) = &*whnf(env, &p_ty, true, budget)? else {
                return Ok(None);
            };
            Ok(Some(fst_ty.clone()))
        }

        (Node::Snd(p1), Node::Snd(p2)) => {
            let Some(p_ty) = eq_neutral(env, ctx, p1, p2, budget)? else {
                return Ok(None);
            };
            let Node::Sigma(_, snd_ty) = &*whnf(env, &p_ty, true, budget)? else {
                return Ok(None);
            };
            Ok(Some(subst(snd_ty, &fst(p1.clone()))))
        }

        (Node::ElimEmpty(m1, s1), Node::ElimEmpty(m2, s2)) => {
            let Some(s_ty) = eq_neutral(env, ctx, s1, s2, budget)? else {
                return Ok(None);
            };
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            if !matches!(&*s_ty_w, Node::Empty(_)) {
                return Ok(None);
            }
            ctx.push(s_ty_w);
            let eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            Ok(eq.then(|| subst(m1, s1)))
        }

        // Strict empty is irrelevant: skip comparing scrutinees, check their
        // types match and compare motives.
        (Node::ElimSEmpty(m1, s1), Node::ElimSEmpty(m2, s2)) => {
            let t1 = whnf(env, &infer(env, ctx, s1, budget)?, true, budget)?;
            let t2 = whnf(env, &infer(env, ctx, s2, budget)?, true, budget)?;
            let (Node::SEmpty(l1), Node::SEmpty(l2)) = (&*t1, &*t2) else {
                return Ok(None);
            };
            if l1 != l2 {
                return Ok(None);
            }
            ctx.push(t1);
            let eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            Ok(eq.then(|| subst(m1, s1)))
        }

        // Squash scrutinees are irrelevant; result is itself a Squash type.
        (Node::ElimSquash(m1, _, s1), Node::ElimSquash(m2, _, s2)) => {
            let t1 = whnf(env, &infer(env, ctx, s1, budget)?, true, budget)?;
            let t2 = whnf(env, &infer(env, ctx, s2, budget)?, true, budget)?;
            let (Node::Squash(a1), Node::Squash(a2)) = (&*t1, &*t2) else {
                return Ok(None);
            };
            if !is_def_eq_ty(env, ctx, a1, a2, budget)? {
                return Ok(None);
            }
            ctx.push(t1);
            let eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            Ok(eq.then(|| rc(Node::Squash(subst(m1, s1)))))
        }

        // UnsquashEmpty scrutinees live at `∥Empty^l∥` (irrelevant).
        (Node::UnsquashEmpty(s1), Node::UnsquashEmpty(s2)) => {
            let t1 = whnf(env, &infer(env, ctx, s1, budget)?, true, budget)?;
            let t2 = whnf(env, &infer(env, ctx, s2, budget)?, true, budget)?;
            let (Node::Squash(e1), Node::Squash(e2)) = (&*t1, &*t2) else {
                return Ok(None);
            };
            let e1_w = whnf(env, e1, true, budget)?;
            let e2_w = whnf(env, e2, true, budget)?;
            let (Node::Empty(l1), Node::Empty(l2)) = (&*e1_w, &*e2_w) else {
                return Ok(None);
            };
            Ok((l1 == l2).then_some(e1_w))
        }

        (Node::Case(m1, cl1, cr1, s1), Node::Case(m2, cl2, cr2, s2)) => {
            let Some(s_ty) = eq_neutral(env, ctx, s1, s2, budget)? else {
                return Ok(None);
            };
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::Sum(l_ty, r_ty) = &*s_ty_w else {
                return Ok(None);
            };
            ctx.push(s_ty_w.clone());
            let m_eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            if !m_eq {
                return Ok(None);
            }
            // Left branch under x : l_ty
            ctx.push(l_ty.clone());
            let inl_x = rc(Node::Inl(lift(l_ty, 1, 0), lift(r_ty, 1, 0), var(0)));
            let ml = subst(&lift(m1, 1, 1), &inl_x);
            let l_eq = is_def_eq(env, ctx, cl1, cl2, &ml, budget)?;
            ctx.pop();
            if !l_eq {
                return Ok(None);
            }
            // Right branch under y : r_ty
            ctx.push(r_ty.clone());
            let inr_y = rc(Node::Inr(lift(l_ty, 1, 0), lift(r_ty, 1, 0), var(0)));
            let mr = subst(&lift(m1, 1, 1), &inr_y);
            let r_eq = is_def_eq(env, ctx, cr1, cr2, &mr, budget)?;
            ctx.pop();
            Ok(r_eq.then(|| subst(m1, s1)))
        }

        (Node::ElimNat(m1, b1, st1, s1), Node::ElimNat(m2, b2, st2, s2)) => {
            let Some(s_ty) = eq_neutral(env, ctx, s1, s2, budget)? else {
                return Ok(None);
            };
            if !matches!(&*whnf(env, &s_ty, true, budget)?, Node::Nat) {
                return Ok(None);
            }
            let nat = rc(Node::Nat);
            ctx.push(nat.clone());
            let m_eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            if !m_eq {
                return Ok(None);
            }
            let base_ty = subst(m1, &rc(Node::Zero));
            if !is_def_eq(env, ctx, b1, b2, &base_ty, budget)? {
                return Ok(None);
            }
            // Step under (k : Nat, ih : m1[k])
            ctx.push(nat);
            ctx.push(m1.clone());
            let step_ty = subst(&lift(m1, 2, 1), &rc(Node::Succ(var(1))));
            let st_eq = is_def_eq(env, ctx, st1, st2, &step_ty, budget)?;
            ctx.pop();
            ctx.pop();
            Ok(st_eq.then(|| subst(m1, s1)))
        }

        (Node::J(m1, c1, eq1), Node::J(m2, c2, eq2)) => {
            let Some(eq_ty) = eq_neutral(env, ctx, eq1, eq2, budget)? else {
                return Ok(None);
            };
            let Node::Id(a_ty, lhs, rhs) = &*whnf(env, &eq_ty, true, budget)? else {
                return Ok(None);
            };
            // Motive under (y : A, p : Id(A, lhs, y))
            ctx.push(a_ty.clone());
            let id_a_y = rc(Node::Id(lift(a_ty, 1, 0), lift(lhs, 1, 0), var(0)));
            ctx.push(id_a_y);
            let m_eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            ctx.pop();
            if !m_eq {
                return Ok(None);
            }
            let base_ty = subst2(m1, lhs, &rc(Node::Refl(a_ty.clone(), lhs.clone())));
            if !is_def_eq(env, ctx, c1, c2, &base_ty, budget)? {
                return Ok(None);
            }
            Ok(Some(subst2(m1, rhs, eq1)))
        }

        (Node::ElimW(m1, st1, s1), Node::ElimW(m2, st2, s2)) => {
            let Some(s_ty) = eq_neutral(env, ctx, s1, s2, budget)? else {
                return Ok(None);
            };
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::W(shape, pos) = &*s_ty_w else {
                return Ok(None);
            };
            ctx.push(s_ty_w.clone());
            let m_eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            if !m_eq {
                return Ok(None);
            }
            // Step under (a : shape, f : Π(y : pos[a]). W, ih : Π(y : pos[a]). m1[f y])
            ctx.push(shape.clone());
            let f_ty = pi(pos.clone(), lift(&s_ty_w, 2, 0));
            ctx.push(f_ty);
            let ih_cod = subst(&lift(m1, 3, 1), &app(var(1), var(0)));
            let ih_ty = pi(lift(pos, 1, 0), ih_cod);
            ctx.push(ih_ty);
            let sup_af = rc(Node::Sup(
                lift(shape, 3, 0),
                lift(pos, 3, 1),
                var(2),
                var(1),
            ));
            let st_ty = subst(&lift(m1, 3, 1), &sup_af);
            let st_eq = is_def_eq(env, ctx, st1, st2, &st_ty, budget)?;
            ctx.pop();
            ctx.pop();
            ctx.pop();
            Ok(st_eq.then(|| subst(m1, s1)))
        }

        (Node::ElimWf(m1, st1, s1), Node::ElimWf(m2, st2, s2)) => {
            let Some(s_ty) = eq_neutral(env, ctx, s1, s2, budget)? else {
                return Ok(None);
            };
            let s_ty_w = whnf(env, &s_ty, true, budget)?;
            let Node::Wf(l, shape, arity) = &*s_ty_w else {
                return Ok(None);
            };
            ctx.push(s_ty_w.clone());
            let m_eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            if !m_eq {
                return Ok(None);
            }
            // Step under (a : shape, cs : Vec(W, arity[a]), ih : Π(i : Fin(arity[a])). m1[nth cs i])
            ctx.push(shape.clone());
            let cs_ty = mk_vec(*l, &lift(&s_ty_w, 1, 0), arity);
            ctx.push(cs_ty);
            let nth_call = mk_nth(
                *l,
                &lift(&s_ty_w, 3, 0),
                &lift(arity, 2, 0),
                &var(1),
                &var(0),
            );
            let ih_cod = subst(&lift(m1, 3, 1), &nth_call);
            let ih_ty = pi(mk_fin(&lift(arity, 1, 0)), ih_cod);
            ctx.push(ih_ty);
            let supf_acs = rc(Node::Supf(
                *l,
                lift(shape, 3, 0),
                lift(arity, 3, 1),
                var(2),
                var(1),
            ));
            let st_ty = subst(&lift(m1, 3, 1), &supf_acs);
            let st_eq = is_def_eq(env, ctx, st1, st2, &st_ty, budget)?;
            ctx.pop();
            ctx.pop();
            ctx.pop();
            Ok(st_eq.then(|| subst(m1, s1)))
        }

        _ => Ok(None),
    }
}
