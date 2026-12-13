//! Type-directed definitional equality (`is_def_eq`) for `K0`.
//!
//! Decides β/ι/δ conversion with:
//! - η for `Pi`, `Sigma`, and `Unit`,
//! - definitional proof irrelevance for `SEq`, `SEmpty`, and `Squash`,
//! - δ-lazy same-head comparison (unblock eliminations before η-expansion).

use crate::check::{Ctx, Error, infer};
use crate::expr::{Env, Expr, Node, app, fst, mk_fin, mk_nth, mk_vec, pi, rc, snd, var};
use crate::reduce::{Budget, delta_head, unfold_head_once, whnf};
use crate::subst::{lift_b, subst_b, subst_many_b, subst2_b};

/// Exact DAG-memoized structural equality (mirrors `CoreKernel.Check.sameExpr`).
///
/// Uses `Expr::ptr_eq` and precomputed `hash_u64()` for O(1) fast paths, then
/// confirms exact structural equality in O(DAG size) via `Expr::eq`.
#[inline]
pub(crate) fn same_expr(a: &Expr, b: &Expr) -> bool {
    a == b
}

/// Compare two well-typed types `a` and `b` for definitional equality.
pub fn is_def_eq_ty(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<bool, Error> {
    ctx.enter_env(env);
    if same_expr(a, b) || ctx.conv_ty_hit(a, b) {
        return Ok(true);
    }
    let eq = budget.with_depth(|budget| is_def_eq_ty_inner(env, ctx, a, b, budget))?;
    if eq {
        ctx.conv_ty_record(a, b);
    }
    Ok(eq)
}

fn is_def_eq_ty_inner(
    env: &Env,
    ctx: &mut Ctx,
    a: &Expr,
    b: &Expr,
    budget: &mut Budget,
) -> Result<bool, Error> {
    budget.spend()?;
    if same_expr(a, b) {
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
    if same_expr(a, b) {
        return Ok(true);
    }

    let ty_w = whnf(env, ty, true, budget)?;
    match &*ty_w {
        // Proof-irrelevant types and Unit η: any two inhabitants convert.
        Node::Unit(_) | Node::SEq(..) | Node::SEmpty(_) | Node::Squash(_) => Ok(true),

        // Type-level terms (universe elements): delegate to type comparison.
        Node::Sort(_) => is_def_eq_ty(env, ctx, a, b, budget),

        // Function η: chase defined heads for a same-head meet before
        // η-expanding into `a x ≈ b x` under `x : dom`.
        Node::Pi(dom, cod) => {
            let Some((a0, b0)) = try_meet_before_eta(env, ctx, a, b, budget)? else {
                return Ok(true);
            };
            let lhs = match &*a0 {
                Node::Lam(_, body) => body.clone(),
                _ => app(lift_b(&a0, 1, 0, budget)?, var(0)),
            };
            let rhs = match &*b0 {
                Node::Lam(_, body) => body.clone(),
                _ => app(lift_b(&b0, 1, 0, budget)?, var(0)),
            };
            ctx.push(dom.clone());
            let eq = is_def_eq(env, ctx, &lhs, &rhs, cod, budget);
            ctx.pop();
            eq
        }

        // Pair η: chase defined heads for a same-head meet before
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
            let snd_expected = subst_b(snd_ty, &fa, budget)?;
            is_def_eq(env, ctx, &sa, &sb, &snd_expected, budget)
        }

        // Positive and neutral types: reduce both sides and compare heads.
        _ => {
            let Some((a, b)) = reduce_for_eq(env, ctx, a, b, budget)? else {
                return Ok(true);
            };
            match &*ty_w {
                Node::Nat => {
                    // Peel unary `Succ` / `NatLit` chains iteratively so large
                    // computed naturals (e.g. `2^11 = 2048`, `2^16 = 65536`)
                    // never overflow the recursion-depth guard.
                    let mut cur_a = a;
                    let mut cur_b = b;
                    loop {
                        match (&*cur_a, &*cur_b) {
                            (Node::Zero, Node::Zero)
                            | (Node::Zero, Node::NatLit(0))
                            | (Node::NatLit(0), Node::Zero) => return Ok(true),
                            (Node::NatLit(x), Node::NatLit(y)) => return Ok(x == y),
                            (Node::Succ(x), Node::Succ(y)) => {
                                let (nx, ny) = (x.clone(), y.clone());
                                budget.spend()?;
                                if same_expr(&nx, &ny) {
                                    return Ok(true);
                                }
                                match reduce_for_eq(env, ctx, &nx, &ny, budget)? {
                                    None => return Ok(true),
                                    Some((ra, rb)) => {
                                        cur_a = ra;
                                        cur_b = rb;
                                    }
                                }
                            }
                            (Node::NatLit(n), Node::Succ(y)) | (Node::Succ(y), Node::NatLit(n))
                                if *n > 0 =>
                            {
                                let pred =
                                    rc(if *n == 1 { Node::Zero } else { Node::NatLit(*n - 1) });
                                let ny = y.clone();
                                budget.spend()?;
                                if same_expr(&pred, &ny) {
                                    return Ok(true);
                                }
                                match reduce_for_eq(env, ctx, &pred, &ny, budget)? {
                                    None => return Ok(true),
                                    Some((ra, rb)) => {
                                        cur_a = ra;
                                        cur_b = rb;
                                    }
                                }
                            }
                            _ => return Ok(eq_neutral(env, ctx, &cur_a, &cur_b, budget)?.is_some()),
                        }
                    }
                }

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
                        let f_ty = pi(subst_b(pos, a1, budget)?, lift_b(&ty_w, 1, 0, budget)?);
                        is_def_eq(env, ctx, f1, f2, &f_ty, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                Node::Wf(l, shape, arity) => match (&*a, &*b) {
                    (Node::Supf(_, _, _, a1, cs1), Node::Supf(_, _, _, a2, cs2)) => {
                        if !is_def_eq(env, ctx, a1, a2, shape, budget)? {
                            return Ok(false);
                        }
                        let cs_ty = mk_vec(*l, &ty_w, &subst_b(arity, a1, budget)?);
                        is_def_eq(env, ctx, cs1, cs2, &cs_ty, budget)
                    }
                    _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
                },

                _ => Ok(eq_neutral(env, ctx, &a, &b, budget)?.is_some()),
            }
        }
    }
}

/// Given a defined δ-head, does its value feed a projection or recursor?
/// For example, reducing a lookup through a sequence of updates can reveal
/// the very same word as the other side. Keep that word folded until then,
/// even when its definition is newer than the lookup's index comparison.
/// This only selects the next δ-step. Both sides still have to meet.
fn under_eliminator(mut e: &Expr) -> bool {
    while let Node::App(f, _) = &**e {
        e = f;
    }
    !matches!(&**e, Node::Const(_))
}

/// Before η-expanding `Pi` or `Sigma`, chase defined heads and attempt a
/// neutral structural meet so identical neutrals or wrappers of large record
/// types (`MachineState`, nested `Sigma`) meet directly without projecting
/// every field through η.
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
        budget.spend()?;
        if same_expr(&a, &b) {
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
            (Some(ca), Some(cb)) if (under_eliminator(&a), ca) > (under_eliminator(&b), cb) => {
                let a_next = unfold_head_once(env, &a).expect("delta_head was Some");
                a = whnf(env, &a_next, false, budget)?;
            }
            (Some(_), Some(_)) => {
                let b_next = unfold_head_once(env, &b).expect("delta_head was Some");
                b = whnf(env, &b_next, false, budget)?;
            }
            (Some(_), None) if !matches!(&*b, Node::Lam(..) | Node::Pair(..)) => {
                let a_next = unfold_head_once(env, &a).expect("delta_head was Some");
                a = whnf(env, &a_next, false, budget)?;
            }
            (None, Some(_)) if !matches!(&*a, Node::Lam(..) | Node::Pair(..)) => {
                let b_next = unfold_head_once(env, &b).expect("delta_head was Some");
                b = whnf(env, &b_next, false, budget)?;
            }
            (None, None)
                if !matches!(&*a, Node::Lam(..) | Node::Pair(..))
                    && !matches!(&*b, Node::Lam(..) | Node::Pair(..)) =>
            {
                if eq_neutral(env, ctx, &a, &b, budget)?.is_some() {
                    return Ok(None);
                }
                return Ok(Some((a, b)));
            }
            _ => return Ok(Some((a, b))),
        }
    }
}

/// True for canonical type formers and value constructors, which can never
/// meet a defined-`Const` head without full δ-reduction of the other side.
#[inline]
fn is_canonical_head(e: &Expr) -> bool {
    matches!(
        &**e,
        Node::Sort(_)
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
            | Node::Supf(_, _, _, _, _)
    )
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
        budget.spend()?;
        if same_expr(&a, &b) {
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
                if is_canonical_head(&b) {
                    let a1 = whnf(env, &a, true, budget)?;
                    return Ok(if same_expr(&a1, &b) { None } else { Some((a1, b)) });
                }
                let a_next = unfold_head_once(env, &a).expect("delta_head was Some");
                a = whnf(env, &a_next, false, budget)?;
            }
            (None, Some(_)) => {
                if is_canonical_head(&a) {
                    let b1 = whnf(env, &b, true, budget)?;
                    return Ok(if same_expr(&a, &b1) { None } else { Some((a, b1)) });
                }
                let b_next = unfold_head_once(env, &b).expect("delta_head was Some");
                b = whnf(env, &b_next, false, budget)?;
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

        (Node::App(_, _), Node::App(_, _)) => {
            // Unroll matching App spines in lockstep and batch Pi-codomain
            // substitutions via `subst_many_b`, skipping `dom` substitution
            // entirely for syntactically identical arguments (`same_expr`).
            let mut args_rev: Vec<(&Expr, &Expr)> = Vec::new();
            let mut h1 = a;
            let mut h2 = b;
            while let (Node::App(f1, a1), Node::App(f2, a2)) = (&**h1, &**h2) {
                args_rev.push((a1, a2));
                h1 = f1;
                h2 = f2;
            }
            for _ in 1..args_rev.len() {
                budget.spend()?;
            }
            let Some(mut cur_ty) = eq_neutral(env, ctx, h1, h2, budget)? else {
                return Ok(None);
            };
            let mut pending: Vec<Expr> = Vec::new();
            for (a1, a2) in args_rev.into_iter().rev() {
                if !matches!(&*cur_ty, Node::Pi(_, _)) {
                    if !pending.is_empty() {
                        cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
                        pending.clear();
                    }
                    cur_ty = whnf(env, &cur_ty, true, budget)?;
                }
                let Node::Pi(dom, cod) = &*cur_ty else {
                    return Ok(None);
                };
                if !same_expr(a1, a2) {
                    let dom_inst = if pending.is_empty() {
                        dom.clone()
                    } else {
                        subst_many_b(dom, &pending, budget)?
                    };
                    if !is_def_eq(env, ctx, a1, a2, &dom_inst, budget)? {
                        return Ok(None);
                    }
                }
                pending.push(a1.clone());
                cur_ty = cod.clone();
            }
            if !pending.is_empty() {
                cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
            }
            Ok(Some(cur_ty))
        }

        (Node::Fst(p1), Node::Fst(p2)) => {
            let mut snd_spine_rev: Vec<&Expr> = Vec::new();
            let mut b1 = p1;
            let mut b2 = p2;
            while let (Node::Snd(i1), Node::Snd(i2)) = (&**b1, &**b2) {
                snd_spine_rev.push(i1);
                b1 = i1;
                b2 = i2;
            }
            for _ in 0..snd_spine_rev.len() {
                budget.spend()?;
            }
            let Some(mut cur_ty) = eq_neutral(env, ctx, b1, b2, budget)? else {
                return Ok(None);
            };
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
                    return Ok(None);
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
                return Ok(None);
            };
            if pending.is_empty() {
                Ok(Some(fst_ty.clone()))
            } else {
                Ok(Some(subst_many_b(fst_ty, &pending, budget)?))
            }
        }

        (Node::Snd(_), Node::Snd(_)) => {
            let mut snd_spine_rev: Vec<&Expr> = Vec::new();
            let mut b1 = a;
            let mut b2 = b;
            while let (Node::Snd(i1), Node::Snd(i2)) = (&**b1, &**b2) {
                snd_spine_rev.push(i1);
                b1 = i1;
                b2 = i2;
            }
            for _ in 1..snd_spine_rev.len() {
                budget.spend()?;
            }
            let Some(mut cur_ty) = eq_neutral(env, ctx, b1, b2, budget)? else {
                return Ok(None);
            };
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
                    return Ok(None);
                };
                pending.push(fst(proj_base.clone()));
                cur_ty = snd_ty.clone();
            }
            if !pending.is_empty() {
                cur_ty = subst_many_b(&cur_ty, &pending, budget)?;
            }
            Ok(Some(cur_ty))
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
            if !eq {
                return Ok(None);
            }
            Ok(Some(subst_b(m1, s1, budget)?))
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
            if !eq {
                return Ok(None);
            }
            Ok(Some(subst_b(m1, s1, budget)?))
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
            if !eq {
                return Ok(None);
            }
            Ok(Some(rc(Node::Squash(subst_b(m1, s1, budget)?))))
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
            let inl_x = rc(Node::Inl(lift_b(l_ty, 1, 0, budget)?, lift_b(r_ty, 1, 0, budget)?, var(0)));
            let ml = subst_b(&lift_b(m1, 1, 1, budget)?, &inl_x, budget)?;
            let l_eq = is_def_eq(env, ctx, cl1, cl2, &ml, budget)?;
            ctx.pop();
            if !l_eq {
                return Ok(None);
            }
            // Right branch under y : r_ty
            ctx.push(r_ty.clone());
            let inr_y = rc(Node::Inr(lift_b(l_ty, 1, 0, budget)?, lift_b(r_ty, 1, 0, budget)?, var(0)));
            let mr = subst_b(&lift_b(m1, 1, 1, budget)?, &inr_y, budget)?;
            let r_eq = is_def_eq(env, ctx, cr1, cr2, &mr, budget)?;
            ctx.pop();
            if !r_eq {
                return Ok(None);
            }
            Ok(Some(subst_b(m1, s1, budget)?))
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
            let base_ty = subst_b(m1, &rc(Node::Zero), budget)?;
            if !is_def_eq(env, ctx, b1, b2, &base_ty, budget)? {
                return Ok(None);
            }
            // Step under (k : Nat, ih : m1[k])
            ctx.push(nat);
            ctx.push(m1.clone());
            let step_ty = subst_b(&lift_b(m1, 2, 1, budget)?, &rc(Node::Succ(var(1))), budget)?;
            let st_eq = is_def_eq(env, ctx, st1, st2, &step_ty, budget)?;
            ctx.pop();
            ctx.pop();
            if !st_eq {
                return Ok(None);
            }
            Ok(Some(subst_b(m1, s1, budget)?))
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
            let id_a_y = rc(Node::Id(lift_b(a_ty, 1, 0, budget)?, lift_b(lhs, 1, 0, budget)?, var(0)));
            ctx.push(id_a_y);
            let m_eq = is_def_eq_ty(env, ctx, m1, m2, budget)?;
            ctx.pop();
            ctx.pop();
            if !m_eq {
                return Ok(None);
            }
            let base_ty = subst2_b(m1, lhs, &rc(Node::Refl(a_ty.clone(), lhs.clone())), budget)?;
            if !is_def_eq(env, ctx, c1, c2, &base_ty, budget)? {
                return Ok(None);
            }
            Ok(Some(subst2_b(m1, rhs, eq1, budget)?))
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
            let f_ty = pi(pos.clone(), lift_b(&s_ty_w, 2, 0, budget)?);
            ctx.push(f_ty);
            let ih_cod = subst_b(&lift_b(m1, 3, 1, budget)?, &app(var(1), var(0)), budget)?;
            let ih_ty = pi(lift_b(pos, 1, 0, budget)?, ih_cod);
            ctx.push(ih_ty);
            let sup_af = rc(Node::Sup(
                lift_b(shape, 3, 0, budget)?,
                lift_b(pos, 3, 1, budget)?,
                var(2),
                var(1),
            ));
            let st_ty = subst_b(&lift_b(m1, 3, 1, budget)?, &sup_af, budget)?;
            let st_eq = is_def_eq(env, ctx, st1, st2, &st_ty, budget)?;
            ctx.pop();
            ctx.pop();
            ctx.pop();
            if !st_eq {
                return Ok(None);
            }
            Ok(Some(subst_b(m1, s1, budget)?))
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
            let cs_ty = mk_vec(*l, &lift_b(&s_ty_w, 1, 0, budget)?, arity);
            ctx.push(cs_ty);
            let nth_call = mk_nth(
                *l,
                &lift_b(&s_ty_w, 3, 0, budget)?,
                &lift_b(arity, 2, 0, budget)?,
                &var(1),
                &var(0),
            );
            let ih_cod = subst_b(&lift_b(m1, 3, 1, budget)?, &nth_call, budget)?;
            let ih_ty = pi(mk_fin(&lift_b(arity, 1, 0, budget)?), ih_cod);
            ctx.push(ih_ty);
            let supf_acs = rc(Node::Supf(
                *l,
                lift_b(shape, 3, 0, budget)?,
                lift_b(arity, 3, 1, budget)?,
                var(2),
                var(1),
            ));
            let st_ty = subst_b(&lift_b(m1, 3, 1, budget)?, &supf_acs, budget)?;
            let st_eq = is_def_eq(env, ctx, st1, st2, &st_ty, budget)?;
            ctx.pop();
            ctx.pop();
            ctx.pop();
            if !st_eq {
                return Ok(None);
            }
            Ok(Some(subst_b(m1, s1, budget)?))
        }

        _ => Ok(None),
    }
}
