//! De Bruijn lifting and substitution over `Expr`.
//!
//! One uniform recursive traversal per operation. Global constants (`Const`)
//! are always closed and addressed by absolute position, so they are untouched.

use std::rc::Rc;

use crate::expr::{Expr, Node, rc};

/// Map every child of `node` with `f(child, added_binders)`.
///
/// Centralizing the binder structure here ensures `lift`, `subst_at`, and
/// `collect_consts` can never disagree about how many binders a child sits under.
pub fn map_children(node: &Node, mut f: impl FnMut(&Expr, u32) -> Expr) -> Node {
    match node {
        Node::Var(_)
        | Node::Const(_)
        | Node::Sort(_)
        | Node::Unit(_)
        | Node::Triv(_)
        | Node::Empty(_)
        | Node::Nat
        | Node::Zero
        | Node::NatLit(_)
        | Node::SEmpty(_) => node.clone(),

        Node::Pi(a, b) => Node::Pi(f(a, 0), f(b, 1)),
        Node::Lam(a, b) => Node::Lam(f(a, 0), f(b, 1)),
        Node::App(a, b) => Node::App(f(a, 0), f(b, 0)),

        Node::Sigma(a, b) => Node::Sigma(f(a, 0), f(b, 1)),
        Node::Pair(at, bt, a, b) => Node::Pair(f(at, 0), f(bt, 1), f(a, 0), f(b, 0)),
        Node::Fst(p) => Node::Fst(f(p, 0)),
        Node::Snd(p) => Node::Snd(f(p, 0)),

        Node::ElimEmpty(m, s) => Node::ElimEmpty(f(m, 1), f(s, 0)),

        Node::Sum(a, b) => Node::Sum(f(a, 0), f(b, 0)),
        Node::Inl(a, b, x) => Node::Inl(f(a, 0), f(b, 0), f(x, 0)),
        Node::Inr(a, b, y) => Node::Inr(f(a, 0), f(b, 0), f(y, 0)),
        Node::Case(m, cl, cr, s) => Node::Case(f(m, 1), f(cl, 1), f(cr, 1), f(s, 0)),

        Node::Succ(n) => Node::Succ(f(n, 0)),
        Node::ElimNat(m, b, st, s) => Node::ElimNat(f(m, 1), f(b, 0), f(st, 2), f(s, 0)),

        Node::Id(t, a, b) => Node::Id(f(t, 0), f(a, 0), f(b, 0)),
        Node::Refl(t, a) => Node::Refl(f(t, 0), f(a, 0)),
        Node::J(m, b, eq) => Node::J(f(m, 2), f(b, 0), f(eq, 0)),

        Node::SEq(t, a, b) => Node::SEq(f(t, 0), f(a, 0), f(b, 0)),
        Node::SRefl(t, a) => Node::SRefl(f(t, 0), f(a, 0)),
        Node::ElimSEmpty(m, s) => Node::ElimSEmpty(f(m, 1), f(s, 0)),
        Node::Squash(a) => Node::Squash(f(a, 0)),
        Node::MkSquash(t, a) => Node::MkSquash(f(t, 0), f(a, 0)),
        Node::ElimSquash(m, c, s) => Node::ElimSquash(f(m, 1), f(c, 1), f(s, 0)),
        Node::UnsquashEmpty(s) => Node::UnsquashEmpty(f(s, 0)),

        Node::W(s, p) => Node::W(f(s, 0), f(p, 1)),
        Node::Sup(s, p, a, cs) => Node::Sup(f(s, 0), f(p, 1), f(a, 0), f(cs, 0)),
        Node::ElimW(m, st, s) => Node::ElimW(f(m, 1), f(st, 3), f(s, 0)),

        Node::Wf(l, s, n) => Node::Wf(*l, f(s, 0), f(n, 1)),
        Node::Supf(l, s, n, a, cs) => Node::Supf(*l, f(s, 0), f(n, 1), f(a, 0), f(cs, 0)),
        Node::ElimWf(m, st, s) => Node::ElimWf(f(m, 1), f(st, 3), f(s, 0)),
    }
}

/// Map every child with `f(child, added_binders)`, returning `None` if every
/// child is pointer-identical (`Rc::ptr_eq`) to the original. Preserves DAG
/// sharing across `lift` and `subst_at` without duplicating match arms.
fn map_children_if_changed(node: &Node, mut f: impl FnMut(&Expr, u32) -> Expr) -> Option<Node> {
    let mut changed = false;
    let mapped = map_children(node, |c, k| {
        let nc = f(c, k);
        if !Rc::ptr_eq(c, &nc) {
            changed = true;
        }
        nc
    });
    changed.then_some(mapped)
}

/// Shift every free variable `>= cutoff` up by `by`.
pub fn lift(e: &Expr, by: u32, cutoff: u32) -> Expr {
    if by == 0 {
        return e.clone();
    }
    match &**e {
        Node::Var(i) => {
            if *i >= cutoff {
                rc(Node::Var(*i + by))
            } else {
                e.clone()
            }
        }
        Node::Const(_)
        | Node::Sort(_)
        | Node::Unit(_)
        | Node::Triv(_)
        | Node::Empty(_)
        | Node::Nat
        | Node::Zero
        | Node::NatLit(_)
        | Node::SEmpty(_) => e.clone(),
        other => match map_children_if_changed(other, |c, k| lift(c, by, cutoff + k)) {
            Some(node) => rc(node),
            None => e.clone(),
        },
    }
}

/// Substitute `Var(depth)` with `lift(val, depth, 0)` and decrement `Var(i)`
/// for `i > depth`.
pub fn subst_at(e: &Expr, val: &Expr, depth: u32) -> Expr {
    match &**e {
        Node::Var(i) => {
            if *i == depth {
                lift(val, depth, 0)
            } else if *i > depth {
                rc(Node::Var(*i - 1))
            } else {
                e.clone()
            }
        }
        Node::Const(_)
        | Node::Sort(_)
        | Node::Unit(_)
        | Node::Triv(_)
        | Node::Empty(_)
        | Node::Nat
        | Node::Zero
        | Node::NatLit(_)
        | Node::SEmpty(_) => e.clone(),
        other => match map_children_if_changed(other, |c, k| subst_at(c, val, depth + k)) {
            Some(node) => rc(node),
            None => e.clone(),
        },
    }
}

/// Substitute the innermost binder (`Var(0)`) with `val`.
pub fn subst(e: &Expr, val: &Expr) -> Expr {
    subst_at(e, val, 0)
}

/// Substitute two binders (`Var(1) := v1`, `Var(0) := v0`) simultaneously,
/// where `v1` and `v0` both live in the outer context.
pub fn subst2(e: &Expr, v1: &Expr, v0: &Expr) -> Expr {
    subst(&subst_at(e, v1, 1), v0)
}

/// Substitute three binders (`Var(2) := v2`, `Var(1) := v1`, `Var(0) := v0`)
/// simultaneously, where all three live in the outer context.
pub fn subst3(e: &Expr, v2: &Expr, v1: &Expr, v0: &Expr) -> Expr {
    subst(&subst_at(&subst_at(e, v2, 2), v1, 1), v0)
}
