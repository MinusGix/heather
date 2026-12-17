//! De Bruijn lifting and substitution over `Expr`.
//!
//! One uniform recursive traversal per operation. Global constants (`Const`)
//! are always closed and addressed by absolute position, so they are untouched.

use crate::check::Error;
use crate::expr::{Expr, Node, rc};
use crate::hash::{FastBuildHasher, FastMap};
use crate::reduce::Budget;

/// Visit every child of `node` with `f(child, added_binders)`.
pub fn for_each_child(node: &Node, mut f: impl FnMut(&Expr, u32)) {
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
        | Node::SEmpty(_) => {}

        Node::Pi(a, b) | Node::Lam(a, b) | Node::Sigma(a, b) | Node::W(a, b) | Node::Wf(_, a, b) => {
            f(a, 0);
            f(b, 1);
        }
        Node::App(a, b)
        | Node::Sum(a, b)
        | Node::Refl(a, b)
        | Node::SRefl(a, b)
        | Node::MkSquash(a, b) => {
            f(a, 0);
            f(b, 0);
        }
        Node::Pair(at, bt, a, b) | Node::Sup(at, bt, a, b) | Node::Supf(_, at, bt, a, b) => {
            f(at, 0);
            f(bt, 1);
            f(a, 0);
            f(b, 0);
        }
        Node::Fst(p) | Node::Snd(p) | Node::Succ(p) | Node::Squash(p) | Node::UnsquashEmpty(p) => {
            f(p, 0);
        }
        Node::ElimEmpty(m, s) | Node::ElimSEmpty(m, s) => {
            f(m, 1);
            f(s, 0);
        }
        Node::Inl(a, b, c) | Node::Inr(a, b, c) | Node::Id(a, b, c) | Node::SEq(a, b, c) => {
            f(a, 0);
            f(b, 0);
            f(c, 0);
        }
        Node::Case(m, cl, cr, s) => {
            f(m, 1);
            f(cl, 1);
            f(cr, 1);
            f(s, 0);
        }
        Node::ElimNat(m, b, st, s) => {
            f(m, 1);
            f(b, 0);
            f(st, 2);
            f(s, 0);
        }
        Node::J(m, b, eq) => {
            f(m, 2);
            f(b, 0);
            f(eq, 0);
        }
        Node::ElimSquash(m, c, s) => {
            f(m, 1);
            f(c, 1);
            f(s, 0);
        }
        Node::ElimW(m, st, s) | Node::ElimWf(m, st, s) => {
            f(m, 1);
            f(st, 3);
            f(s, 0);
        }
    }
}

/// Compute the strict upper bound on free de Bruijn indices of `node` in O(1)
/// from its immediate children's `loose_bvars` bounds.
pub fn node_loose_bvars(node: &Node) -> u32 {
    if let Node::Var(i) = node {
        return i.saturating_add(1);
    }
    let mut bound = 0u32;
    for_each_child(node, |c, k| {
        bound = bound.max(c.loose_bvars().saturating_sub(k));
    });
    bound
}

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
        if !Expr::ptr_eq(c, &nc) {
            changed = true;
        }
        nc
    });
    changed.then_some(mapped)
}

/// `i + by` for a lifted de Bruijn index. An index that would leave `u32`
/// cannot belong to a well-scoped term (reaching `2^32` by lifting needs that
/// many enclosing binders), so this stops the checker instead of wrapping to a
/// different variable, whatever overflow setting the build profile carries.
#[inline]
fn lifted_index(i: u32, by: u32) -> u32 {
    match i.checked_add(by) {
        Some(j) => j,
        None => panic!("K0 de Bruijn index overflow: {i} + {by}"),
    }
}

fn lift_memo(e: &Expr, by: u32, cutoff: u32, memo: &mut SubstMemo) -> Expr {
    if by == 0 || e.loose_bvars() <= cutoff {
        return e.clone();
    }
    let id = e.ptr_id();
    if let Some(cached) = memo.get(id, cutoff) {
        return cached;
    }
    let res = match &**e {
        Node::Var(i) => {
            if *i >= cutoff {
                rc(Node::Var(lifted_index(*i, by)))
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
        other => match map_children_if_changed(other, |c, k| lift_memo(c, by, cutoff + k, memo)) {
            Some(node) => rc(node),
            None => e.clone(),
        },
    };
    memo.record(id, cutoff, &res);
    res
}

/// Shift every free variable `>= cutoff` up by `by` (DAG-memoized).
pub fn lift(e: &Expr, by: u32, cutoff: u32) -> Expr {
    if by == 0 || e.loose_bvars() <= cutoff {
        return e.clone();
    }
    let mut memo = SubstMemo::new();
    lift_memo(e, by, cutoff, &mut memo)
}

/// Substitute `Var(depth)` with `lift(val, depth, 0)` and decrement `Var(i)`
/// for `i > depth`.
pub fn subst_at(e: &Expr, val: &Expr, depth: u32) -> Expr {
    if e.loose_bvars() <= depth {
        return e.clone();
    }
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

/// Map every child of `node` with a fallible `f(child, added_binders) -> Option<Expr>`,
/// returning `None` on fuel exhaustion (8-byte niche-optimized return path).
fn try_map_children_opt(
    node: &Node,
    mut f: impl FnMut(&Expr, u32) -> Option<Expr>,
) -> Option<Node> {
    Some(match node {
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

        Node::Pi(a, b) => Node::Pi(f(a, 0)?, f(b, 1)?),
        Node::Lam(a, b) => Node::Lam(f(a, 0)?, f(b, 1)?),
        Node::App(a, b) => Node::App(f(a, 0)?, f(b, 0)?),

        Node::Sigma(a, b) => Node::Sigma(f(a, 0)?, f(b, 1)?),
        Node::Pair(at, bt, a, b) => Node::Pair(f(at, 0)?, f(bt, 1)?, f(a, 0)?, f(b, 0)?),
        Node::Fst(p) => Node::Fst(f(p, 0)?),
        Node::Snd(p) => Node::Snd(f(p, 0)?),

        Node::ElimEmpty(m, s) => Node::ElimEmpty(f(m, 1)?, f(s, 0)?),

        Node::Sum(a, b) => Node::Sum(f(a, 0)?, f(b, 0)?),
        Node::Inl(a, b, x) => Node::Inl(f(a, 0)?, f(b, 0)?, f(x, 0)?),
        Node::Inr(a, b, y) => Node::Inr(f(a, 0)?, f(b, 0)?, f(y, 0)?),
        Node::Case(m, cl, cr, s) => Node::Case(f(m, 1)?, f(cl, 1)?, f(cr, 1)?, f(s, 0)?),

        Node::Succ(n) => Node::Succ(f(n, 0)?),
        Node::ElimNat(m, b, st, s) => Node::ElimNat(f(m, 1)?, f(b, 0)?, f(st, 2)?, f(s, 0)?),

        Node::Id(t, a, b) => Node::Id(f(t, 0)?, f(a, 0)?, f(b, 0)?),
        Node::Refl(t, a) => Node::Refl(f(t, 0)?, f(a, 0)?),
        Node::J(m, b, eq) => Node::J(f(m, 2)?, f(b, 0)?, f(eq, 0)?),

        Node::SEq(t, a, b) => Node::SEq(f(t, 0)?, f(a, 0)?, f(b, 0)?),
        Node::SRefl(t, a) => Node::SRefl(f(t, 0)?, f(a, 0)?),
        Node::ElimSEmpty(m, s) => Node::ElimSEmpty(f(m, 1)?, f(s, 0)?),
        Node::Squash(a) => Node::Squash(f(a, 0)?),
        Node::MkSquash(t, a) => Node::MkSquash(f(t, 0)?, f(a, 0)?),
        Node::ElimSquash(m, c, s) => Node::ElimSquash(f(m, 1)?, f(c, 1)?, f(s, 0)?),
        Node::UnsquashEmpty(s) => Node::UnsquashEmpty(f(s, 0)?),

        Node::W(s, p) => Node::W(f(s, 0)?, f(p, 1)?),
        Node::Sup(s, p, a, cs) => Node::Sup(f(s, 0)?, f(p, 1)?, f(a, 0)?, f(cs, 0)?),
        Node::ElimW(m, st, s) => Node::ElimW(f(m, 1)?, f(st, 3)?, f(s, 0)?),

        Node::Wf(l, s, n) => Node::Wf(*l, f(s, 0)?, f(n, 1)?),
        Node::Supf(l, s, n, a, cs) => Node::Supf(*l, f(s, 0)?, f(n, 1)?, f(a, 0)?, f(cs, 0)?),
        Node::ElimWf(m, st, s) => Node::ElimWf(f(m, 1)?, f(st, 3)?, f(s, 0)?),
    })
}

/// Lazily-allocated DAG memo table for a single `lift_b` or `subst_at_b` call.
/// Stays `None` for small traversals (<= 32 open nodes) so tiny substitutions
/// allocate zero heap memory; switches to a `(ptr_id, depth) -> Expr` map on
/// larger DAGs so shared open sub-DAGs are traversed once and stay shared.
struct SubstMemo {
    steps: u32,
    map: Option<FastMap<(usize, u32), Expr>>,
}

impl SubstMemo {
    #[inline]
    fn new() -> Self {
        Self { steps: 0, map: None }
    }

    #[inline]
    fn get(&self, id: usize, d: u32) -> Option<Expr> {
        self.map.as_ref().and_then(|m| m.get(&(id, d)).cloned())
    }

    #[inline]
    fn record(&mut self, id: usize, d: u32, res: &Expr) {
        self.steps = self.steps.saturating_add(1);
        if self.steps > 8 {
            self.map
                .get_or_insert_with(|| FastMap::with_capacity_and_hasher(64, FastBuildHasher::default()))
                .insert((id, d), res.clone());
        }
    }
}

fn lift_opt(
    e: &Expr,
    by: u32,
    cutoff: u32,
    budget: &mut Budget,
    memo: &mut SubstMemo,
) -> Option<Expr> {
    if by == 0 || e.loose_bvars() <= cutoff {
        return Some(e.clone());
    }
    let id = e.ptr_id();
    if let Some(cached) = memo.get(id, cutoff) {
        return Some(cached);
    }
    if !budget.spend_subst_node() {
        return None;
    }
    let res = match &**e {
        Node::Var(i) => {
            if *i >= cutoff {
                rc(Node::Var(lifted_index(*i, by)))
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
        other => {
            let mut changed = false;
            let mapped = try_map_children_opt(other, |c, k| {
                let nc = lift_opt(c, by, cutoff + k, budget, memo)?;
                if !Expr::ptr_eq(c, &nc) {
                    changed = true;
                }
                Some(nc)
            })?;
            if changed { rc(mapped) } else { e.clone() }
        }
    };
    memo.record(id, cutoff, &res);
    Some(res)
}

fn subst_at_opt(
    e: &Expr,
    val: &Expr,
    depth: u32,
    budget: &mut Budget,
    memo: &mut SubstMemo,
    lifted_val: &mut Option<FastMap<u32, Expr>>,
) -> Option<Expr> {
    if e.loose_bvars() <= depth {
        return Some(e.clone());
    }
    let id = e.ptr_id();
    if let Some(cached) = memo.get(id, depth) {
        return Some(cached);
    }
    if !budget.spend_subst_node() {
        return None;
    }
    let res = match &**e {
        Node::Var(i) => {
            if *i == depth {
                if depth == 0 || val.loose_bvars() == 0 {
                    val.clone()
                } else if let Some(cached) = lifted_val.as_ref().and_then(|m| m.get(&depth)) {
                    cached.clone()
                } else {
                    let mut lift_memo = SubstMemo::new();
                    let l = lift_opt(val, depth, 0, budget, &mut lift_memo)?;
                    lifted_val
                        .get_or_insert_with(FastMap::default)
                        .insert(depth, l.clone());
                    l
                }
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
        other => {
            let mut changed = false;
            let mapped = try_map_children_opt(other, |c, k| {
                let nc = subst_at_opt(c, val, depth + k, budget, memo, lifted_val)?;
                if !Expr::ptr_eq(c, &nc) {
                    changed = true;
                }
                Some(nc)
            })?;
            if changed { rc(mapped) } else { e.clone() }
        }
    };
    memo.record(id, depth, &res);
    Some(res)
}

/// Fuel-metered `lift`: charges `budget.subst_fuel` per visited open node so
/// shared DAGs cannot cause unmetered CPU blowup.
pub fn lift_b(e: &Expr, by: u32, cutoff: u32, budget: &mut Budget) -> Result<Expr, Error> {
    let mut memo = SubstMemo::new();
    lift_opt(e, by, cutoff, budget, &mut memo).ok_or(Error::OutOfFuel)
}

/// Fuel-metered `subst_at`: charges `budget.subst_fuel` per visited open node
/// so shared DAGs cannot cause unmetered CPU blowup.
pub fn subst_at_b(
    e: &Expr,
    val: &Expr,
    depth: u32,
    budget: &mut Budget,
) -> Result<Expr, Error> {
    let mut memo = SubstMemo::new();
    let mut lifted_val = None;
    subst_at_opt(e, val, depth, budget, &mut memo, &mut lifted_val).ok_or(Error::OutOfFuel)
}

/// Fuel-metered simultaneous substitution: replaces `Var(depth + j)` (`0 <= j < vals.len()`)
/// with `lift(vals[vals.len() - 1 - j], depth, 0)` and shifts `Var(i >= depth + vals.len())`
/// down by `vals.len()`.
///
/// Arguments are in application order and share the outer context. Traverse
/// the body once, preserving DAG sharing via `SubstMemo`. Never substitute
/// one argument into another, even when they contain free variables.
fn subst_many_opt(
    e: &Expr,
    vals: &[Expr],
    depth: u32,
    budget: &mut Budget,
    memo: &mut SubstMemo,
    lifted_vals: &mut Option<FastMap<(u32, u32), Expr>>,
) -> Option<Expr> {
    let k = vals.len() as u32;
    if k == 0 || e.loose_bvars() <= depth {
        return Some(e.clone());
    }
    let id = e.ptr_id();
    if let Some(cached) = memo.get(id, depth) {
        return Some(cached);
    }
    if !budget.spend_subst_node() {
        return None;
    }
    let res = match &**e {
        Node::Var(i) => {
            if *i >= depth {
                let rel = *i - depth;
                if rel < k {
                    let val = &vals[(k - 1 - rel) as usize];
                    if depth == 0 || val.loose_bvars() == 0 {
                        val.clone()
                    } else if let Some(cached) =
                        lifted_vals.as_ref().and_then(|m| m.get(&(rel, depth)))
                    {
                        cached.clone()
                    } else {
                        let mut lift_memo = SubstMemo::new();
                        let l = lift_opt(val, depth, 0, budget, &mut lift_memo)?;
                        lifted_vals
                            .get_or_insert_with(FastMap::default)
                            .insert((rel, depth), l.clone());
                        l
                    }
                } else {
                    rc(Node::Var(*i - k))
                }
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
        other => {
            let mut changed = false;
            let mapped = try_map_children_opt(other, |c, b| {
                let nc = subst_many_opt(c, vals, depth + b, budget, memo, lifted_vals)?;
                if !Expr::ptr_eq(c, &nc) {
                    changed = true;
                }
                Some(nc)
            })?;
            if changed { rc(mapped) } else { e.clone() }
        }
    };
    memo.record(id, depth, &res);
    Some(res)
}

pub fn subst_many_b(e: &Expr, vals: &[Expr], budget: &mut Budget) -> Result<Expr, Error> {
    if vals.is_empty() || e.loose_bvars() == 0 {
        return Ok(e.clone());
    }
    if vals.len() == 1 {
        return subst_b(e, &vals[0], budget);
    }
    let mut memo = SubstMemo::new();
    let mut lifted_vals = None;
    subst_many_opt(e, vals, 0, budget, &mut memo, &mut lifted_vals).ok_or(Error::OutOfFuel)
}

pub fn subst_b(e: &Expr, val: &Expr, budget: &mut Budget) -> Result<Expr, Error> {
    subst_at_b(e, val, 0, budget)
}

pub fn subst2_b(e: &Expr, v1: &Expr, v0: &Expr, budget: &mut Budget) -> Result<Expr, Error> {
    subst_many_b(e, &[v1.clone(), v0.clone()], budget)
}

pub fn subst3_b(
    e: &Expr,
    v2: &Expr,
    v1: &Expr,
    v0: &Expr,
    budget: &mut Budget,
) -> Result<Expr, Error> {
    subst_many_b(e, &[v2.clone(), v1.clone(), v0.clone()], budget)
}

/// Substitute three binders (`Var(2) := v2`, `Var(1) := v1`, `Var(0) := v0`)
/// simultaneously, where all three live in the outer context.
pub fn subst3(e: &Expr, v2: &Expr, v1: &Expr, v0: &Expr) -> Expr {
    subst(&subst_at(&subst_at(e, v2, 2), v1, 1), v0)
}
