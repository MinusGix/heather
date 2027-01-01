//! DAG-memoized term traversals over `k1::Expr` so shared let/proof DAGs stay
//! linear in distinct nodes instead of blowing up exponentially.
use k1::hash::{HashMap, HashSet};
use k1::{Expr, Node, Node::*};

#[inline]
pub(crate) fn ptr(e: &Expr) -> usize {
    (&**e as *const Node) as usize
}

#[inline]
pub(crate) fn ptr_eq(a: &Expr, b: &Expr) -> bool {
    std::ptr::eq(&**a, &**b)
}

/// Visit every immediate child expression with the number of binders it crosses.
fn for_children(e: &Expr, mut f: impl FnMut(&Expr, u32)) {
    match &**e {
        Var(_) | Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat | Zero
        | NatLit(_) | NatBig(_) => {}
        Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => f(a, 0),
        Pi(a, b) | Lam(a, b) | Sigma(a, b) => {
            f(a, 0);
            f(b, 1);
        }
        App(a, b)
        | Refl(a, b)
        | SRefl(a, b)
        | MkSquash(a, b)
        | ElimEmpty(a, b)
        | ElimSEmpty(a, b) => {
            f(a, 0);
            f(b, 0);
        }
        Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) => {
            f(a, 0);
            f(b, 0);
            f(c, 0);
        }
        ElimNat(a, b, c, d) => {
            f(a, 0);
            f(b, 0);
            f(c, 0);
            f(d, 0);
        }
    }
}

/// Replace every occurrence of `Const(id, _)` with `with`, preserving pointer
/// equality on unchanged sub-DAGs. All inputs must outlive `memo`.
pub(crate) fn replace_const(
    t: &Expr,
    id: u32,
    with: &Expr,
    memo: &mut HashMap<usize, Expr>,
) -> Expr {
    let key = ptr(t);
    if let Some(hit) = memo.get(&key) {
        return hit.clone();
    }
    let out = if matches!(&**t, Const(i, _) if *i == id) {
        with.clone()
    } else {
        let mut changed = false;
        let mapped = t
            .map(
                &mut (&mut *memo, &mut changed),
                |(memo, changed), e, _| {
                    let r = replace_const(e, id, with, memo);
                    if !ptr_eq(&r, e) {
                        **changed = true;
                    }
                    Ok(r)
                },
                |_, l| Ok(l.clone()),
            )
            .expect("infallible map");
        if changed { mapped.expr() } else { t.clone() }
    };
    memo.insert(key, out.clone());
    out
}

/// Mark every free variable outside `t` (at binder offset `depth`) that appears in `t`.
pub(crate) fn mentions(t: &Expr, depth: u32, found: &mut [bool]) {
    fn go(t: &Expr, depth: u32, found: &mut [bool], seen: &mut HashSet<(usize, u32)>) {
        if t.loose_bvars() <= depth as u64 {
            return;
        }
        if let Var(i) = **t {
            found[(i - depth) as usize] = true;
            return;
        }
        if !seen.insert((ptr(t), depth)) {
            return;
        }
        for_children(t, |child, d| go(child, depth + d, found, seen));
    }
    go(t, depth, found, &mut HashSet::default());
}

pub(crate) fn shift(f: &mut k1::Fuel, e: &Expr, n: usize, cut: usize) -> k1::Result<Expr> {
    if n == 0 || e.loose_bvars() <= cut as u64 {
        return Ok(e.clone());
    }
    replace(f, e, &[], n, cut)
}

/// DAG-memoized equivalent of `k1::Fuel::replace`, preserving sharing for both
/// unchanged sub-DAGs and repeated occurrences of substituted arguments.
pub(crate) fn replace(
    f: &mut k1::Fuel,
    e: &Expr,
    args: &[Expr],
    up: usize,
    cut: usize,
) -> k1::Result<Expr> {
    if e.loose_bvars() <= cut as u64 {
        return Ok(e.clone());
    }
    let mut memo: HashMap<(usize, usize), Expr> = HashMap::default();
    let mut arg_shifts: HashMap<(usize, usize), Expr> = HashMap::default();
    fn go(
        f: &mut k1::Fuel,
        e: &Expr,
        args: &[Expr],
        up: usize,
        cut: usize,
        memo: &mut HashMap<(usize, usize), Expr>,
        arg_shifts: &mut HashMap<(usize, usize), Expr>,
    ) -> k1::Result<Expr> {
        if e.loose_bvars() <= cut as u64 {
            return Ok(e.clone());
        }
        let key = (ptr(e), cut);
        if let Some(hit) = memo.get(&key) {
            return Ok(hit.clone());
        }
        f.enter()?;
        let res = (|| -> k1::Result<Expr> {
            f.tick()?;
            if let Var(i) = **e {
                let i = i as usize;
                let j = i - cut;
                return if j < args.len() {
                    let arg_idx = args.len() - 1 - j;
                    if cut == 0 {
                        Ok(args[arg_idx].clone())
                    } else if let Some(hit) = arg_shifts.get(&(arg_idx, cut)) {
                        Ok(hit.clone())
                    } else {
                        let shifted = shift(f, &args[arg_idx], cut, 0)?;
                        arg_shifts.insert((arg_idx, cut), shifted.clone());
                        Ok(shifted)
                    }
                } else {
                    Ok(Var((i - args.len() + up)
                        .try_into()
                        .map_err(|_| k1::Error::Overflow)?)
                    .expr())
                };
            }
            let mut changed = false;
            let mapped = e.map(
                &mut (&mut *f, &mut *memo, &mut *arg_shifts, &mut changed),
                |(f, memo, arg_shifts, changed), a, d| {
                    let r = go(f, a, args, up, cut + d as usize, memo, arg_shifts)?;
                    if !ptr_eq(&r, a) {
                        **changed = true;
                    }
                    Ok(r)
                },
                |_, l| Ok(l.clone()),
            )?;
            Ok(if changed { mapped.expr() } else { e.clone() })
        })();
        f.leave();
        let out = res?;
        memo.insert(key, out.clone());
        Ok(out)
    }
    go(f, e, args, up, cut, &mut memo, &mut arg_shifts)
}
