//! A list of endpoint pairs, outside in, and an optional center.
//! Generalize over both the suffix and the accumulator so the induction
//! needs no append, associativity or involution axioms.
use super::*;

pub(super) fn endpoints() -> Expr {
    Sigma(Nat.expr(), Nat.expr()).expr()
}
pub(super) fn pairs() -> Expr {
    c(0).app(endpoints())
}
pub(super) fn fold() -> Expr {
    Const(3, vec![L::zero()]).expr().app(endpoints())
}

pub(super) fn prove(book: &mut Book, step: Expr) -> Check<()> {
    let f = pi(list(), list());
    let arm = fun(lam(
        list(),
        lam(f.clone(), lam(list(), v(1).app(cell(v(3), v(0))))),
    ));
    let rev = book.define(
        None,
        lam(
            list(),
            rec().apps([lam(list(), f.clone()), lam(list(), v(0)), arm, v(0)]),
        ),
    )?;
    let mut cases = vec![];
    for odd in [false, true] {
        // center, pairs, pair, tail, ih, suffix
        let mut build = |swap: bool| {
            let x = Fst(v(3)).expr();
            let y = Snd(v(3)).expr();
            let (a, b) = if swap {
                (
                    step.apps([x.clone(), y.clone(), NatLit(1).expr()]),
                    step.apps([x, y, Zero.expr()]),
                )
            } else {
                (x, y)
            };
            let body = cell(a, v(1).app(cell(b, v(0))));
            let arm = lam(endpoints(), lam(pairs(), lam(f.clone(), lam(list(), body))));
            let center = if odd { cell(v(2), v(0)) } else { v(0) };
            book.define(
                None,
                fun(lam(
                    pairs(),
                    fold().apps([lam(pairs(), f.clone()), lam(list(), center), arm, v(0)]),
                )),
            )
        };
        let before = build(false)?;
        let after = build(true)?;
        // rev (before ps suffix) acc = rev suffix (after ps acc)
        let goal = |ps: Expr, mid: Expr| {
            let left = before.apps([up(&mid, 2), up(&ps, 2), v(1)]);
            let right = after.apps([up(&mid, 2), up(&ps, 2), v(0)]);
            pi(
                list(),
                pi(
                    list(),
                    eq(list(), rev.apps([left, v(0)]), rev.apps([v(1), right])),
                ),
            )
        };
        let center = if odd { cell(v(3), v(0)) } else { v(0) };
        let base = lam(
            list(),
            lam(list(), Refl(list(), rev.apps([v(1), center])).expr()),
        );
        // mid ps pair tail ih suffix acc
        let ih = v(2).apps([cell(Snd(v(4)).expr(), v(1)), cell(Fst(v(4)).expr(), v(0))]);
        let arm = lam(
            endpoints(),
            lam(pairs(), lam(goal(v(0), v(3)), lam(list(), lam(list(), ih)))),
        );
        let ind = fold().apps([lam(pairs(), goal(v(0), v(2))), base, arm, v(0)]);
        let lemma = book.define(
            Some(pi(Nat.expr(), pi(pairs(), goal(v(0), v(1))))),
            fun(lam(pairs(), ind)),
        )?;
        let ty = eq(
            list(),
            c(4).app(before.apps([v(1), v(0), nil()])),
            after.apps([v(1), v(0), nil()]),
        );
        cases.push((ty, lemma.apps([v(1), v(0), nil(), nil()])));
    }
    let (odd, b) = cases.pop().unwrap();
    let (even, a) = cases.pop().unwrap();
    let both = Sigma(even, up(&odd, 1)).expr();
    book.define(
        Some(pi(Nat.expr(), pi(pairs(), both.clone()))),
        fun(lam(pairs(), Pair(both, a, b).expr())),
    )?;
    Ok(())
}
