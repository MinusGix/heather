//! The physical counterpart of reverse.rs. Gather pairs in the same
//! outside-in order and commit both projected stores per pair.
use super::super::reverse::{endpoints, fold, pairs};
use super::*;

pub(super) fn prove(
    book: &mut Book,
    block: Expr,
    setup: Expr,
    read: Expr,
    write: Expr,
    step: Expr,
) -> Check<Expr> {
    let file = tuple_type(N);
    let visit = pi(Nat.expr(), pi(Nat.expr(), pairs()));
    // m fuel pred ih lo hi
    let pair = Pair(
        endpoints(),
        read.apps([v(5), v(1)]),
        read.apps([v(5), v(0)]),
    )
    .expr();
    let tail = v(2).apps([add(v(1), lit(8)), minus(v(0), 8)]);
    let arm = fun(lam(
        visit.clone(),
        fun(fun(c(2).apps([endpoints(), pair, tail]))),
    ));
    let base = fun(fun(c(1).app(endpoints())));
    let gather = book.define(
        None,
        lam(mem(), fun(ElimNat(fun(visit), base, arm, v(0)).expr())),
    )?;

    // pairs pair tail ih lo hi out
    let writer = pi(Nat.expr(), pi(Nat.expr(), pi(mem(), mem())));
    let swapped = |side| step.apps([Fst(v(5)).expr(), Snd(v(5)).expr(), lit(side)]);
    let left = write.apps([v(0), v(2), swapped(1)]);
    let hi = minus(v(1), 8);
    let right = write.apps([left, add(hi.clone(), lit(8)), swapped(0)]);
    let tail = v(3).apps([add(v(2), lit(8)), hi, right]);
    let arm = lam(
        endpoints(),
        lam(pairs(), lam(writer.clone(), fun(fun(lam(mem(), tail))))),
    );
    let commit = book.define(
        None,
        lam(
            pairs(),
            fold().apps([lam(pairs(), writer), fun(fun(lam(mem(), v(0)))), arm, v(0)]),
        ),
    )?;

    let answer = Sigma(Nat.expr(), mem()).expr();
    let runner = pi(file.clone(), pi(mem(), answer.clone()));
    let result = |out| Pair(answer.clone(), get(v(1), AX), out).expr();
    let bind = |body| lam(file.clone(), lam(mem(), body));
    // m fuel pred ih registers out
    let next = block.apps([read.app(v(5)), v(1)]);
    let reg = |j| get(next.clone(), j);
    let left = write.apps([v(0), reg(PREV_ADDR), reg(PREV_DATA)]);
    let out = write.apps([left, reg(ADDR), reg(DATA)]);
    let apply = v(2).apps([next, out]);
    let arm = fun(lam(runner.clone(), bind(apply.clone())));
    let run = book.define(
        None,
        lam(
            mem(),
            fun(ElimNat(fun(runner), bind(result(v(0))), arm, v(0)).expr()),
        ),
    )?;
    let spec = |m: Expr, n: Expr, p: Expr, q: Expr, out: Expr| {
        let ps = gather.apps([m, n, p.clone(), q.clone()]);
        commit.apps([ps, p, q, out])
    };
    let goal = |m: Expr, n: Expr| {
        let rhs = result(spec(
            up(&m, 2),
            up(&n, 2),
            get(v(1), DI),
            get(v(1), DX),
            v(0),
        ));
        let lhs = run.apps([up(&m, 2), up(&n, 2), v(1), v(0)]);
        pi(file.clone(), pi(mem(), eq(answer.clone(), lhs, rhs)))
    };
    let base = bind(Refl(answer.clone(), result(v(0))).expr());
    let arm = fun(lam(goal(v(2), v(0)), bind(apply)));
    let ind = ElimNat(fun(goal(v(2), v(0))), base, arm, v(0)).expr();
    let lemma = book.define(
        Some(pi(mem(), pi(Nat.expr(), goal(v(1), v(0))))),
        lam(mem(), fun(ind)),
    )?;
    // m p n
    let mut r: File = std::array::from_fn(|_| lit(0));
    r[DI] = v(1);
    r[SI] = v(0);
    let init = setup.apps([read.app(v(2)), tuple(&r)]);
    let fuel = abi::half(v(0));
    let lhs = run.apps([v(2), fuel.clone(), init.clone(), v(2)]);
    let q = minus(indexed(v(1), v(0)), 8);
    let rhs = Pair(
        answer.clone(),
        v(0),
        spec(v(2), fuel.clone(), v(1), q, v(2)),
    )
    .expr();
    let body = lemma.apps([v(2), fuel, init, v(2)]);
    book.define(
        Some(pi(
            mem(),
            pi(Nat.expr(), pi(Nat.expr(), eq(answer, lhs, rhs))),
        )),
        lam(mem(), fun(fun(body))),
    )
}
