//! The physical counterpart of reverse.rs. Gather pairs in the same
//! outside-in order and commit both projected stores per pair.
use super::super::reverse::{endpoints, fold, pairs};
use super::*;

pub(super) struct Reverse {
    pub views: reverse::Views,
    pub gather: Expr,
    pub swap: Expr,
    pub commit: Expr,
}

pub(super) fn prove(
    book: &mut Book,
    block: Expr,
    setup: Expr,
    read: Expr,
    write: Expr,
    step: Expr,
) -> Check<Snapshot> {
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

    // Materialize the output pairs once. Both the physical commit
    // and the two list views consume precisely this sequence.
    let swapped = |side| step.apps([Fst(v(2)).expr(), Snd(v(2)).expr(), lit(side)]);
    let pair = Pair(endpoints(), swapped(1), swapped(0)).expr();
    let arm = lam(endpoints(), lam(pairs(), lam(pairs(), c(2).apps([endpoints(), pair, v(0)]))));
    let swap = book.define(None, lam(pairs(), fold().apps([
        lam(pairs(), pairs()), c(1).app(endpoints()), arm, v(0),
    ])))?;
    let views = reverse::prove(book, swap.clone())?;

    // pairs pair tail ih lo hi out
    let writer = pi(Nat.expr(), pi(Nat.expr(), pi(mem(), mem())));
    let left = write.apps([v(0), v(2), Fst(v(5)).expr()]);
    let hi = minus(v(1), 8);
    let right = write.apps([left, add(hi.clone(), lit(8)), Snd(v(5)).expr()]);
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
    let advance = |load: Expr, store_word: Expr| {
        let next = block.apps([load.app(v(5)), v(1)]);
        let reg = |j| get(next.clone(), j);
        let left = store_word.apps([v(0), reg(PREV_ADDR), reg(PREV_DATA)]);
        let out = store_word.apps([left, reg(ADDR), reg(DATA)]);
        v(2).apps([next, out])
    };
    let apply = advance(v(7), v(6));
    let arm = fun(lam(runner.clone(), bind(apply)));
    let run = book.define(
        None,
        rip::abstract_memory(lam(mem(), fun(ElimNat(fun(runner), bind(result(v(0))), arm, v(0)).expr()))),
    )?.apps([read.clone(), write.clone()]);
    let spec = |m: Expr, n: Expr, p: Expr, q: Expr, out: Expr| {
        let ps = gather.apps([m, n, p.clone(), q.clone()]);
        commit.apps([swap.app(ps), p, q, out])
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
    let arm = fun(lam(goal(v(2), v(0)), bind(advance(read.clone(), write.clone()))));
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
    let proof = book.define(
        Some(pi(
            mem(),
            pi(Nat.expr(), pi(Nat.expr(), eq(answer, lhs, rhs.clone()))),
        )),
        lam(mem(), fun(fun(body))),
    )?;
    let spec = book.define(None, lam(mem(), fun(fun(rhs))))?;
    let reverse = Some(Reverse { views, gather, swap, commit });
    Ok(Snapshot { run, proof, spec, reverse })
}
