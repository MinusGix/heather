//! Forward scalar kernels. A search returns a relative index by counting
//! taken data branches. Its separate increment block advances the index.
use super::*;

pub(super) fn prove(
    book: &mut Book,
    k: Kernel,
    block: Expr,
    setup: Expr,
    read: Expr,
    flat: Option<(Expr, Expr)>,
    advance: Option<Expr>,
) -> Check<Snapshot> {
    let dot = k == DotProduct;
    let count = k == CountZero;
    let search = !dot && !count;
    let acc = if dot { SI } else { AX };
    let file = tuple_type(N);
    let reader = pi(Nat.expr(), list());
    // m base n pred ih i
    let addr = if count { v(0) } else { indexed(v(4), v(0)) };
    let inc = if count {
        add(v(0), lit(8))
    } else {
        Succ(v(0)).expr()
    };
    let arm = fun(lam(
        reader.clone(),
        fun(cell(read.apps([v(5), addr]), v(1).app(inc))),
    ));
    let unpack = book.define(
        None,
        lam(
            mem(),
            fun(fun(ElimNat(fun(reader), fun(nil()), arm, v(0)).expr())),
        ),
    )?;

    // m n pred ih registers
    let runner = pi(file.clone(), Nat.expr());
    let base = if search { lit(0) } else { get(v(0), acc) };
    let s = block.apps([read.app(v(4)), v(0)]);
    let next = match advance {
        Some(f) => f.apps([read.app(v(4)), s.clone()]),
        None => s.clone(),
    };
    let project = |flag: Expr, x: Expr| choose(flag, Succ(x).expr(), lit(0));
    let tail = v(1).app(next.clone());
    let body = if search {
        project(get(s.clone(), TAKEN), tail)
    } else {
        tail
    };
    let arm = fun(lam(runner.clone(), lam(file.clone(), body)));
    let run = book.define(
        None,
        lam(
            mem(),
            fun(ElimNat(fun(runner), lam(file.clone(), base.clone()), arm, v(0)).expr()),
        ),
    )?;

    let args = |m: Expr, n: Expr, state: Expr| {
        let r = |j| get(state.clone(), j);
        let (p, q, i) = match k {
            CountZero => (lit(0), lit(0), r(DI)),
            DotProduct => (r(R8), r(R9), r(AX)),
            FindZero => (r(DI), lit(0), r(DX)),
            _ => (r(DI), r(DX), r(AX)),
        };
        let xs = unpack.apps([m.clone(), p, n.clone(), i.clone()]);
        let ys = unpack.apps([m, q, n, i]);
        if count || k == FindZero {
            vec![xs]
        } else {
            vec![xs, ys]
        }
    };
    let goal = |m: Expr, n: Expr| {
        let m = up(&m, 1);
        let n = up(&n, 1);
        let xs = args(m.clone(), n.clone(), v(0));
        let rhs = match &flat {
            Some((f, _)) => f.apps(xs).app(get(v(0), acc)),
            None => c(4).apps(xs),
        };
        pi(file.clone(), equal(run.apps([m, n, v(0)]), rhs))
    };
    let mut ih = v(1).app(next.clone());
    if search {
        let x = run.apps([v(4), v(2), next]);
        let flag = get(s, TAKEN);
        let lhs = project(flag.clone(), x.clone());
        let family = fun(lam(
            equal(up(&x, 1), v(0)),
            equal(up(&lhs, 2), project(up(&flag, 2), v(1))),
        ));
        ih = J(family, Refl(Nat.expr(), lhs).expr(), ih).expr();
    }
    let arm = fun(lam(goal(v(2), v(0)), lam(file.clone(), ih)));
    let base = lam(file.clone(), Refl(Nat.expr(), base).expr());
    let ind = ElimNat(fun(goal(v(2), v(0))), base, arm, v(0)).expr();
    let lemma = book.define(
        Some(pi(mem(), pi(Nat.expr(), goal(v(1), v(0))))),
        lam(mem(), fun(ind)),
    )?;

    let [m, p, q, n] = [v(3), v(2), v(1), v(0)];
    let mut r: File = std::array::from_fn(|_| lit(0));
    r[DI] = p.clone();
    r[SI] = n.clone();
    r[DX] = q.clone();
    r[CX] = n.clone();
    let init = setup.apps([read.app(m.clone()), tuple(&r)]);
    let lhs = run.apps([m.clone(), n.clone(), init.clone()]);
    let mut xs = vec![unpack.apps([
        m.clone(),
        if count { lit(0) } else { p.clone() },
        n.clone(),
        if count { p } else { lit(0) },
    ])];
    if dot || k == MemcmpU64 {
        xs.push(unpack.apps([m.clone(), q, n.clone(), lit(0)]));
    }
    let rhs = c(4).apps(xs.clone());
    let mut proof = lemma.apps([m, n, init]);
    if let Some((f, path)) = flat {
        proof = trans(
            lhs.clone(),
            f.apps(xs.clone()).app(lit(0)),
            proof,
            path.apps(xs),
        );
    }
    let ty = pi(
        mem(),
        pi(Nat.expr(), pi(Nat.expr(), pi(Nat.expr(), equal(lhs, rhs.clone())))),
    );
    let proof = book.define(Some(ty), lam(mem(), fun(fun(fun(proof)))))?;
    let spec = book.define(None, lam(mem(), fun(fun(fun(rhs)))))?;
    Ok(Snapshot { run, proof, spec, reverse: None })
}

// Reverse traversal. Generalize over a suffix that has already been
// accumulated, so the next block prepends exactly one cell to it.
pub(super) fn sum_loop(book: &mut Book, block: Expr, setup: Expr, read: Expr) -> Check<Expr> {
    // collect m p n suffix
    let f = pi(list(), list());
    // m p n pred ih suffix
    let word = read.apps([v(5), indexed(v(4), v(2))]);
    let arm = fun(lam(f.clone(), lam(list(), v(1).app(cell(word, v(0))))));
    let collect = book.define(
        None,
        lam(
            mem(),
            fun(fun(ElimNat(fun(f), lam(list(), v(0)), arm, v(0)).expr())),
        ),
    )?;
    // run m fuel DI SI AX. SI is independent of the induction argument.
    let t = pi(Nat.expr(), pi(Nat.expr(), pi(Nat.expr(), Nat.expr())));
    // m fuel pred ih DI SI AX
    let mut r: File = std::array::from_fn(|_| lit(0));
    r[DI] = v(2);
    r[SI] = v(1);
    r[AX] = v(0);
    let next = block.apps([read.app(v(6)), tuple(&r)]);
    let tail = v(3).apps([get(next.clone(), DI), get(next.clone(), SI), get(next, AX)]);
    let arm = fun(lam(t.clone(), fun(fun(fun(tail)))));
    let run = book.define(
        None,
        lam(
            mem(),
            fun(ElimNat(fun(t), fun(fun(fun(v(0)))), arm, v(0)).expr()),
        ),
    )?;
    // m p seed n suffix
    let goal = |m: Expr, p: Expr, seed: Expr, n: Expr| {
        let xs = collect.apps([up(&m, 1), up(&p, 1), up(&n, 1), v(0)]);
        let acc = sum(v(0), up(&seed, 1));
        let lhs = run.apps([up(&m, 1), up(&n, 1), up(&p, 1), up(&n, 1), acc]);
        pi(list(), equal(lhs, sum(xs, up(&seed, 1))))
    };
    let base = lam(list(), Refl(Nat.expr(), sum(v(0), v(2))).expr());
    // m p seed n pred ih suffix
    let word = read.apps([v(6), indexed(v(5), v(2))]);
    let arm = fun(lam(
        goal(v(4), v(3), v(2), v(0)),
        lam(list(), v(1).app(cell(word, v(0)))),
    ));
    let ind = ElimNat(fun(goal(v(4), v(3), v(2), v(0))), base, arm, v(0)).expr();
    let ty = |t| pi(mem(), pi(Nat.expr(), pi(Nat.expr(), pi(Nat.expr(), t))));
    let bind = |x| lam(mem(), fun(fun(fun(x))));
    let lemma = book.define(Some(ty(goal(v(3), v(2), v(1), v(0)))), bind(ind))?;
    let mut r: File = std::array::from_fn(|_| lit(0));
    r[DI] = v(2);
    r[DX] = v(1);
    r[SI] = v(0);
    let init = setup.apps([read.app(v(3)), tuple(&r)]);
    let lhs = run.apps([
        v(3),
        v(0),
        get(init.clone(), DI),
        get(init.clone(), SI),
        get(init, AX),
    ]);
    let rhs = sum(collect.apps([v(3), v(2), v(0), nil()]), v(1));
    book.define(
        Some(ty(equal(lhs, rhs))),
        bind(lemma.apps([v(3), v(2), v(1), v(0), nil()])),
    )
}
