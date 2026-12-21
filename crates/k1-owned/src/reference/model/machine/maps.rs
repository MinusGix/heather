//! Fixed-trip refinement for the forward maps. The register
//! file (including scratch and flags) is threaded unchanged between blocks.
//! Reads use the input snapshot. Writes accumulate in program order.
use super::*;

fn answer() -> Expr {
    Sigma(Nat.expr(), mem()).expr()
}
fn answer_pair(ax: Expr, m: Expr) -> Expr {
    Pair(answer(), ax, m).expr()
}
fn file() -> Expr {
    tuple_type(N)
}

pub(super) fn prove(
    book: &mut Book,
    k: Kernel,
    block: Expr,
    setup: Expr,
    read: Expr,
    write: Expr,
) -> Check<Snapshot> {
    // The two-buffer kernels count elements in a register. The others
    // advance a byte pointer. Keep both address recurrences explicit.
    let paired = matches!(k, CopySlice | AxpyInplace);
    let address = |base: Expr, i: Expr| if paired { indexed(base, i) } else { i };
    let advance = |i: Expr| {
        if paired {
            Succ(i).expr()
        } else {
            add(i, lit(8))
        }
    };
    // unpack m base n i
    let reader = pi(Nat.expr(), list());
    let word = read.apps([v(5), address(v(4), v(0))]);
    let arm = fun(lam(
        reader.clone(),
        fun(cell(word, v(1).app(advance(v(0))))),
    ));
    let unpack = book.define(
        None,
        lam(
            mem(),
            fun(fun(ElimNat(fun(reader), fun(nil()), arm, v(0)).expr())),
        ),
    )?;

    // commit base xs i out
    let writer = pi(Nat.expr(), pi(mem(), mem()));
    let tail = v(2).apps([advance(v(1)), write.apps([v(0), address(v(6), v(1)), v(4)])]);
    let arm = fun(lam(list(), lam(writer.clone(), fun(lam(mem(), tail)))));
    let commit = book.define(
        None,
        fun(lam(
            list(),
            rec().apps([lam(list(), writer), fun(lam(mem(), v(0))), arm, v(0)]),
        )),
    )?;

    // run m n registers out
    let runner = pi(file(), pi(mem(), answer()));
    let ret = if k == CopySlice { SI } else { AX };
    let base = lam(file(), lam(mem(), answer_pair(get(v(1), ret), v(0))));
    // m n pred ih registers out
    let advance = |load: Expr, store_word: Expr| {
        let next = block.apps([load.app(v(5)), v(1)]);
        let store = store_word.apps([v(0), get(next.clone(), ADDR), get(next.clone(), DATA)]);
        v(2).apps([next, store])
    };
    let apply = advance(v(7), v(6));
    let arm = fun(lam(
        runner.clone(),
        lam(file(), lam(mem(), apply)),
    ));
    let run = book.define(
        None,
        rip::abstract_memory(lam(mem(), fun(ElimNat(fun(runner), base, arm, v(0)).expr()))),
    )?.apps([read.clone(), write.clone()]);

    let spec = |m: Expr, n: Expr, i: Expr, src: Expr, dst: Expr, lo: Expr, hi: Expr| {
        let xs = unpack.apps([m.clone(), src, n.clone(), i.clone()]);
        let ys = unpack.apps([m, dst, n, i]);
        match k {
            CopySlice => c(4).apps([ys, xs]),
            AxpyInplace => c(4).apps([lo, xs, ys]),
            ZeroU64 | SquareInplace => c(4).app(xs),
            ClampInplace => c(4).apps([xs, lo, hi]),
            _ => c(4).apps([xs, lo]),
        }
    };
    let goal = |m: Expr, n: Expr| {
        let reg = |j| get(v(1), j);
        let (i, src, dst, lo) = match k {
            CopySlice => (reg(AX), reg(DX), reg(DI), lit(0)),
            AxpyInplace => (reg(DX), reg(R9), reg(CX), reg(R10)),
            _ => (reg(DI), lit(0), lit(0), reg(DX)),
        };
        let ys = spec(
            up(&m, 2),
            up(&n, 2),
            i.clone(),
            src,
            dst.clone(),
            lo,
            reg(CX),
        );
        let rhs = answer_pair(reg(ret), commit.apps([dst, ys, i, v(0)]));
        let lhs = run.apps([up(&m, 2), up(&n, 2), v(1), v(0)]);
        pi(file(), pi(mem(), eq(answer(), lhs, rhs)))
    };
    let base = lam(
        file(),
        lam(
            mem(),
            Refl(answer(), answer_pair(get(v(1), ret), v(0))).expr(),
        ),
    );
    let ih = advance(read.clone(), write.clone());
    let arm = fun(lam(goal(v(2), v(0)), lam(file(), lam(mem(), ih))));
    let ind = ElimNat(fun(goal(v(2), v(0))), base, arm, v(0)).expr();
    let lemma = book.define(
        Some(pi(mem(), pi(Nat.expr(), goal(v(1), v(0))))),
        lam(mem(), fun(ind)),
    )?;

    // SysV specialization: m p q n lo hi.
    let [m, p, q, n, lo, hi] = [v(5), v(4), v(3), v(2), v(1), v(0)];
    let mut r: File = std::array::from_fn(|_| lit(0));
    let (i, src, dst) = match k {
        CopySlice => {
            r[DI] = q.clone();
            r[SI] = n.clone();
            r[DX] = p.clone();
            r[CX] = n.clone();
            (lit(0), p, q)
        }
        AxpyInplace => {
            r[DI] = lo.clone();
            r[SI] = p.clone();
            r[DX] = n.clone();
            r[CX] = q.clone();
            r[R8] = n.clone();
            (lit(0), p, q)
        }
        _ => {
            r[DI] = p.clone();
            r[SI] = n.clone();
            r[DX] = lo.clone();
            r[CX] = hi.clone();
            (p, lit(0), lit(0))
        }
    };
    let init = setup.apps([read.app(m.clone()), tuple(&r)]);
    let lhs = run.apps([m.clone(), n.clone(), init.clone(), m.clone()]);
    let ys = spec(m.clone(), n.clone(), i.clone(), src, dst.clone(), lo, hi);
    let rhs = answer_pair(n.clone(), commit.apps([dst, ys, i, m.clone()]));
    let body = lemma.apps([m.clone(), n, init, m]);
    let ty = (0..5).fold(eq(answer(), lhs, rhs.clone()), |t, _| pi(Nat.expr(), t));
    let proof = book.define(
        Some(pi(mem(), ty)),
        lam(mem(), (0..5).fold(body, |t, _| fun(t))),
    )?;
    let spec = book.define(None, lam(mem(), (0..5).fold(rhs, |t, _| fun(t))))?;
    Ok(Snapshot { run, proof, spec, reverse: None })
}
