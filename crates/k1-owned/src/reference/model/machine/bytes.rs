//! Little-endian byte memory. Read all operands before committing the
//! write log. The observation address is arbitrary, including outside
//! both stores. Arithmetic representatives are truncated only on store.
use super::*;

pub(super) fn memory(book: &mut Book) -> Check<(Expr, Expr)> {
    // read m p = m[p] + 256 * (m[p+1] + ...).
    let mut word = v(1).app(add(v(0), lit(7)));
    for i in (0..7).rev() {
        word = add(v(1).app(add(v(0), lit(i))), product(lit(256), word));
    }
    let read = book.define(None, lam(mem(), fun(word)))?;

    let divmod = division(book)?;
    // write m p w a
    let mut out = v(3).app(v(0));
    let mut w = v(1);
    for i in 0..8 {
        let qr = divmod.app(w);
        out = choose(
            compare(v(0), add(v(2), lit(i)), true),
            Snd(qr.clone()).expr(),
            out,
        );
        w = Fst(qr).expr();
    }
    let write = book.define(None, lam(mem(), fun(fun(fun(out)))))?;
    Ok((read, write))
}

fn bind(body: Expr, ty: bool) -> Expr {
    let bind = |a, b| if ty { pi(a, b) } else { lam(a, b) };
    let inner = (0..8).fold(body, |b, _| bind(Nat.expr(), b));
    bind(mem(), inner)
}

// The live-in convention is the loop header after the successful guards.
// State observations include cursor movement, branch, scalar result or
// store transactions, and the committed byte at an arbitrary address.
pub(super) fn refine(
    book: &mut Book,
    k: Kernel,
    run: Expr,
    step: Expr,
    read: Expr,
    write: Expr,
) -> Check<Expr> {
    let [m, p, q, i, end, a, b, acc, at] = std::array::from_fn(|j| v(8 - j as u32));
    let load = |x| read.apps([m.clone(), x]);
    let mut r: File = std::array::from_fn(|_| lit(0));
    r[DI] = p.clone();
    r[AX] = acc.clone();
    r[DX] = a.clone();
    r[CX] = b.clone();
    let next = add(p.clone(), lit(8));
    let inc = Succ(i.clone()).expr();
    let ne = |x, y| choose(compare(x, y, true), lit(0), lit(1));
    let mut branch = ne(next.clone(), end.clone());
    let mut cursor = (DI, next.clone());
    let mut dest = p.clone();
    let mut scalar = None;
    let mut source = load(p.clone());
    let mut other = a.clone();
    let mut last = b.clone();
    match k {
        Sum => {
            r[SI] = inc;
            source = acc.clone();
            other = load(indexed(p, i.clone()));
            cursor = (SI, i.clone());
            branch = ne(i, lit(0));
            scalar = Some(AX);
        }
        CountZero => {
            r[DX] = end.clone();
            branch = ne(end, next);
            other = acc.clone();
            scalar = Some(AX);
        }
        FindZero => {
            r[DX] = i.clone();
            r[AX] = end;
            source = load(indexed(p, i.clone()));
            branch = source.clone();
            cursor = (DX, i);
        }
        MemcmpU64 => {
            r[AX] = i.clone();
            r[SI] = end;
            r[DX] = q.clone();
            source = load(indexed(p, i.clone()));
            other = load(indexed(q.clone(), i.clone()));
            branch = compare(source.clone(), other.clone(), true);
            cursor = (AX, i);
        }
        CopySlice => {
            r[AX] = i.clone();
            r[SI] = end.clone();
            r[DX] = q.clone();
            dest = indexed(p, i.clone());
            source = load(indexed(q.clone(), i));
            branch = ne(end, inc.clone());
            cursor = (AX, inc);
        }
        DotProduct => {
            r[AX] = i.clone();
            r[SI] = acc.clone();
            r[R8] = p.clone();
            r[R9] = q.clone();
            r[DI] = end.clone();
            source = acc.clone();
            other = load(indexed(p, i.clone()));
            last = load(indexed(q.clone(), i));
            branch = ne(end, inc.clone());
            cursor = (AX, inc);
            scalar = Some(SI);
        }
        AxpyInplace => {
            r[DX] = i.clone();
            r[CX] = q.clone();
            r[R9] = p.clone();
            r[R10] = a.clone();
            r[DI] = end.clone();
            source = a;
            other = load(indexed(p, i.clone()));
            dest = indexed(q.clone(), i);
            last = load(dest.clone());
            branch = ne(end, inc.clone());
            cursor = (DX, inc);
        }
        ReverseInplace => {
            r[R9] = end;
            r[DX] = add(q.clone(), lit(8));
            other = load(r[DX].clone());
        }
        ClampInplace => r[R9] = end,
        FloorInplace | CapInplace | ScaleInplace => r[R8] = end,
        ZeroU64 => r[DX] = end,
        SquareInplace | FillU64 | AddInplace => r[CX] = end,
    }
    let s = run.apps([read.app(m.clone()), tuple(&r)]);
    let reg = |j| get(s.clone(), j);
    let mut actual = vec![reg(cursor.0), reg(TAKEN)];
    let mut expected = vec![cursor.1, branch];
    let val = |z| step.apps([source.clone(), other.clone(), z]);
    let result = if k == CountZero {
        step.apps([source.clone(), other.clone()])
    } else {
        val(last)
    };
    if let Some(j) = scalar {
        actual.push(reg(j));
        expected.push(result);
    } else if matches!(k, FindZero | MemcmpU64) {
        actual.push(choose(reg(TAKEN), Succ(acc.clone()).expr(), lit(0)));
        expected.push(val(acc));
    } else {
        let mut old = m.clone();
        let mut spec = m;
        if k == ReverseInplace {
            actual.extend([reg(DX), reg(PREV_ADDR), reg(PREV_DATA)]);
            expected.extend([q.clone(), dest.clone(), val(lit(1))]);
            old = write.apps([old, reg(PREV_ADDR), reg(PREV_DATA)]);
            spec = write.apps([spec, dest, val(lit(1))]);
            dest = add(q, lit(8));
        }
        let word = if k == ReverseInplace {
            val(lit(0))
        } else {
            result
        };
        actual.extend([
            reg(ADDR),
            reg(DATA),
            write.apps([old, reg(ADDR), reg(DATA), at.clone()]),
        ]);
        expected.extend([
            dest.clone(),
            word.clone(),
            write.apps([spec, dest, word, at]),
        ]);
    }
    let ty = tuple_type(actual.len());
    let rhs = tuple(&expected);
    let goal = eq(ty.clone(), tuple(&actual), rhs.clone());
    book.define(Some(bind(goal, true)), bind(Refl(ty, rhs).expr(), false))
}

pub(super) fn division(book: &mut Book) -> Check<Expr> {
    // divmod 256, by induction on the mathematical representative.
    let t = tuple_type(2);
    let q = Fst(v(0)).expr();
    let r = Snd(v(0)).expr();
    let wrap = compare(r.clone(), lit(255), true);
    let next = tuple(&[
        choose(wrap.clone(), Succ(q.clone()).expr(), q),
        choose(wrap, lit(0), Succ(r).expr()),
    ]);
    book.define(
        None,
        fun(ElimNat(
            fun(t.clone()),
            tuple(&[lit(0), lit(0)]),
            fun(lam(t, next)),
            v(0),
        )
        .expr()),
    )
}
