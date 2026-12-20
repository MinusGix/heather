//! Successful-path SysV register setup. Conditions that branch to cold
//! code are assumed false. SHR 60 and SETB/MOVZX are specialized using
//! the caller's size and non-wrapping premises.
use super::*;

pub(super) fn half(x: Expr) -> Expr {
    let t = tuple_type(2);
    let n = Fst(v(0)).expr();
    let bit = Snd(v(0)).expr();
    let step = tuple(&[add(n, bit.clone()), choose(bit, lit(0), lit(1))]);
    Fst(ElimNat(
        fun(t.clone()),
        tuple(&[lit(0), lit(0)]),
        fun(lam(t, step)),
        x,
    )
    .expr())
    .expr()
}

pub(super) fn instruction(ins: &str, r: &mut File) -> Check<()> {
    let [ax, cx, dx, si, di, r8, r9, _, _, zf, ..] = r.clone();
    match ins {
        "4889d0" => r[AX] = dx,
        "4889f0" => r[AX] = si,
        "4889c8" => r[AX] = cx,
        "4889f1" => r[CX] = si,
        "4889c1" => r[CX] = ax,
        "4889c2" => r[DX] = ax,
        "4889d6" => r[SI] = dx,
        "4889d7" => r[DI] = dx,
        "4889f7" => r[DI] = si,
        "4989d1" => r[R9] = dx,
        "4989f1" => r[R9] = si,
        "4989f8" => r[R8] = di,
        "4989fa" => r[R10] = di,
        "4c89c0" => r[AX] = r8,
        "4885c9" => r[ZF] = compare(cx, lit(0), true),
        "4885d2" => r[ZF] = compare(dx, lit(0), true),
        "4885ff" => r[ZF] = compare(di, lit(0), true),
        "4d85c0" => r[ZF] = compare(r8, lit(0), true),
        "4d85c9" => r[ZF] = compare(r9, lit(0), true),
        "4839ce" => cmp(r, si, cx),
        "31c0" | "48c1e83c" | "0fb6c0" => r[AX] = lit(0),
        "31f6" | "48c1ee3c" | "400f92c6" => r[SI] = lit(0),
        "48c1e93c" => r[CX] = lit(0),
        "48c1ea3c" | "0fb6d2" => r[DX] = lit(0),
        "488d04cd00000000" => r[AX] = product(lit(8), cx),
        "488d04f500000000" => r[AX] = product(lit(8), si),
        "488d0cc500000000" => r[CX] = product(lit(8), ax),
        "488d14c500000000" => r[DX] = product(lit(8), ax),
        "488d14f500000000" => r[DX] = product(lit(8), si),
        "488d14fd00000000" => r[DX] = product(lit(8), di),
        "4c8d04c500000000" => r[R8] = product(lit(8), ax),
        "4c8d0cc500000000" => r[R9] = product(lit(8), ax),
        "488d543af8" => r[DX] = minus(add(di, dx), 8),
        "4c8d0ccf" => r[R9] = indexed(di, cx),
        "48d1e9" => {
            r[CX] = half(cx);
            r[ZF] = compare(r[CX].clone(), lit(0), true);
        }
        "4801ca" => r[DX] = add(cx, dx),
        "4801d0" => r[AX] = add(dx, ax),
        "4801f2" => r[DX] = add(si, dx),
        "4801f8" => r[AX] = add(di, ax),
        "4801f9" => r[CX] = add(di, cx),
        "4801fa" => {
            r[DX] = add(di, dx);
            r[NC] = lit(1); // representable end, live across SETB/MOVZX for JNC
        }
        "4801fe" => r[SI] = add(di, si),
        "4901f8" => r[R8] = add(di, r8),
        "4901f9" => r[R9] = add(di, r9),
        "4c01c0" => r[AX] = add(r8, ax),
        "4c01c8" => r[AX] = add(r9, ax),
        "7434" | "7438" | "743b" | "7449" | "744b" | "744c" | "744f" | "7453" | "7456"
        | "0f848b000000" | "0f848e000000" | "0f848f000000" => r[TAKEN] = zf,
        "741c" | "741e" => r[BE] = zf,
        // Normal-path fallthroughs, trap stubs, SETB followed by MOVZX
        // (or pre-zeroed AX), padding, and RET at the observation point.
        "0f8400000000"
        | "0f8500000000"
        | "0f92c0"
        | "0f92c2"
        | "7318"
        | "759c"
        | "759d"
        | "e900000000"
        | "c3"
        | "90"
        | "0f1f00"
        | "0f1f4000"
        | "0f1f440000"
        | "0f1f8000000000"
        | "0f1f840000000000"
        | "660f1f440000"
        | "660f1f840000000000"
        | "662e0f1f840000000000"
        | "66662e0f1f840000000000" => {}
        _ => return Err(format!("unsupported instruction {ins}")),
    }
    Ok(())
}

pub(super) fn prove(book: &mut Book, k: Kernel, setup: Expr, returns: Expr) -> Check<()> {
    // A single length n supplies both lengths for paired kernels.
    let [p, n, q, a, b] = [v(4), v(3), v(2), v(1), v(0)];
    let mut r: File = std::array::from_fn(|_| lit(0));
    r[DI] = p.clone();
    r[SI] = n.clone();
    r[DX] = a.clone();
    r[CX] = b.clone();
    let mut live = vec![(TAKEN, compare(n.clone(), lit(0), true))];
    let end = indexed(p.clone(), n.clone());
    match k {
        AxpyInplace => {
            r[DI] = a.clone();
            r[SI] = p.clone();
            r[DX] = n.clone();
            r[CX] = q.clone();
            r[R8] = n.clone();
            live.extend([
                (R10, a),
                (R9, p),
                (CX, q),
                (DI, n.clone()),
                (AX, n),
                (DX, lit(0)),
            ]);
        }
        CopySlice | DotProduct | MemcmpU64 => {
            r[DX] = q.clone();
            r[CX] = n.clone();
            live.push((AX, lit(0)));
            if k == DotProduct {
                live.extend([(R8, p), (R9, q), (DI, n), (SI, lit(0))]);
            } else {
                live.extend([(DI, p), (DX, q), (SI, n)]);
            }
        }
        _ => {
            live.push((DI, p.clone()));
            live.push((
                AX,
                match k {
                    Sum => a.clone(),
                    CountZero => lit(0),
                    _ => n.clone(),
                },
            ));
            match k {
                Sum => live.push((SI, n)),
                FindZero => live.push((DX, lit(0))),
                ReverseInplace => live.extend([(DX, minus(end, 8)), (R9, indexed(p, half(n)))]),
                CountZero | ZeroU64 => live.push((DX, end)),
                SquareInplace => live.push((CX, end)),
                ClampInplace => live.extend([(R9, end), (DX, a), (CX, b)]),
                AddInplace | FillU64 => live.extend([(CX, end), (DX, a)]),
                _ => live.extend([(R8, end), (DX, a)]),
            }
        }
    }
    let s = setup.apps([fun(lit(0)), tuple(&r)]);
    let actual = live
        .iter()
        .map(|(j, _)| get(s.clone(), *j))
        .collect::<Vec<_>>();
    let expected = live.into_iter().map(|(_, x)| x).collect::<Vec<_>>();
    let ty = tuple_type(actual.len());
    let goal = eq(ty.clone(), tuple(&actual), tuple(&expected));
    let body = Refl(ty, tuple(&expected)).expr();
    book.define(
        Some((0..5).fold(goal, |t, _| pi(Nat.expr(), t))),
        (0..5).fold(body, |t, _| fun(t)),
    )?;
    // First return path (search hit for find_zero).
    let src = match k {
        CopySlice | DotProduct => SI,
        FindZero => DX,
        _ => AX,
    };
    let out = returns.apps([fun(lit(0)), v(0)]);
    let goal = equal(get(out, AX), get(v(0), src));
    book.define(
        Some(pi(tuple_type(N), goal)),
        lam(tuple_type(N), Refl(Nat.expr(), get(v(0), src)).expr()),
    )?;
    Ok(())
}
