//! Byte-offset fetch and single-instruction execution on the pinned image.
//! The two PCs immediately beyond the image denote RET and the cold section.
use super::*;
mod sum;
mod counter;
mod loops;

fn payload() -> Expr {
    Sigma(tuple_type(N), mem()).expr()
}
fn cpu() -> Expr {
    Sigma(Nat.expr(), payload()).expr()
}
fn state(pc: Expr, r: Expr, m: Expr) -> Expr {
    Pair(cpu(), pc, Pair(payload(), r, m).expr()).expr()
}
fn handler() -> Expr {
    pi(tuple_type(N), pi(mem(), cpu()))
}

// Displacements are relative to the instruction end. Only the near JMP
// relocation to .text.unlikely occurs in these objects. Relocated cold
// conditional edges are excluded under the successful-call hypotheses.
fn branch(ins: &str) -> Option<(u8, i32)> {
    let opcode = u8::from_str_radix(&ins[..2], 16).unwrap();
    match opcode {
        0x73..=0x75 | 0xeb => Some((
            opcode,
            i32::from(u8::from_str_radix(&ins[2..], 16).unwrap() as i8),
        )),
        0xe9 if ins != "e900000000" => Some((
            opcode,
            u32::from_str_radix(&ins[2..], 16).unwrap().swap_bytes() as i32,
        )),
        0x0f if ins.starts_with("0f84") && ins != "0f8400000000" => Some((
            0x74,
            u32::from_str_radix(&ins[4..], 16).unwrap().swap_bytes() as i32,
        )),
        _ => None,
    }
}

fn successor(ins: &str, end: usize, pc: Expr, offset: Option<usize>) -> Check<Expr> {
    let len = ins.len() / 2;
    let at = |n: usize| lit(n as u64);
    let fall = offset.map_or_else(|| add(pc, at(len)), |i| at(i + len));
    if ins == "c3" {
        return Ok(at(end));
    }
    if ins == "e900000000" {
        return Ok(at(end + 1));
    }
    let Some((op, disp)) = branch(ins) else {
        return Ok(fall);
    };
    let target = if let Some(i) = offset {
        let t = (i + len)
            .checked_add_signed(disp as isize)
            .ok_or("negative RIP")?;
        if t >= end {
            return Err("branch outside hot text".into());
        }
        at(t)
    } else if disp < 0 {
        // Iterate predecessor without unrolling a signed displacement
        // into Rust syntax (rel32 can encode very large magnitudes).
        ElimNat(
            fun(Nat.expr()),
            fall.clone(),
            fun(fun(minus(v(0), 1))),
            lit(disp.unsigned_abs().into()),
        )
        .expr()
    } else {
        add(fall.clone(), at(disp as usize))
    };
    let zf = get(v(1), ZF);
    Ok(match op {
        0x74 => choose(zf, target, fall),
        0x75 => choose(zf, fall, target),
        0x73 => choose(get(v(1), NC), target, fall),
        0xeb | 0xe9 => target,
        _ => unreachable!(),
    })
}

fn reader() -> Expr {
    pi(mem(), mem())
}
fn writer() -> Expr {
    pi(mem(), pi(Nat.expr(), pi(Nat.expr(), mem())))
}
pub(super) fn abstract_memory(body: Expr) -> Expr {
    lam(reader(), lam(writer(), body))
}
fn stores(ins: &str) -> bool {
    matches!(ins,
        "488917" | "48c70700000000" | "48890cc7" | "48894ff8" | "488957f8" | "4c8947f8"
        | "48894a08" | "480117" | "480134d1")
}
fn instruction(book: &mut Book, ins: &str) -> Check<Expr> {
    let (read, write) = (v(4), v(3));
    // next_pc regs memory
    let next = match branch(ins) {
        Some((0xeb | 0xe9, _)) => v(1), // direct JMP preserves the file
        _ => book.define(None, fused(ins)?)?.apps([read.app(v(0)), v(1)]),
    };
    let out = if stores(ins) {
        write.apps([v(0), get(next.clone(), ADDR), get(next.clone(), DATA)])
    } else {
        v(0)
    };
    book.define(
        None,
        abstract_memory(fun(lam(tuple_type(N), lam(mem(), state(v(2), next, out))))),
    )
}

pub(super) fn prove(
    book: &mut Book,
    k: Kernel,
    image: Expr,
    blocks: [&str; 3],
    read: Expr,
    write: Expr,
    snapshot: Option<Snapshot>,
) -> Check<Expr> {
    let code = blocks
        .into_iter()
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>();
    let end = code.iter().map(|s| s.len() / 2).sum::<usize>();
    let mut pc = 0;
    let starts = code
        .iter()
        .map(|ins| {
            let here = pc;
            pc += ins.len() / 2;
            here
        })
        .collect::<Vec<_>>();
    for (&ins, &offset) in code.iter().zip(&starts) {
        if let Some((_, d)) = branch(ins) {
            let dest = (offset + ins.len() / 2).checked_add_signed(d as isize);
            if !dest.is_some_and(|i| starts.contains(&i)) {
                return Err(format!("branch at {offset} misses instruction boundary"));
            }
        }
    }
    let mut forms = code.clone();
    forms.sort_unstable();
    forms.dedup();
    let mut ops = std::collections::BTreeMap::new();
    for &ins in &forms {
        ops.insert(ins, instruction(book, ins)?);
    }
    // Fetch is indexed by bytes. The same high/low-nibble stream used
    // by the checked prefix parser is the sole source of instruction bits.
    let tail = book.define(None, tail_fn())?;
    let skip = fun(lam(list(), tail.app(tail.app(v(0)))));
    let suffix = book.define(None, fun(ElimNat(fun(list()), image, skip, v(0)).expr()))?;
    let tree = decision(book, &forms, &handler(), &|_, ins| {
        let pc = successor(ins, end, v(2), None)?;
        Ok(lam(
            tuple_type(N),
            lam(mem(), ops[ins].apps([read.clone(), write.clone(), pc, v(1), v(0)])),
        ))
    })?;
    let decode = book.define(None, lam(list(), fun(tree)))?;
    let stopped = lam(tuple_type(N), lam(mem(), state(v(2), v(1), v(0))));
    let stop = compare(lit(end as u64), v(0), false);
    let raw = decode.apps([suffix.app(v(0)), v(0)]);
    let fetch = book.define(
        None,
        fun(ElimNat(
            fun(handler()),
            raw,
            fun(lam(handler(), up(&stopped, 2))),
            stop,
        )
        .expr()),
    )?;
    let pc = Fst(v(0)).expr();
    let pair = Snd(v(0)).expr();
    let next = v(1).apps([pc.clone(), Fst(pair.clone()).expr(), Snd(pair).expr()]);
    let step = book.define(None, lam(pi(Nat.expr(), handler()), lam(cpu(), next)))?;
    // run fuel state, with an absorbing terminal state.
    let runner = pi(cpu(), cpu());
    let arm = fun(lam(
        runner.clone(),
        lam(cpu(), step.apps([fetch.clone(), v(1).app(v(0))])),
    ));
    let run = book.define(
        None,
        fun(ElimNat(fun(runner), lam(cpu(), v(0)), arm, v(0)).expr()),
    )?;
    let mut checks = Vec::new();
    let mut edges = Vec::new();
    let mut schemes = Vec::new();
    for (ins, offset) in code.into_iter().zip(starts) {
        let expected = successor(ins, end, lit(0), Some(offset))?;
        let rhs = lam(
            tuple_type(N),
            lam(mem(), ops[ins].apps([v(3), v(2), expected, v(1), v(0)])),
        );
        let scheme = book.define(None, abstract_memory(rhs))?;
        let rhs = book.define(None, scheme.apps([read.clone(), write.clone()]))?;
        schemes.push(scheme);
        // The counted theorem takes every boundary equality as an
        // argument. Checking Refl against those premises specializes
        // the entire path in one pass, including unreachable padding.
        let refl = Refl(handler(), rhs.clone()).expr();
        let proof = if k == Sum {
            let lhs = fetch.app(lit(offset as u64));
            let p = book.define(Some(eq(handler(), lhs, rhs.clone())), refl)
                .map_err(|e| format!("fetch {offset} ({ins}): {e}"))?;
            checks.push(p.clone());
            p
        } else {
            refl
        };
        edges.push((offset, rhs, proof, ins));
    }
    let halt = state(lit(end as u64), v(1), v(0));
    let goal = eq(cpu(), run.apps([lit(1), halt.clone()]), halt.clone());
    checks.push(book.define(
        Some(pi(tuple_type(N), pi(mem(), goal))),
        lam(tuple_type(N), lam(mem(), Refl(cpu(), halt).expr())),
    )?);
    let advance = advance(book)?;
    if k == Sum {
        checks.push(sum::positive(
            book,
            &edges,
            step.clone(),
            fetch.clone(),
            advance.clone(),
            read.clone(),
        )?);
    } else {
        let start = blocks[0].split_whitespace().count();
        let stop = start + blocks[1].split_whitespace().count();
        let program = loops::Program {
            schemes: &schemes, edges: &edges, start, stop, end, k, read, write,
            advance: advance.clone(),
        };
        checks.push(program.positive(book, step.clone(), fetch.clone(), snapshot)?);
    }
    checks.push(empty_call(book, k, step, end, &edges, advance, fetch)?);
    while checks.len() > 1 {
        checks = checks
            .chunks(2)
            .map(|xs| match xs {
                [a, b] => book.both(a.clone(), b.clone()),
                _ => Ok(xs[0].clone()),
            })
            .collect::<Check<_>>()?;
    }
    Ok(checks.pop().unwrap())
}

// Forward transport through a fetched handler. For an arbitrary predicate
// Q, a proof of Q(fetch(pc) r m) gives Q(h r m). Quantifying over Q lets
// the next instruction extend the trace without reducing earlier steps.
fn predicate() -> Expr {
    pi(cpu(), Sort(L::zero()).expr())
}
fn advance(book: &mut Book) -> Check<Expr> {
    // f pc h path r m Q
    let path = eq(handler(), v(2).app(v(1)), v(0));
    let claim = |h: Expr| v(2).app(h.apps([v(4), v(3)]));
    let family = lam(
        handler(),
        lam(
            eq(handler(), v(7).app(v(6)), v(0)),
            pi(claim(v(8).app(v(7))), up(&claim(v(1)), 1)),
        ),
    );
    let base = lam(v(0).app(v(6).apps([v(5), v(2), v(1)])), v(0));
    let body = J(family, base, v(3)).expr();
    let lemma = fun(lam(
        handler(),
        lam(path, lam(tuple_type(N), lam(mem(), lam(predicate(), body)))),
    ));
    book.define(None, lam(pi(Nat.expr(), handler()), lemma))
}

// m p q a b. Both lengths are zero. Even paired kernels may take
// a distinct return path through a second length test.
fn empty_call(
    book: &mut Book,
    k: Kernel,
    step: Expr,
    end: usize,
    edges: &[(usize, Expr, Expr, &str)],
    advance: Expr,
    fetch: Expr,
) -> Check<Expr> {
    let mut args: File = std::array::from_fn(|_| lit(0));
    args[DI] = v(3);
    args[DX] = v(1);
    args[CX] = v(0);
    let (prefix, suffix) = match k {
        AxpyInplace => {
            args[DI] = v(1);
            args[SI] = v(3);
            args[DX] = lit(0);
            args[CX] = v(2);
            (6, 3)
        }
        DotProduct | CopySlice | MemcmpU64 => {
            args[DX] = v(2);
            args[CX] = lit(0);
            if k == DotProduct { (5, 5) } else { (2, 4) }
        }
        _ => (3, 1),
    };
    let count = (prefix + suffix) as u32;
    let init = state(lit(0), tuple(&args), v(4));
    // P 0 initial -> (forall i s, P i s -> P (i+1) (step s)) -> P fuel final.
    // Quantification over P makes this the induction principle of the
    // exact-length reachability relation.
    let pred = pi(Nat.expr(), predicate());
    let base = v(0).apps([lit(0), up(&init, 1)]);
    let closed = pi(
        Nat.expr(),
        pi(
            cpu(),
            pi(
                v(3).apps([v(1), v(0)]),
                v(4).apps([Succ(v(2)).expr(), step.apps([v(count + 10), v(1)])]),
            ),
        ),
    );
    let bind = |t| lam(mem(), (0..4).fold(t, |t, _| fun(t)));

    let mut regs = tuple(&args);
    let mut proof = v(1);
    let last = edges.len()
        - match k {
            ReverseInplace => 1,
            FindZero => 2,
            _ => 0,
        };
    let path = edges[..prefix].iter().chain(&edges[last - suffix..last]);
    let mut inputs = vec![fetch.clone()];
    let mut premises = Vec::new();
    for (i, (pc, h, p, ins)) in path.enumerate() {
        inputs.push(p.clone());
        premises.push(eq(handler(), v(i as u32).app(lit(*pc as u64)), h.clone()));
        let pos = lit(*pc as u64);

        let lift = advance.apps([
            v(count + 5),
            pos.clone(),
            h.clone(),
            v(count + 4 - i as u32),
            regs.clone(),
            v(4),
        ]);
        let current = state(pos, regs, v(4));
        let next = v(0).apps([lit(i as u64), up(&current, 3), proof]);
        proof = up(&lift, 3).apps([v(2).app(lit(i as u64 + 1)), next]);
        args = transition(ins, args)?;
        regs = tuple(&args);
    }
    let fuel = lit((prefix + suffix) as u64);
    let target = state(lit(end as u64), regs.clone(), v(4));
    let claim = v(2).apps([fuel, up(&target, 3)]);
    let body = lam(pred.clone(), lam(base.clone(), lam(closed.clone(), proof)));
    let ty = pi(pred, pi(base.clone(), pi(closed, claim.clone())));
    let mut ty = pi(mem(), (0..4).fold(ty, |t, _| pi(Nat.expr(), t)));
    let mut body = bind(body);
    for t in premises.into_iter().rev() {
        ty = pi(t.clone(), ty);
        body = lam(t, body);
    }
    let f = pi(Nat.expr(), handler());
    let generic = book.define(Some(pi(f.clone(), ty)), lam(f, body))?;
    let closed = pi(Nat.expr(), pi(cpu(), pi(
        v(3).apps([v(1), v(0)]),
        v(4).apps([Succ(v(2)).expr(), step.apps([fetch, v(1)])]),
    )));
    let target = pi(pi(Nat.expr(), predicate()), pi(base, pi(closed, claim)));
    let target = pi(mem(), (0..4).fold(target, |t, _| pi(Nat.expr(), t)));
    let path = book.define(Some(target), generic.apps(inputs))?;
    let expected = if k == Sum { v(1) } else { lit(0) };
    let goal = equal(get(regs, AX), expected.clone());
    let ax = book.define(
        Some(pi(mem(), (0..4).fold(goal, |t, _| pi(Nat.expr(), t)))),
        bind(Refl(Nat.expr(), expected).expr()),
    )?;
    book.both(path, ax)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn induction_rejects_wrong_stride_and_valid_but_wrong_back_edge() {
        // Bypass the image pin. Both the decoder and the proposed fetch
        // equalities receive the altered program. The second JNE lands
        // exactly on the CMP, skipping the load on the next iteration.
        for (k, from, to) in [
            (FillU64, "4883c708", "4883c001"),
            (CapInplace, "75e9", "75ec"),
        ] {
            let (env, _, prefix) = source(k);
            let mut book = Book { env, decls: wire::decode(&prefix).unwrap() };
            let (read, write) = bytes::memory(&mut book).unwrap();
            let (entry, body, exit) = encoding(k);
            let body = body.replace(from, to);
            let blocks = [entry, &body, exit];
            let raw = blocks.into_iter().flat_map(str::split_whitespace)
                .flat_map(digits).collect::<Vec<_>>();
            let mut image = nil();
            for chunk in raw.rchunks(16) {
                let prefix = chunk.iter().rev().fold(image, |xs, &x| cons(x, xs));
                image = book.define(None, prefix).unwrap();
            }
            let err = prove(&mut book, k, image, blocks, read, write, None).unwrap_err();
            assert!(err.contains("loop:") && err.contains("Mismatch"), "{err}");
        }
    }

    #[test]
    fn control_mutations_change_the_k1_successor() {
        // Distinguish well-formed alternatives without consulting the
        // packed image, the block parser, or the object comparison.
        let (env, _, prefix) = source(FillU64);
        let mut book = Book {
            env,
            decls: wire::decode(&prefix).unwrap(),
        };
        let forms = [
            "75f4",
            "75f0",
            "75ed",
            "74ed",
            "c3",
            "90",
            "ebf4",
            "e9f1ffffff",
        ];
        let (read, write) = bytes::memory(&mut book).unwrap();
        let tree = decision(&mut book, &forms, &handler(), &|book, ins| {
            let op = instruction(book, ins)?.apps([read.clone(),write.clone()]);
            let pc = successor(ins, 61, v(2), None)?;
            Ok(lam(tuple_type(N), lam(mem(), op.apps([pc, v(1), v(0)]))))
        })
        .unwrap();
        let decode = book.define(None, lam(list(), fun(tree))).unwrap();
        let mut check = |ins, pc, zf, expected| {
            let mut regs: File = std::array::from_fn(|_| lit(0));
            regs[ZF] = lit(zf);
            let next = decode.apps([input(&digits(ins)), lit(pc), tuple(&regs), fun(lit(0))]);
            book.define(
                Some(equal(Fst(next).expr(), lit(expected))),
                Refl(Nat.expr(), lit(expected)).expr(),
            )
        };
        check("75f4", 58, 0, 48).unwrap();
        check("75f4", 58, 1, 60).unwrap();
        check("75ed", 58, 0, 41).unwrap();
        check("ebf4", 58, 0, 48).unwrap();
        check("e9f1ffffff", 58, 0, 48).unwrap();
        check("c3", 40, 0, 61).unwrap();
        for (ins, pc, expected) in [("75f0", 58, 48), ("74ed", 58, 41), ("90", 40, 61)] {
            assert!(
                check(ins, pc, 0, expected)
                    .unwrap_err()
                    .contains("Mismatch")
            );
        }
    }
}
