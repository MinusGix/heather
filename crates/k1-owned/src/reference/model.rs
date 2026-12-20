//! Checked flat-loop semantics. A cursor is the remaining list of cells.
//! A store consumes its head and records one cell in the output trace.
use super::templates::encoding;
use super::*;

type Check<T> = Result<T, String>;

struct Book {
    env: Env,
    decls: Vec<Decl>,
}

impl Book {
    fn define(&mut self, ty: Option<Expr>, body: Expr) -> Check<Expr> {
        let ty = match ty {
            Some(t) => t,
            None => self
                .env
                .infer(0, &body, 10_000_000)
                .map_err(|e| format!("infer {}: {e:?}", self.env.len()))?,
        };
        let d = Decl::Def {
            univ_params: 0,
            ty,
            body,
            reducible: true,
        };
        let id = self
            .env
            .add(&d, 10_000_000)
            .map_err(|e| format!("check {}: {e:?}", self.env.len()))?
            .start;
        self.decls.push(d);
        Ok(c(id))
    }
}

fn up(x: &Expr, n: usize) -> Expr {
    heather_k1::Fuel::new(1_000_000).shift(x, n, 0).unwrap()
}
fn rec() -> Expr {
    Const(3, vec![L::zero()]).expr().app(Nat.expr())
}
fn cell(x: Expr, xs: Expr) -> Expr {
    c(2).apps([Nat.expr(), x, xs])
}
fn eq(t: Expr, x: Expr, y: Expr) -> Expr {
    Id(t, x, y).expr()
}
fn state() -> Expr {
    Sigma(Nat.expr(), list()).expr()
}
fn output(n: Expr, xs: Expr) -> Expr {
    Pair(state(), n, xs).expr()
}
fn extend(x: Expr, s: Expr) -> Expr {
    output(Succ(Fst(s.clone()).expr()).expr(), cell(x, Snd(s).expr()))
}

// Execute data opcodes inside K1. The exact encoding rule below restricts
// the domain, so the discriminating nibbles suffice. The arguments are
// opcode high, opcode low, old destination, source. Normalize CMOV ties
// to the equal operand. IMUL and ADD use mathematical representatives.
fn alu() -> Expr {
    let is = |x, n| compare(x, NatLit(n).expr(), true);
    let max = choose(compare(v(0), v(1), false), v(1), v(0));
    let min = choose(compare(v(0), v(1), false), v(0), v(1));
    let cmov = choose(is(v(2), 7), min, max); // 47 A, 42 B or 43 AE
    let op = choose(
        is(v(3), 0),
        add(v(1), v(0)), // 01, 03
        choose(
            is(v(3), 4),
            cmov,
            choose(
                is(v(3), 8),
                v(0), // 89, 8b
                choose(is(v(3), 10), product(v(1), v(0)), Zero.expr()),
            ),
        ),
    ); // af, c7
    fun(fun(fun(fun(op))))
}

// Split out data opcode bytes in execution order. The remaining bytes
// (including ModRM, branch displacements and guards) stay in the key.
// This fixed-layout projection never searches for a matching subsequence.
fn image(text: &[u8], offsets: &[usize]) -> Check<Expr> {
    let mut rest = text.to_vec();
    let mut fields = vec![];
    for &offset in offsets {
        let byte = rest.get_mut(offset).ok_or("short .text")?;
        fields.extend([*byte >> 4, *byte & 15]);
        *byte = 0;
    }
    Ok(fields
        .into_iter()
        .rev()
        .fold(packed(&rest), |xs, n| cons(n.into(), xs)))
}

fn field(mut xs: Expr, index: usize) -> Expr {
    for _ in 0..index {
        xs = rec().apps([
            lam(list(), list()),
            nil(),
            fun(lam(list(), lam(list(), v(1)))),
            xs,
        ]);
    }
    rec().apps([
        lam(list(), Nat.expr()),
        Zero.expr(),
        fun(lam(list(), fun(v(2)))),
        xs,
    ])
}

// Specialize register routing to the exact ModRM/SIB forms. RDI += 8
// (or RAX += 1) and CMP/JNE become one structural cursor step. The
// selected opcodes themselves remain inputs to the K1 interpreter.
fn datapath(alu: Expr, entry: &str, code: &str) -> Check<(Expr, Vec<usize>)> {
    let mut pc = entry.replace(' ', "").len() / 2;
    // Search loops enter at CMP. A taken back edge consumes a cell and
    // increments the relative index. The fallthrough returns offset zero.
    if matches!(
        code,
        "4883c201 4839d0 740f 48833cd700 75f0" | "4883c001 4839c6 740a 488b0cc2 48390cc7 74ed"
    ) {
        let jcc = pc + code.replace(' ', "").len() / 2 - 2;
        // x y tail-result. JE compares words, JNE tests against zero.
        let je = choose(compare(v(2), v(1), true), Succ(v(0)).expr(), Zero.expr());
        let jne = ElimNat(
            fun(Nat.expr()),
            Zero.expr(),
            fun(fun(Succ(v(2)).expr())),
            v(2),
        )
        .expr();
        let branch = choose(compare(field(v(4), 1), NatLit(4).expr(), true), je, jne);
        return Ok((fun(fun(fun(branch))), vec![jcc]));
    }
    if code == "48833f01 4883d000 4883c708 4839fa 75ef" {
        // CMP [rdi],1 sets CF exactly at zero. ADC rax,0 consumes CF.
        let adc = ElimNat(fun(Nat.expr()), Succ(v(0)).expr(), fun(fun(v(2))), v(1)).expr();
        return Ok((fun(fun(choose(field(v(3), 1), adc, v(0)))), vec![pc + 3]));
    }
    let mut offsets = vec![];
    let mut reg = None;
    let mut store = None;
    for ins in code.split_whitespace() {
        // image path x scalar hi
        let mut apply = |a, b| {
            let i = 2 * offsets.len();
            offsets.push(
                pc + if ins.starts_with("480f")
                    || ins.starts_with("490f")
                    || ins.starts_with("4c0f")
                {
                    2
                } else {
                    1
                },
            );
            alu.apps([field(v(4), i), field(v(4), i + 1), a, b])
        };
        match ins {
            "488b0f" | "488b17" | "4c8b07" | "488b0cc2" => reg = Some(apply(Zero.expr(), v(2))),
            "488917" => store = Some(apply(v(2), v(1))),
            "48c70700000000" => store = Some(apply(v(2), Zero.expr())),
            "480117" | "480304f7" => store = Some(apply(v(2), v(1))),
            "480fafca" | "480f42ca" | "4c0f43c2" | "480f47ca" => {
                reg = Some(apply(reg.take().unwrap(), v(1)))
            }
            "4c0f47c1" => reg = Some(apply(reg.take().unwrap(), v(0))),
            "480fafd2" => {
                let x = reg.take().unwrap();
                reg = Some(apply(x.clone(), x));
            }
            "48890cc7" | "48894ff8" | "488957f8" | "4c8947f8" => {
                store = Some(apply(Zero.expr(), reg.take().unwrap()))
            }
            // AXPY: a, x, y. Normalize the product to scalar first.
            "498b34d1" => reg = Some(apply(Zero.expr(), v(1))),
            "490faff2" => reg = Some(apply(v(2), reg.take().unwrap())),
            "480134d1" => store = Some(apply(v(0), reg.take().unwrap())),
            "4883c201" => (),
            // Dot: RSI accumulator, x, y. RDX is the temporary.
            "498b14c0" => reg = Some(apply(Zero.expr(), v(1))),
            "490faf14c1" => reg = Some(apply(reg.take().unwrap(), v(0))),
            "4801d6" => store = Some(apply(v(2), reg.take().unwrap())),
            "4839d1" | "4c39c2" | "4939c8" | "4883c708" | "4883c001" | "4839cf" | "4839c6"
            | "4839d7" | "4c39cf" | "4c39c7" | "4883ee01" | "0f8200000000" | "4885f6"
            | "4839c7" => (),
            x if x.starts_with("75") => (),
            _ => return Err(format!("unsupported instruction {ins}")),
        }
        pc += ins.len() / 2;
    }
    Ok((fun(fun(fun(store.ok_or("missing result")?))), offsets))
}

fn maps(book: &mut Book, k: Kernel, step: Expr) -> Check<()> {
    let len = book.define(
        None,
        lam(
            list(),
            rec().apps([
                lam(list(), Nat.expr()),
                Zero.expr(),
                fun(lam(list(), fun(Succ(v(0)).expr()))),
                v(0),
            ]),
        ),
    )?;
    // lo hi xs head tail recursive-state
    let word = step.apps([v(2), v(5), v(4)]);
    let empty = output(Zero.expr(), nil());
    let arm = fun(lam(list(), lam(state(), extend(word.clone(), v(0)))));
    let run = book.define(
        None,
        fun(fun(lam(
            list(),
            rec().apps([lam(list(), state()), empty.clone(), arm, v(0)]),
        ))),
    )?;
    // For copy, quantify over the original destination too. The cursor
    // traverses src and the length premise transfers its bound to dst.
    let copy = k == Kernel::CopySlice;
    let spec = |xs: Expr, i: u32| match k {
        Kernel::CopySlice => c(4).apps([v(i + 2), xs]),
        Kernel::ZeroU64 | Kernel::SquareInplace => c(4).app(xs),
        Kernel::ClampInplace => c(4).apps([xs, v(i + 1), v(i)]),
        _ => c(4).apps([xs, v(i + 1)]),
    };
    let goal = |xs: Expr, i| {
        eq(
            state(),
            run.apps([v(i + 1), v(i), xs.clone()]),
            output(len.app(xs.clone()), spec(xs, i)),
        )
    };
    // lo hi xs head tail ih. Transport the recursive equality through
    // the simultaneous increment and store, using identity elimination.
    let lhs = run.apps([v(5), v(4), v(1)]);
    let family = lam(
        state(),
        lam(
            eq(state(), up(&lhs, 1), v(0)),
            eq(
                state(),
                extend(up(&word, 2), up(&lhs, 2)),
                extend(up(&word, 2), v(1)),
            ),
        ),
    );
    let lift = J(family, Refl(state(), extend(word, lhs)).expr(), v(0)).expr();
    let arm = fun(lam(list(), lam(goal(v(0), 3), lift)));
    let induction = rec().apps([
        lam(list(), goal(v(0), 2)),
        Refl(state(), empty).expr(),
        arm,
        v(0),
    ]);
    let ty = pi(Nat.expr(), pi(Nat.expr(), pi(list(), goal(v(0), 1))));
    let body = fun(fun(lam(list(), induction)));
    if copy {
        let tail = book.define(None, tail_fn())?;
        paired_bound(book, len, tail)?;
        book.define(Some(pi(list(), ty)), lam(list(), body))?;
    } else {
        book.define(Some(ty), body)?;
    }
    Ok(())
}

fn reverse_sum(book: &mut Book, step: Expr) -> Check<()> {
    // xs seed head tail suffix. The reverse cursor visits the suffix first.
    let arm = fun(lam(list(), fun(step.apps([v(0), v(2), Zero.expr()]))));
    let run = book.define(
        None,
        lam(
            list(),
            fun(rec().apps([lam(list(), Nat.expr()), v(0), arm, v(1)])),
        ),
    )?;
    let value = run.apps([v(1), v(0)]);
    let ty = pi(
        list(),
        pi(Nat.expr(), eq(Nat.expr(), value.clone(), sum(v(1), v(0)))),
    );
    book.define(Some(ty), lam(list(), fun(Refl(Nat.expr(), value).expr())))?;
    Ok(())
}

// Discharge the cursor rule's two numeric side conditions in K1.
// Every supported short Jcc ends the loop block. For the index forms
// one unit addresses eight bytes through SIB scale 8. In the pointer
// forms the immediate itself is a byte displacement.
fn control(book: &mut Book, text: &[u8], entry: &str, code: &str) -> Check<()> {
    let start = entry.replace(' ', "").len() / 2;
    let size = code.replace(' ', "").len() / 2;
    let displacement = text[start + size - 1];
    if displacement < 128 || !matches!(text[start + size - 2], 0x74 | 0x75) {
        return Err("expected backward short conditional branch".into());
    }
    let lit = |n| NatLit(n).expr();
    let check = |book: &mut Book, x, n| {
        book.define(Some(equal(x, lit(n))), Refl(Nat.expr(), lit(n)).expr())
    };
    check(book, add(lit(displacement.into()), lit(size as u64)), 256)?;
    let mut pc = start;
    for ins in code.split_whitespace() {
        let scale = match ins {
            "4883ee01" | "4883c001" | "4883c201" => Some(8),
            "4883c708" => Some(1),
            _ => None,
        };
        if let Some(scale) = scale {
            check(book, product(lit(scale), lit(text[pc + 3].into())), 8)?;
            return Ok(());
        }
        pc += ins.len() / 2;
    }
    Err("missing cursor advance".into())
}

// Pack eight bytes per Nat and include the exact length to distinguish
// zero padding. The checked instruction rule requires a path from the
// actual ELF text to this encoding, not a digest supplied by the caller.
fn packed(bytes: &[u8]) -> Expr {
    let words = bytes
        .chunks(8)
        .map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(word)
        })
        .collect::<Vec<_>>();
    cons(bytes.len() as u64, input(&words))
}

pub(super) fn prove(k: Kernel, source: &[u8], text: &[u8]) -> Check<(Vec<u8>, Option<usize>)> {
    let Some((entry, code, exit)) = encoding(k) else {
        return Ok((source.to_vec(), None));
    };
    let hex = [entry, code, exit].concat().replace(' ', "");
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect::<Vec<_>>();
    let mut book = Book {
        env: wire::replay(source, wire::Limits::default()).map_err(|e| format!("{e:?}"))?,
        decls: wire::decode(source).map_err(|e| format!("{e:?}"))?,
    };
    let alu = book.define(None, alu())?;
    let (op, offsets) = datapath(alu, entry, code)?;
    let expected = image(&bytes, &offsets)?;
    let decode = book.define(None, lam(list(), lam(eq(list(), v(0), expected), op)))?;
    let actual = book.define(None, image(text, &offsets)?)?;
    let step = book
        .define(
            None,
            decode.apps([actual.clone(), Refl(list(), actual).expr()]),
        )
        .map_err(|e| format!("{}: unsupported .text encoding ({e})", k.name()))?;
    control(&mut book, text, entry, code)?;
    match k {
        Kernel::Sum => reverse_sum(&mut book, step)?,
        Kernel::DotProduct => dot(&mut book, step)?,
        Kernel::AxpyInplace | Kernel::MemcmpU64 | Kernel::FindZero => scan(&mut book, k, step)?,
        Kernel::CountZero => count(&mut book, step)?,
        _ => maps(&mut book, k, step)?,
    }
    let wire = wire::encode(&book.decls).map_err(|e| format!("{e:?}"))?;
    Ok((wire, Some(book.env.len() - 1)))
}

fn equal(x: Expr, y: Expr) -> Expr {
    eq(Nat.expr(), x, y)
}

fn succ_cong(x: Expr, path: Expr) -> Expr {
    let sx = Succ(x.clone()).expr();
    let family = fun(lam(
        equal(up(&x, 1), v(0)),
        equal(up(&sx, 2), Succ(v(1)).expr()),
    ));
    J(family, Refl(Nat.expr(), sx).expr(), path).expr()
}

fn trans(x: Expr, y: Expr, xy: Expr, yz: Expr) -> Expr {
    let family = fun(lam(equal(up(&y, 1), v(0)), equal(up(&x, 2), v(1))));
    J(family, xy, yz).expr()
}

fn left_unit(book: &mut Book) -> Check<Expr> {
    let unit = |x: Expr| equal(add(Zero.expr(), x.clone()), x);
    book.define(
        Some(pi(Nat.expr(), unit(v(0)))),
        fun(ElimNat(
            fun(unit(v(0))),
            Refl(Nat.expr(), Zero.expr()).expr(),
            fun(lam(unit(v(0)), succ_cong(add(Zero.expr(), v(1)), v(0)))),
            v(0),
        )
        .expr()),
    )
}

fn dot(book: &mut Book, step: Expr) -> Check<()> {
    // Associativity by induction on z, the recursive operand of add.
    let assoc_goal = |i| {
        equal(
            add(add(v(i + 2), v(i + 1)), v(i)),
            add(v(i + 2), add(v(i + 1), v(i))),
        )
    };
    let motive = fun(equal(
        add(add(v(3), v(2)), v(0)),
        add(v(3), add(v(2), v(0))),
    ));
    let prev = add(add(v(3), v(2)), v(0));
    let arm = fun(lam(
        equal(prev.clone(), add(v(3), add(v(2), v(0)))),
        succ_cong(up(&prev, 1), v(0)),
    ));
    let induction = ElimNat(motive, Refl(Nat.expr(), add(v(2), v(1))).expr(), arm, v(0)).expr();
    let assoc = book.define(
        Some(pi(
            Nat.expr(),
            pi(Nat.expr(), pi(Nat.expr(), assoc_goal(0))),
        )),
        fun(fun(fun(induction))),
    )?;
    let left = left_unit(book)?;

    // Forward machine: xs -> ys -> RSI -> final RSI. The empty rhs
    // projections totalize the model outside the equal-length contract.
    let head = book.define(
        None,
        lam(
            list(),
            rec().apps([
                lam(list(), Nat.expr()),
                Zero.expr(),
                fun(lam(list(), fun(v(2)))),
                v(0),
            ]),
        ),
    )?;
    let tail = book.define(None, tail_fn())?;
    paired_bound(book, c(5), tail.clone())?;
    let ty = pi(list(), pi(Nat.expr(), Nat.expr()));
    // xs x xt ih ys acc
    let next = step.apps([v(0), v(4), head.app(v(1))]);
    let arm = fun(lam(
        list(),
        lam(
            ty.clone(),
            lam(list(), fun(v(2).apps([tail.app(v(1)), next]))),
        ),
    ));
    let run = book.define(
        None,
        lam(
            list(),
            rec().apps([lam(list(), ty), lam(list(), fun(v(0))), arm, v(0)]),
        ),
    )?;

    // Generalized invariant for all initial accumulators.
    let goal = |xs: Expr| {
        pi(
            list(),
            pi(
                Nat.expr(),
                equal(
                    run.apps([up(&xs, 2), v(1), v(0)]),
                    add(v(0), c(4).apps([up(&xs, 2), v(1)])),
                ),
            ),
        )
    };
    let term = product(v(4), head.app(v(1)));
    let acc = add(v(0), term.clone());
    let rest = c(4).apps([v(3), tail.app(v(1))]);
    let ih = v(2).apps([tail.app(v(1)), acc.clone()]);
    let path = trans(
        run.apps([v(3), tail.app(v(1)), acc.clone()]),
        add(acc, rest.clone()),
        ih,
        assoc.apps([v(0), term, rest]),
    );
    let arm = fun(lam(list(), lam(goal(v(0)), lam(list(), fun(path)))));
    let base = lam(list(), fun(Refl(Nat.expr(), v(0)).expr()));
    let invariant = book.define(
        Some(pi(list(), goal(v(0)))),
        lam(
            list(),
            rec().apps([lam(list(), goal(v(0))), base, arm, v(0)]),
        ),
    )?;
    let lhs = run.apps([v(1), v(0), Zero.expr()]);
    let rhs = c(4).apps([v(1), v(0)]);
    let path = trans(
        lhs.clone(),
        add(Zero.expr(), rhs.clone()),
        invariant.apps([v(1), v(0), Zero.expr()]),
        left.app(rhs.clone()),
    );
    book.define(
        Some(pi(list(), pi(list(), equal(lhs, rhs)))),
        lam(list(), lam(list(), path)),
    )?;
    Ok(())
}

// The second cursor has a cell whenever the driving list is a cons.
// Given len ys = succ n, peeling preserves the length invariant. This
// lemma also applies to copy with src driving and dst as second cursor.
fn paired_bound(book: &mut Book, len: Expr, tail: Expr) -> Check<()> {
    let pred = |n| ElimNat(fun(Nat.expr()), Zero.expr(), fun(fun(v(1))), n).expr();
    let goal = |ys: Expr| equal(len.app(tail.app(ys.clone())), pred(len.app(ys)));
    let arm = fun(lam(
        list(),
        lam(goal(v(0)), Refl(Nat.expr(), len.app(v(1))).expr()),
    ));
    let peel = book.define(
        Some(pi(list(), goal(v(0)))),
        lam(
            list(),
            rec().apps([
                lam(list(), goal(v(0))),
                Refl(Nat.expr(), Zero.expr()).expr(),
                arm,
                v(0),
            ]),
        ),
    )?;
    // ys n p : len ys = succ n. Transport peel ys along p.
    let premise = equal(len.app(v(1)), Succ(v(0)).expr());
    let ty = pi(
        list(),
        pi(
            Nat.expr(),
            pi(premise.clone(), equal(len.app(tail.app(v(2))), v(1))),
        ),
    );
    let family = fun(lam(
        equal(len.app(v(3)), v(0)),
        equal(len.app(tail.app(v(4))), pred(v(1))),
    ));
    book.define(
        Some(ty),
        lam(
            list(),
            fun(lam(premise, J(family, peel.app(v(2)), v(0)).expr())),
        ),
    )?;
    Ok(())
}

fn tail_fn() -> Expr {
    lam(
        list(),
        rec().apps([
            lam(list(), list()),
            nil(),
            fun(lam(list(), lam(list(), v(1)))),
            v(0),
        ]),
    )
}

// Search returns the number of successful back edges. AXPY returns the
// destination length (unchanged RAX) together with the full store trace.
fn scan(book: &mut Book, k: Kernel, step: Expr) -> Check<()> {
    if k == Kernel::FindZero {
        let arm = fun(lam(list(), fun(step.apps([v(2), Zero.expr(), v(0)]))));
        let run = book.define(
            None,
            lam(
                list(),
                rec().apps([lam(list(), Nat.expr()), Zero.expr(), arm, v(0)]),
            ),
        )?;
        let ty = pi(list(), equal(run.app(v(0)), c(4).app(v(0))));
        book.define(
            Some(ty),
            lam(list(), Refl(Nat.expr(), run.app(v(0))).expr()),
        )?;
        return Ok(());
    }
    let axpy = k == Kernel::AxpyInplace;
    let head = book.define(
        None,
        lam(
            list(),
            rec().apps([
                lam(list(), Nat.expr()),
                Zero.expr(),
                fun(lam(list(), fun(v(2)))),
                v(0),
            ]),
        ),
    )?;
    let tail = book.define(None, tail_fn())?;
    paired_bound(book, c(5), tail.clone())?;
    let (result, base) = if axpy {
        (list(), nil())
    } else {
        (Nat.expr(), Zero.expr())
    };
    let ty = pi(list(), result);
    // a xs x xt ih ys
    let rest = v(1).app(tail.app(v(0)));
    let y = head.app(v(0));
    let body = if axpy {
        cell(step.apps([v(5), v(3), y]), rest)
    } else {
        step.apps([v(3), y, rest])
    };
    let arm = fun(lam(list(), lam(ty.clone(), lam(list(), body))));
    let run = book.define(
        None,
        fun(lam(
            list(),
            rec().apps([lam(list(), ty), lam(list(), base), arm, v(0)]),
        )),
    )?;
    let trace = run.apps([v(2), v(1), v(0)]);
    let (t, lhs, rhs) = if axpy {
        let n = c(5).app(v(0));
        (
            state(),
            output(n.clone(), trace),
            output(n, c(4).apps([v(2), v(1), v(0)])),
        )
    } else {
        (Nat.expr(), trace, c(4).apps([v(1), v(0)]))
    };
    let ty = pi(
        Nat.expr(),
        pi(list(), pi(list(), eq(t.clone(), lhs.clone(), rhs))),
    );
    book.define(Some(ty), fun(lam(list(), lam(list(), Refl(t, lhs).expr()))))?;
    Ok(())
}

fn count(book: &mut Book, step: Expr) -> Check<()> {
    // add (succ a) n = succ (add a n)
    let commute = |a: Expr, n: Expr| {
        equal(
            add(Succ(a.clone()).expr(), n.clone()),
            Succ(add(a, n)).expr(),
        )
    };
    let arm = fun(lam(
        commute(v(2), v(0)),
        succ_cong(add(Succ(v(3)).expr(), v(1)), v(0)),
    ));
    let induction = ElimNat(
        fun(commute(v(2), v(0))),
        Refl(Nat.expr(), Succ(v(1)).expr()).expr(),
        arm,
        v(0),
    )
    .expr();
    let shift = book.define(
        Some(pi(Nat.expr(), pi(Nat.expr(), commute(v(1), v(0))))),
        fun(fun(induction)),
    )?;
    // xs head tail ih acc
    let ty = pi(Nat.expr(), Nat.expr());
    let arm = fun(lam(
        list(),
        lam(ty.clone(), fun(v(1).app(step.apps([v(3), v(0)])))),
    ));
    let run = book.define(
        None,
        lam(list(), rec().apps([lam(list(), ty), fun(v(0)), arm, v(0)])),
    )?;
    let goal = |xs: Expr| {
        pi(
            Nat.expr(),
            equal(
                run.apps([up(&xs, 1), v(0)]),
                add(v(0), c(4).app(up(&xs, 1))),
            ),
        )
    };
    let a = Succ(v(0)).expr();
    let zero = trans(
        run.apps([v(2), a.clone()]),
        add(a.clone(), c(4).app(v(2))),
        v(1).app(a),
        shift.apps([v(0), c(4).app(v(2))]),
    );
    let case = |x| {
        equal(
            run.apps([cell(x, v(3)), v(1)]),
            add(v(1), c(4).app(cell(v(0), v(3)))),
        )
    };
    let branch = fun(lam(case(v(0)), v(3).app(v(2))));
    let path = ElimNat(fun(case(v(0))), zero, branch, v(3)).expr();
    let arm = fun(lam(list(), lam(goal(v(0)), fun(path))));
    let base = fun(Refl(Nat.expr(), v(0)).expr());
    let invariant = book.define(
        Some(pi(list(), goal(v(0)))),
        lam(
            list(),
            rec().apps([lam(list(), goal(v(0))), base, arm, v(0)]),
        ),
    )?;
    let left = left_unit(book)?;
    let lhs = run.apps([v(0), Zero.expr()]);
    let rhs = c(4).app(v(0));
    let path = trans(
        lhs.clone(),
        add(Zero.expr(), rhs.clone()),
        invariant.apps([v(0), Zero.expr()]),
        left.app(rhs.clone()),
    );
    book.define(Some(pi(list(), equal(lhs, rhs))), lam(list(), path))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoding_rule_rejects_modified_opcodes_and_control_flow() {
        let (_, _, source) = source(Kernel::FillU64);
        let (_, cert) = Kernel::FillU64.compile().unwrap();
        for i in [0, 0x31, 0x32, 0x3b, 0x3c] {
            let mut bytes = cert.text.clone();
            bytes[i] ^= 1;
            let err = prove(Kernel::FillU64, &source, &bytes).unwrap_err();
            assert!(err.contains("unsupported .text"), "{err}");
        }
        // A valid ADD loop must not instantiate the MOV rule, even
        // though these exports share the same size and ABI.
        let (_, other) = Kernel::AddInplace.compile().unwrap();
        assert!(prove(Kernel::FillU64, &source, &other.text).is_err());
    }
}
