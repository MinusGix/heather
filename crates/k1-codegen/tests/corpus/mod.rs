//! Closed K1 mirrors of the corpus algorithms. Keep the fixtures independent
//! of the surface elaborator and compare against separately computed answers.
use super::*;

// Each closed claim must hold by K1 conversion. Erasure of all the evidence
// must leave exactly the same program, including the arena allocation sites.
fn certified(env: &Env, result: Expr, claims: Vec<(Expr, Expr, Expr)>, expected: &str) {
    let bare = erase(env, &result).unwrap().c99();
    let mut checked = result;
    for (ty, lhs, rhs) in claims {
        let path = Id(ty.clone(), lhs.clone(), rhs).expr();
        checked = lam(path, checked).app(Refl(ty, lhs).expr());
    }
    assert_eq!(bare, erase(env, &checked).unwrap().c99());
    oracle(env, checked, expected);
}

fn child(indices: Vec<Expr>) -> heather_k1::FieldDecl {
    Rec {
        member: 0,
        tele: vec![],
        indices,
    }
}

#[test]
fn isort() {
    let env = &mut block(generic(), vec![vec![], vec![Plain(v(0)), child(vec![])]]);
    // Compare x <= y by testing whether truncated subtraction is zero.
    let sub = define(env, fun(fun(iter(v(1), iter(n(0), v(1), v(0)), v(0)))));
    let diff = |x, y| sub.apps([x, y]);
    // insert x (h :: t) = if x <= h then x :: h :: t else h :: ih
    let place = ElimNat(
        fun(list()),
        cons(v(4), cons(v(2), v(1))),
        fun(lam(list(), cons(v(4), v(2)))),
        diff(v(4), v(2)),
    )
    .expr();
    let insert = define(
        env,
        fun(lam(list(), fold(list(), cons(v(1), nil()), place, v(0)))),
    );
    let sort = define(
        env,
        lam(list(), fold(list(), nil(), insert.apps([v(2), v(0)]), v(0))),
    );
    // Count occurrences of a key using both directions of comparison.
    let bump = iter(
        iter(succ(v(0)), v(2), diff(v(2), v(4))),
        v(2),
        diff(v(4), v(2)),
    );
    let count = define(env, fun(lam(list(), fold(Nat.expr(), n(0), bump, v(0)))));
    let literal = |xs: &[u64]| xs.iter().rev().fold(nil(), |t, &h| cons(n(h), t));
    for input in [&[][..], &[3, 0, 2, 3, 1], &[4, 3, 2, 1, 0, 0]] {
        let xs = literal(input);
        let result = sort.app(xs.clone());
        let mut sorted = input.to_vec();
        sorted.sort_unstable();
        let expected = sorted
            .iter()
            .rev()
            .fold("2[]".to_string(), |t, h| format!("3[{h},{t}]"));
        let mut claims = vec![(list(), result.clone(), literal(&sorted))];
        // The equality above connects the concrete adjacent-order checks
        // to the actual output. Check multiplicities on the computed list.
        for pair in sorted.windows(2) {
            claims.push((Nat.expr(), diff(n(pair[0]), n(pair[1])), n(0)));
        }
        for key in 0..=4 {
            claims.push((
                Nat.expr(),
                count.apps([n(key), result.clone()]),
                count.apps([n(key), xs.clone()]),
            ));
        }
        certified(env, result, claims, &expected);
    }
}

fn bit(x: u64) -> Expr {
    c(1 + (x & 1) as u32)
}
fn bv(k: Expr) -> Expr {
    c(4).app(k)
}
fn column(k: Expr, a: Expr, t: Expr) -> Expr {
    c(6).apps([k, a, t])
}
fn bits(width: u64, x: u64) -> Expr {
    if width == 0 {
        c(5)
    } else {
        column(n(width - 1), bit(x), bits(width - 1, x >> 1))
    }
}
fn choose(x: Expr, f: Expr, t: Expr) -> Expr {
    rec(3).apps([lam(c(0), c(0)), f, t, x])
}
fn bool_fn(body: Expr) -> Expr {
    lam(c(0), body)
}
fn arrow(x: Expr, y: Expr) -> Expr {
    Pi(x, y).expr()
}
fn output(k: Expr) -> Expr {
    Sigma(bv(k), c(0)).expr()
}

#[test]
fn ripple() {
    let env = &mut block(vec![], vec![vec![], vec![]]);
    env.add(
        &Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![Nat.expr()],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl {
                        fields: vec![],
                        result_indices: vec![n(0)],
                    },
                    CtorDecl {
                        fields: vec![Plain(Nat.expr()), Plain(c(0)), child(vec![v(1)])],
                        result_indices: vec![succ(v(2))],
                    },
                ],
            }],
        }),
        FUEL,
    )
    .unwrap();
    let inv = |x| choose(x, bit(1), bit(0));
    let xor = define(env, bool_fn(bool_fn(choose(v(1), v(0), inv(v(0))))));
    let parity = xor.apps([v(2), v(1)]);
    let ternary = |body| bool_fn(bool_fn(bool_fn(body)));
    let digit = define(env, ternary(xor.apps([parity.clone(), v(0)])));
    // For equal bits carry is a and borrow propagates. For different
    // bits carry propagates and borrow is b.
    let carry = define(env, ternary(choose(parity.clone(), v(2), v(0))));
    let borrow = define(env, ternary(choose(parity, v(0), v(1))));
    // Fold the second indexed vector to a bit lookup. This avoids partial
    // head/tail eliminations at width zero.
    let lookup = arrow(Nat.expr(), c(0));
    let get = define(
        env,
        fun(lam(
            bv(v(0)),
            rec(7).apps([
                fun(lam(bv(v(0)), lookup.clone())),
                fun(bit(0)),
                fun(bool_fn(lam(
                    bv(v(1)),
                    lam(
                        lookup.clone(),
                        fun(ElimNat(fun(c(0)), v(3), fun(bool_fn(v(3).app(v(1)))), v(0)).expr()),
                    ),
                ))),
                v(1),
                v(0),
            ]),
        )),
    );
    let flag_ty = arrow(c(0), arrow(c(0), arrow(c(0), c(0))));
    let motive = |k| arrow(lookup.clone(), arrow(c(0), output(k)));
    // flag, width, x, k, a, rest, ih, y, incoming
    let args = [v(4), v(1).app(n(0)), v(0)];
    let next = v(2).apps([fun(v(2).app(succ(v(0)))), v(8).apps(args)]);
    // Bind the recursive result once to extract both vector and final flag.
    let out = lam(
        output(v(5)),
        Pair(
            output(succ(v(6))),
            column(
                v(6),
                digit.apps([v(5), v(2).app(n(0)), v(1)]),
                Fst(v(0)).expr(),
            ),
            Snd(v(0)).expr(),
        )
        .expr(),
    )
    .app(next);
    let step = fun(bool_fn(lam(
        bv(v(1)),
        lam(motive(v(4)), lam(lookup.clone(), bool_fn(out))),
    )));
    let ripple = define(
        env,
        lam(
            flag_ty,
            fun(lam(
                bv(v(0)),
                rec(7).apps([
                    fun(lam(bv(v(0)), motive(v(3)))),
                    lam(lookup, bool_fn(Pair(output(n(0)), c(5), v(0)).expr())),
                    step,
                    v(1),
                    v(0),
                ]),
            )),
        ),
    );
    for (width, x, y, incoming) in [
        (0, 0u64, 0, 1),
        (4, 7, 6, 0),
        (4, 15, 0, 1),
        (8, 0, 1, 0),
        (8, 173, 91, 1),
    ] {
        let limit = 1u64 << width;
        for (flag, total) in [
            (&carry, x + y + incoming),
            (&borrow, x.wrapping_sub(y + incoming)),
        ] {
            let result = ripple.apps([
                flag.clone(),
                n(width),
                bits(width, x),
                get.apps([n(width), bits(width, y)]),
                bit(incoming),
            ]);
            let outgoing = u64::from(total >= limit);
            let answer = Pair(output(n(width)), bits(width, total), bit(outgoing)).expr();
            let expected = kernel(env, &answer);
            certified(
                env,
                result.clone(),
                vec![(output(n(width)), result, answer)],
                &expected,
            );
        }
    }
}
