use heather_k1_tactics::*;
use k1::{CtorDecl, Decl, Draft, Error, Expr, FieldDecl, IndBlock, IndDecl, LevelExpr, Node::*};

fn n() -> Expr {
    Nat.expr()
}
fn z() -> Expr {
    Zero.expr()
}
fn s(x: Expr) -> Expr {
    Succ(x).expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn eq(a: Expr, b: Expr) -> Expr {
    Id(n(), a, b).expr()
}
fn add(a: Expr, b: Expr) -> Expr {
    c(0).apps([a, b])
}
fn declare(env: &mut Draft, d: Decl) -> u32 {
    env.add(&d, 1_000_000).unwrap().start
}
fn def(env: &mut Draft, ty: Expr, body: Expr) -> u32 {
    declare(
        env,
        Decl::Def {
            univ_params: 0,
            ty,
            body,
            reducible: true,
        },
    )
}
fn assume(env: &mut Draft, ty: Expr) -> Expr {
    c(declare(env, Decl::Axiom { univ_params: 0, ty }))
}

fn arithmetic() -> Draft {
    let mut env = Draft::default();
    // Recurse on the right. The first two laws compute, the third needs induction.
    let step = lam(n(), lam(n(), s(v(0))));
    let body = ElimNat(lam(n(), n()), v(1), step, v(0)).expr();
    def(&mut env, pi(n(), pi(n(), n())), lam(n(), lam(n(), body)));
    def(
        &mut env,
        pi(n(), eq(add(v(0), z()), v(0))),
        lam(n(), refl(n(), v(0))),
    );
    let rhs = s(add(v(1), v(0)));
    def(
        &mut env,
        pi(n(), pi(n(), eq(add(v(1), s(v(0))), rhs.clone()))),
        lam(n(), lam(n(), refl(n(), rhs))),
    );
    let law = eq(add(z(), v(0)), v(0));
    let ih = cong(n(), n(), lam(n(), s(v(0))), add(z(), v(1)), v(1), v(0)).unwrap();
    let induction = ElimNat(
        lam(n(), law.clone()),
        refl(n(), z()),
        lam(n(), lam(law.clone(), ih)),
        v(0),
    )
    .expr();
    def(&mut env, pi(n(), law), lam(n(), induction));
    env
}

fn rule(head_const: u32, params: Vec<Expr>, lhs: Expr, rhs: Expr, proof: Expr) -> Rule {
    Rule {
        head_const,
        params,
        lhs,
        rhs,
        proof,
    }
}

#[test]
fn transport_both_ways_and_compose() {
    let mut env = arithmetic();
    let a = assume(&mut env, n());
    let b = assume(&mut env, n());
    let p = c(3).app(a.clone());
    let x = add(z(), a.clone());
    let family = lam(n(), eq(x.clone(), v(0)));
    let forward = rewrite_eq(
        n(),
        x.clone(),
        a.clone(),
        p.clone(),
        family.clone(),
        refl(n(), x.clone()),
    )
    .unwrap();
    def(&mut env, eq(x.clone(), a.clone()), forward.clone());
    let back = sym(n(), x.clone(), a.clone(), p).unwrap();
    let reverse = rewrite_eq(n(), a.clone(), x.clone(), back, family, forward.clone()).unwrap();
    def(&mut env, eq(x.clone(), x.clone()), reverse);
    let y = add(b.clone(), x.clone());
    let middle = add(b.clone(), a.clone());
    let left = cong(n(), n(), c(0).app(b), x, a, forward).unwrap();
    let start = add(z(), y.clone());
    let result = trans(
        n(),
        start.clone(),
        y.clone(),
        middle.clone(),
        c(3).app(y),
        left,
    )
    .unwrap();
    def(&mut env, eq(start, middle), result);
}

#[test]
fn indexed_nested_simp() {
    let mut env = arithmetic();
    let a = assume(&mut env, n());
    let b = assume(&mut env, n());
    let mut unrelated = Vec::new();
    for _ in 0..500 {
        let id = def(&mut env, pi(n(), n()), lam(n(), v(0)));
        unrelated.push(rule(
            id,
            vec![n()],
            c(id).app(v(0)),
            v(0),
            lam(n(), refl(n(), v(0))),
        ));
    }
    let mut simp = Simp::new(&env);
    simp.insert(rule(0, vec![n()], add(v(0), z()), v(0), c(1)))
        .unwrap();
    simp.insert(rule(0, vec![n()], add(z(), v(0)), v(0), c(3)))
        .unwrap();
    simp.insert(rule(
        0,
        vec![n(), n()],
        add(v(1), s(v(0))),
        s(add(v(1), v(0))),
        c(2),
    ))
    .unwrap();
    let nested = add(add(a.clone(), z()), add(z(), b.clone()));
    let sum = add(a.clone(), b.clone());
    let goal = eq(nested, sum.clone());
    assert_eq!(simp.simp_eq(&goal, 1), Err(Error::Fuel));
    let baseline = simp.simp_eq(&goal, 2).unwrap();
    let attempts = simp.attempts();
    assert!((1..50).contains(&attempts));
    for r in unrelated {
        simp.insert(r).unwrap();
    }
    let proof = simp.simp_eq(&goal, 2).unwrap();
    assert_eq!(simp.attempts(), attempts);
    assert_eq!(proof, baseline);
    let both = eq(add(a, s(b)), s(add(z(), sum)));
    let proof2 = simp.simp_eq(&both, 2).unwrap();
    def(&mut env, goal, proof);
    def(&mut env, both, proof2);
}

#[test]
fn invalid_rules_goals_and_cycles() {
    let mut env = arithmetic();
    let a = assume(&mut env, n());
    let b = assume(&mut env, n());
    let path = assume(&mut env, eq(a.clone(), b.clone()));
    let mut simp = Simp::new(&env);
    assert!(
        simp.insert(rule(0, vec![n()], add(v(0), z()), z(), c(1)))
            .is_err()
    );
    assert!(
        simp.insert(rule(1, vec![n()], add(v(0), z()), v(0), c(1)))
            .is_err()
    );
    let goal = eq(a.clone(), b.clone());
    assert_eq!(simp.simp_eq(&goal, 10), Err(Error::Mismatch));
    assert!(
        env.check_decl(
            &Decl::Def {
                univ_params: 0,
                ty: goal.clone(),
                body: refl(n(), a.clone()),
                reducible: false
            },
            10000
        )
        .is_err()
    );
    let rev = sym(n(), a.clone(), b.clone(), path.clone()).unwrap();
    simp.insert(rule(4, vec![], a.clone(), b.clone(), path))
        .unwrap();
    simp.insert(rule(5, vec![], b, a, rev)).unwrap();
    assert_eq!(simp.simp_eq(&goal, 1000), Err(Error::Fuel));
}

fn lists() -> Draft {
    let mut env = Draft::default();
    // List Nat, nil, cons, recursor.
    let ctor = |fields| CtorDecl {
        fields,
        result_indices: vec![],
    };
    let tail = FieldDecl::Rec {
        member: 0,
        tele: vec![],
        indices: vec![],
    };
    let list = IndDecl {
        indices: vec![],
        sort: LevelExpr::zero(),
        ctors: vec![ctor(vec![]), ctor(vec![FieldDecl::Plain(n()), tail])],
    };
    declare(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![list],
        }),
    );
    let rec = Const(3, vec![LevelExpr::zero()]).expr();
    let l = || c(0);
    let cons = |x, xs| c(2).apps([x, xs]);
    let step = lam(n(), lam(l(), lam(l(), cons(v(2), v(0)))));
    let append = rec.apps([lam(l(), l()), v(0), step, v(1)]);
    def(&mut env, pi(l(), pi(l(), l())), lam(l(), lam(l(), append)));
    let step = lam(n(), lam(l(), lam(n(), s(v(0)))));
    def(&mut env, pi(l(), n()), rec.apps([lam(l(), n()), z(), step]));
    env
}

#[test]
fn length_of_append_nil() {
    let mut env = lists();
    let l = || c(0);
    let cons = |x, xs| c(2).apps([x, xs]);
    let len = |xs| c(5).app(xs);
    let app = |xs| c(4).apps([c(1), xs]);
    let xs = assume(&mut env, l());
    let a = assume(&mut env, n());
    let mut simp = Simp::new(&env);
    simp.insert(rule(
        4,
        vec![l()],
        app(v(0)),
        v(0),
        lam(l(), refl(l(), v(0))),
    ))
    .unwrap();
    let rhs = s(len(v(0)));
    simp.insert(rule(
        5,
        vec![n(), l()],
        len(cons(v(1), v(0))),
        rhs.clone(),
        lam(n(), lam(l(), refl(n(), rhs))),
    ))
    .unwrap();
    let goal = eq(len(app(cons(a, xs.clone()))), s(len(xs)));
    let proof = simp.simp_eq(&goal, 2).unwrap();
    def(&mut env, goal, proof);
}

#[test]
fn three_bit_truth_table() {
    let mut env = Draft::default();
    let ctor = CtorDecl {
        fields: vec![],
        result_indices: vec![],
    };
    declare(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: LevelExpr::zero(),
                ctors: vec![ctor.clone(), ctor],
            }],
        }),
    );
    let b = || c(0);
    let rec = Const(3, vec![LevelExpr::zero()]).expr();
    def(
        &mut env,
        pi(b(), pi(b(), b())),
        lam(b(), lam(b(), rec.apps([lam(b(), b()), c(1), v(0), v(1)]))),
    );
    let and = |x, y| c(4).apps([x, y]);
    let left = and(and(v(2), v(1)), v(0));
    let right = and(v(2), and(v(1), v(0)));
    let goal = Id(b(), left.clone(), right).expr();
    let ctx = [b(), b(), b()];
    let simp = Simp::in_context(&env, 0, &ctx);
    let vars = [2, 0, 1];
    let proof = simp.finite_cases(&goal, &vars).unwrap();
    fn leaves(tree: &Expr) -> usize {
        if matches!(&**tree, Refl(..)) {
            return 1;
        }
        let (h, args) = tree.spine();
        assert!(matches!(&**h, Const(3, _)));
        leaves(&args[1]) + leaves(&args[2])
    }
    assert_eq!(leaves(&proof), 8);
    let bad = Id(b(), left, and(v(2), v(0))).expr();
    assert_eq!(
        simp.finite_cases(&bad, &vars),
        Err(ProofError::Counterexample(vec![
            (2, c(2)),
            (0, c(2)),
            (1, c(1))
        ]))
    );
    assert_eq!(
        simp.finite_cases(&goal, &[0, 0]),
        Err(ProofError::Duplicate(0))
    );
    def(
        &mut env,
        pi(b(), pi(b(), pi(b(), goal))),
        lam(b(), lam(b(), lam(b(), proof))),
    );
}

fn bounds(env: &mut Draft) -> (Expr, Expr, Expr) {
    let lower = assume(env, pi(n(), pi(n(), Sort(LevelExpr::zero()).expr())));
    let lt = |d, j| lower.apps([d, j]);
    let previous = assume(env, pi(n(), lt(s(v(0)), v(0))));
    let weaken = assume(env, pi(n(), pi(n(), pi(lt(v(1), v(0)), lt(s(v(2)), v(1))))));
    (lower, previous, weaken)
}

#[test]
fn exact_local_register_projection() {
    let mut env = arithmetic();
    let (lower, previous, _) = bounds(&mut env);
    let regs = || pi(n(), n());
    // r, u, d, q : Result(Succ(d), r, u, 0)
    let q = Sigma(
        eq(v(1).app(s(v(0))), z()),
        pi(
            n(),
            pi(
                lower.apps([s(v(2)), v(0)]),
                eq(v(4).app(v(1)), v(5).app(v(1))),
            ),
        ),
    )
    .expr();
    let ctx = [regs(), regs(), n(), q];
    let path = Snd(v(0)).expr().apps([v(1), previous.app(v(1))]);
    let pair = |x, y| add(x, s(y));
    let goal = eq(
        pair(v(2).app(s(v(1))), v(2).app(v(1))),
        pair(z(), v(3).app(v(1))),
    );
    let mut simp = Simp::in_context(&env, 0, &ctx);
    assert!(simp.insert_proof(path.clone()).is_err());
    let wrong = eq(v(2).app(s(v(1))), z());
    assert_eq!(
        simp.rewrite_exact(&wrong, std::slice::from_ref(&path)),
        Err(ProofError::NoMatch {
            step: 0,
            lhs: v(2).app(v(1))
        })
    );
    let proof = simp
        .rewrite_exact(&goal, &[path, Fst(v(0)).expr()])
        .unwrap();
    assert_eq!(simp.simp_eq(&goal, 10), Err(Error::Mismatch));
    let close = |ctor: fn(Expr, Expr) -> k1::Node, e| {
        ctx.iter().rev().fold(e, |b, a| ctor(a.clone(), b).expr())
    };
    def(&mut env, close(Pi, goal), close(Lam, proof));
}

#[test]
fn four_results_and_frame_errors() {
    let mut env = arithmetic();
    let (lower, previous, weaken) = bounds(&mut env);
    let states: Vec<_> = (0..5).map(|_| assume(&mut env, pi(n(), n()))).collect();
    let d = [z(), s(z()), s(s(z())), s(s(s(z())))];
    let below = |i: usize, a: usize, b: usize| {
        pi(
            n(),
            pi(
                lower.apps([d[i].clone(), v(0)]),
                eq(states[a].app(v(1)), states[b].app(v(1))),
            ),
        )
    };
    let result = |i: usize, from: usize| {
        Sigma(
            eq(states[i + 1].app(d[i].clone()), d[i].clone()),
            below(i, i + 1, from),
        )
        .expr()
    };
    let results: Vec<_> = (0..4).map(|i| assume(&mut env, result(i, i))).collect();
    let broken = assume(&mut env, result(1, 0));
    let goal = eq(
        d.iter()
            .map(|j| states[4].app(j.clone()))
            .reduce(add)
            .unwrap(),
        d.iter().cloned().reduce(add).unwrap(),
    );
    let preservation = below(0, 4, 0);
    let mut simp = Simp::new(&env);
    assert!(matches!(
        simp.frame(
            &goal,
            &[results[0].clone(), results[2].clone()],
            &previous,
            &weaken
        ),
        Err(ProofError::Gap { step: 1, .. })
    ));
    assert!(matches!(
        simp.frame(&goal, &[results[0].clone(), broken], &previous, &weaken),
        Err(ProofError::Endpoint { step: 1, .. })
    ));
    let proof = simp.frame(&goal, &results, &previous, &weaken).unwrap();
    let chain = simp
        .frame(&preservation, &results, &previous, &weaken)
        .unwrap();
    let paths: Vec<_> = results.iter().map(|p| Snd(p.clone()).expr()).collect();
    let direct = simp
        .frame(&preservation, &paths, &previous, &weaken)
        .unwrap();
    assert!(matches!(
        simp.frame(&preservation, &paths[1..], &previous, &weaken),
        Err(ProofError::Gap { step: 0, .. })
    ));
    def(&mut env, goal, proof);
    def(&mut env, preservation.clone(), direct);
    def(&mut env, preservation, chain);
}

#[test]
fn expose_both_nat_folds_but_keep_open_tails() {
    let mut env = arithmetic();
    let ctx = [n(), n(), eq(add(z(), v(1)), add(z(), v(0)))];
    let mut simp = Simp::in_context(&env, 0, &ctx);
    simp.insert_proof(v(0)).unwrap();
    let goal = eq(add(z(), s(v(2))), add(z(), s(v(1))));
    assert_eq!(simp.simp_eq(&goal, 1), Err(Error::Mismatch));
    assert_eq!(simp.expose(&goal, &[0], 0), Err(Error::Fuel));
    let proof = simp.expose(&goal, &[0], 1).unwrap();
    let open = eq(add(z(), v(2)), add(z(), v(1)));
    let open_proof = simp.expose(&open, &[0], 1).unwrap();
    for (ty, p) in [(goal, proof), (open, open_proof)] {
        def(
            &mut env,
            pi(n(), pi(n(), pi(ctx[2].clone(), ty))),
            lam(n(), lam(n(), lam(ctx[2].clone(), p))),
        );
    }
}

#[test]
fn expose_nested_list_folds_for_generic_rule_and_local_ih() {
    let mut env = lists();
    let l = || c(0);
    let len = |xs| c(5).app(xs);
    let insert = assume(&mut env, pi(n(), pi(l(), l())));
    let law = assume(
        &mut env,
        pi(
            n(),
            pi(l(), eq(len(insert.apps([v(1), v(0)])), s(len(v(0))))),
        ),
    );
    let rec = Const(3, vec![LevelExpr::zero()]).expr();
    let step = lam(n(), lam(l(), lam(l(), insert.apps([v(2), v(0)]))));
    let sort = c(def(
        &mut env,
        pi(l(), l()),
        rec.apps([lam(l(), l()), c(1), step]),
    ));
    let ctx = [l(), eq(len(sort.app(v(0))), len(v(0)))];
    let xs = c(2).apps([z(), v(1)]);
    let goal = eq(len(sort.app(xs.clone())), len(xs));
    let mut simp = Simp::in_context(&env, 0, &ctx);
    simp.insert_proof(law).unwrap();
    simp.insert_proof(v(0)).unwrap();
    assert_eq!(simp.simp_eq(&goal, 2), Err(Error::Mismatch));
    assert_eq!(simp.expose(&goal, &[5], 2), Err(Error::Mismatch));
    let Const(id, _) = *sort else { unreachable!() };
    let proof = simp.expose(&goal, &[id, 5], 2).unwrap();
    def(
        &mut env,
        pi(l(), pi(ctx[1].clone(), goal)),
        lam(l(), lam(ctx[1].clone(), proof)),
    );
}

#[test]
fn expose_stops_after_one_visible_constructor() {
    let mut env = arithmetic();
    let a = assume(&mut env, n());
    let b = assume(&mut env, n());
    let fold = |x| add(z(), s(x));
    // This rule disappears if exposure also consumes the inner successor.
    let law = assume(&mut env, eq(fold(a.clone()), b.clone()));
    let goal = eq(fold(s(a)), s(b));
    let mut simp = Simp::new(&env);
    simp.insert_proof(law).unwrap();
    let proof = simp.expose(&goal, &[0], 1).unwrap();
    def(&mut env, goal, proof);
    assert_eq!(
        Simp::new(&env).expose(&eq(z(), z()), &[4], 1),
        Err(Error::Expected("reducible definition"))
    );
}

fn close_proof(env: &mut Draft, ctx: &[Expr], goal: Expr, proof: Expr) -> Expr {
    let ty = ctx.iter().rev().fold(goal, |b, a| pi(a.clone(), b));
    let body = ctx.iter().rev().fold(proof, |b, a| lam(a.clone(), b));
    c(def(env, ty, body))
}

#[test]
fn checked_calculation() {
    let mut env = arithmetic();
    let x = v(0);
    let y = add(z(), x.clone());
    let start = add(z(), y.clone());
    let p = c(3).app(y.clone());
    let q = c(3).app(x.clone());
    let ctx = [n()];
    let simp = Simp::in_context(&env, 0, &ctx);
    let steps = [(y.clone(), p.clone()), (x.clone(), q.clone())];
    let path = simp.chain_eq(&start, &steps).unwrap();
    assert_eq!(
        path,
        trans(
            n(),
            start.clone(),
            y.clone(),
            x.clone(),
            p.clone(),
            q.clone()
        )
        .unwrap()
    );
    assert!(matches!(
        simp.chain_eq(&start, &[steps[0].clone(), (y.clone(), p)]),
        Err(ProofError::Gap { step: 1, .. })
    ));
    assert!(matches!(
        simp.chain_eq(&start, &[steps[0].clone(), (y, q)]),
        Err(ProofError::Endpoint { step: 1, .. })
    ));
    let empty = simp.chain_eq(&x, &[]).unwrap();
    assert_eq!(empty, refl(n(), x.clone()));
    close_proof(&mut env, &ctx, eq(start, x.clone()), path);
    close_proof(&mut env, &ctx, eq(x.clone(), x), empty);
}

#[test]
fn sparse_congruence() {
    let mut env = arithmetic();
    let ctx = [pi(n(), pi(n(), pi(n(), n()))), n(), n()];
    let lhs = v(2).apps([add(z(), v(0)), v(1), add(z(), v(1))]);
    let rhs = v(2).apps([v(0), v(1), v(1)]);
    let goal = eq(lhs, rhs.clone());
    let same = eq(rhs.clone(), rhs.clone());
    let simp = Simp::in_context(&env, 0, &ctx);
    let p = c(3).app(v(0));
    let q = c(3).app(v(1));
    assert!(matches!(
        simp.congr_args(&goal, &[p.clone(), p.clone()]),
        Err(ProofError::Gap { step: 2, .. })
    ));
    assert!(simp.congr_args(&goal, &[]).is_err());
    let path = simp.congr_args(&goal, &[p, q]).unwrap();
    let id = simp.congr_args(&same, &[]).unwrap();
    assert_eq!(id, refl(n(), rhs));
    close_proof(&mut env, &ctx, goal, path);
    close_proof(&mut env, &ctx, same, id);
}

// Prove a law by induction on the last argument. The step sees
// parameters, predecessor, then induction hypothesis.
fn induction(env: &mut Draft, params: usize, law: Expr, base: Expr, step: Expr) -> Expr {
    let weaken = |e| k1::Fuel::new(100000).shift(&e, 1, 0).unwrap();
    let proof = ElimNat(
        weaken(lam(n(), law.clone())),
        weaken(base),
        weaken(lam(n(), lam(law.clone(), step))),
        v(0),
    )
    .expr();
    close_proof(env, &vec![n(); params + 1], law, proof)
}

fn mul(x: Expr, y: Expr) -> Expr {
    c(4).apps([x, y])
}

fn semiring(env: &mut Draft) -> NatLemmas {
    let body = ElimNat(
        lam(n(), n()),
        z(),
        lam(n(), lam(n(), add(v(0), v(3)))),
        v(0),
    )
    .expr();
    assert_eq!(def(env, pi(n(), pi(n(), n())), lam(n(), lam(n(), body))), 4);
    let mul_zero = close_proof(env, &[n()], eq(mul(v(0), z()), z()), refl(n(), z()));
    let rhs = add(mul(v(1), v(0)), v(1));
    let mul_succ = close_proof(
        env,
        &[n(), n()],
        eq(mul(v(1), s(v(0))), rhs.clone()),
        refl(n(), rhs),
    );

    let succ_ih = |x, y| cong(n(), n(), lam(n(), s(v(0))), x, y, v(0)).unwrap();
    let succ_add = induction(
        env,
        1,
        eq(add(s(v(1)), v(0)), s(add(v(1), v(0)))),
        refl(n(), s(v(0))),
        succ_ih(add(s(v(2)), v(1)), s(add(v(2), v(1)))),
    );
    let rev = |x, y, p| sym(n(), x, y, p).unwrap();
    let join = |x, y, z, p, q| trans(n(), x, y, z, p, q).unwrap();
    let (a, b) = (v(2), v(1));
    let add_comm = induction(
        env,
        1,
        eq(add(v(1), v(0)), add(v(0), v(1))),
        rev(add(z(), v(0)), v(0), c(3).app(v(0))),
        join(
            s(add(a.clone(), b.clone())),
            s(add(b.clone(), a.clone())),
            add(s(b.clone()), a.clone()),
            succ_ih(add(v(2), v(1)), add(v(1), v(2))),
            rev(
                add(s(v(1)), v(2)),
                s(add(v(1), v(2))),
                succ_add.apps([v(1), v(2)]),
            ),
        ),
    );
    let add_assoc = induction(
        env,
        2,
        eq(add(add(v(2), v(1)), v(0)), add(v(2), add(v(1), v(0)))),
        refl(n(), add(v(1), v(0))),
        succ_ih(add(add(v(3), v(2)), v(1)), add(v(3), add(v(2), v(1)))),
    );
    let zero_mul = induction(env, 0, eq(mul(z(), v(0)), z()), refl(n(), z()), v(0));

    // S(a)*S(b) reduces to S(a)*b + S(a). Swap b and a under S.
    let ab = mul(v(2), v(1));
    let left = add(add(ab.clone(), v(1)), v(2));
    let right = add(add(ab.clone(), v(2)), v(1));
    let swap = join(
        left.clone(),
        add(ab.clone(), add(v(1), v(2))),
        right.clone(),
        add_assoc.apps([ab.clone(), v(1), v(2)]),
        join(
            add(ab.clone(), add(v(1), v(2))),
            add(ab.clone(), add(v(2), v(1))),
            right.clone(),
            cong(
                n(),
                n(),
                c(0).app(ab.clone()),
                add(v(1), v(2)),
                add(v(2), v(1)),
                add_comm.apps([v(1), v(2)]),
            )
            .unwrap(),
            rev(
                right.clone(),
                add(ab.clone(), add(v(2), v(1))),
                add_assoc.apps([ab.clone(), v(2), v(1)]),
            ),
        ),
    );
    let under_add = |x, y, t| cong(n(), n(), lam(n(), add(v(0), t)), x, y, v(0)).unwrap();
    let succ_mul = induction(
        env,
        1,
        eq(mul(s(v(1)), v(0)), add(mul(v(1), v(0)), v(0))),
        refl(n(), z()),
        join(
            add(mul(s(v(2)), v(1)), s(v(2))),
            s(left.clone()),
            s(right.clone()),
            under_add(mul(s(v(2)), v(1)), add(ab.clone(), v(1)), s(v(3))),
            cong(n(), n(), lam(n(), s(v(0))), left, right, swap).unwrap(),
        ),
    );
    let mul_comm = induction(
        env,
        1,
        eq(mul(v(1), v(0)), mul(v(0), v(1))),
        rev(mul(z(), v(0)), z(), zero_mul.app(v(0))),
        join(
            add(ab.clone(), v(2)),
            add(mul(v(1), v(2)), v(2)),
            mul(s(v(1)), v(2)),
            under_add(ab, mul(v(1), v(2)), v(3)),
            rev(
                mul(s(v(1)), v(2)),
                add(mul(v(1), v(2)), v(2)),
                succ_mul.apps([v(1), v(2)]),
            ),
        ),
    );
    let x = mul(v(3), add(v(2), v(1)));
    let y = add(mul(v(3), v(2)), mul(v(3), v(1)));
    let left_distrib = induction(
        env,
        2,
        eq(
            mul(v(2), add(v(1), v(0))),
            add(mul(v(2), v(1)), mul(v(2), v(0))),
        ),
        refl(n(), mul(v(1), v(0))),
        join(
            add(x.clone(), v(3)),
            add(y.clone(), v(3)),
            add(mul(v(3), v(2)), add(mul(v(3), v(1)), v(3))),
            under_add(x, y, v(4)),
            add_assoc.apps([mul(v(3), v(2)), mul(v(3), v(1)), v(3)]),
        ),
    );
    let x = mul(mul(v(3), v(2)), v(1));
    let y = mul(v(3), mul(v(2), v(1)));
    let t = mul(v(3), v(2));
    let end = mul(v(3), add(mul(v(2), v(1)), v(2)));
    let mul_assoc = induction(
        env,
        2,
        eq(mul(mul(v(2), v(1)), v(0)), mul(v(2), mul(v(1), v(0)))),
        refl(n(), z()),
        join(
            add(x.clone(), t.clone()),
            add(y.clone(), t.clone()),
            end.clone(),
            under_add(x, y.clone(), mul(v(4), v(3))),
            rev(
                end,
                add(y, t),
                left_distrib.apps([v(3), mul(v(2), v(1)), v(2)]),
            ),
        ),
    );
    NatLemmas {
        add: 0,
        mul: 4,
        add_zero: c(1),
        zero_add: c(3),
        add_succ: c(2),
        add_assoc,
        add_comm,
        mul_zero,
        mul_succ,
        mul_assoc,
        mul_comm,
        left_distrib,
    }
}

#[test]
fn checked_polynomials() {
    let mut env = arithmetic();
    let laws = semiring(&mut env);
    let ctx = [n(), n(), n(), n()];
    let (a, b, c, d) = (|| v(3), || v(2), || v(1), || v(0));
    for goal in [
        eq(
            mul(add(a(), b()), add(c(), d())),
            add(
                add(add(mul(c(), b()), mul(a(), d())), mul(b(), d())),
                mul(a(), c()),
            ),
        ),
        eq(add(a(), add(b(), z())), add(b(), a())),
        eq(mul(NatLit(2).expr(), a()), add(a(), a())),
        eq(mul(mul(a(), b()), c()), mul(c(), mul(b(), a()))),
        eq(add(mul(z(), a()), mul(b(), NatLit(1).expr())), b()),
        eq(mul(s(NatLit(1).expr()), a()), add(a(), a())),
        eq(
            mul(add(a(), b()), add(a(), b())),
            add(
                add(mul(a(), a()), mul(b(), b())),
                mul(NatLit(2).expr(), mul(a(), b())),
            ),
        ),
        eq(s(a()), add(NatLit(1).expr(), a())),
    ] {
        let proof = Simp::in_context(&env, 0, &ctx)
            .nat_ring(&goal, &laws)
            .unwrap();
        close_proof(&mut env, &ctx, goal, proof);
    }
    let simp = Simp::in_context(&env, 0, &ctx);
    assert_eq!(
        simp.nat_ring(&eq(add(a(), b()), mul(a(), b())), &laws),
        Err(Error::Mismatch)
    );
    assert_eq!(
        simp.nat_ring(&eq(NatLit(u64::MAX).expr(), a()), &laws),
        Err(Error::Fuel)
    );
    let bad = NatLemmas {
        add_comm: refl(n(), z()),
        ..laws
    };
    assert!(
        simp.nat_ring(&eq(add(a(), b()), add(b(), a())), &bad)
            .is_err()
    );
}

fn rw_step(proof: Expr) -> RwStep {
    RwStep {
        proof,
        reverse: false,
        occ: None,
    }
}

#[test]
fn rw_order_occurrence_and_residual() {
    let mut env = arithmetic();
    let ctx = [n(), n(), eq(v(1), v(0))];
    let simp = Simp::in_context(&env, 0, &ctx);
    let (a, b) = (v(2), v(1));
    let start = add(a.clone(), a.clone());
    let middle = add(a.clone(), b.clone());
    let goal = eq(start.clone(), add(b.clone(), b.clone()));
    let second = RwStep {
        occ: Some(1),
        ..rw_step(v(0))
    };
    let reverse = RwStep {
        reverse: true,
        ..rw_step(v(0))
    };
    assert_eq!(
        simp.rw(
            &goal,
            &[
                second.clone(),
                RwStep {
                    occ: Some(1),
                    ..rw_step(v(0))
                }
            ]
        ),
        Err(ProofError::Rewrite {
            step: 1,
            residual: eq(middle.clone(), add(b.clone(), b.clone())),
            occurrence: 1
        })
    );
    let proof = simp.rw(&goal, &[second.clone(), rw_step(v(0))]).unwrap();
    let rev = eq(middle.clone(), start.clone());
    let back = simp.rw(&rev, &[reverse]).unwrap();
    let rhs = eq(middle, start);
    let right = simp
        .rw(
            &rhs,
            &[RwStep {
                occ: Some(2),
                ..second
            }],
        )
        .unwrap();
    let trivial = eq(add(a.clone(), z()), a);
    let id = simp.rw(&trivial, &[]).unwrap();
    assert!(matches!(*id, Refl(..)));
    for (g, p) in [(goal, proof), (rev, back), (rhs, right), (trivial, id)] {
        close_proof(&mut env, &ctx, g, p);
    }
}

#[test]
fn rw_variable_head_under_binders() {
    let mut env = arithmetic();
    // f, x, h : forall y, f y = x
    let ctx = [pi(n(), n()), n(), pi(n(), eq(v(2).app(v(0)), v(1)))];
    let simp = Simp::in_context(&env, 0, &ctx);
    let f = v(3).app(v(2));
    let fun = Id(
        pi(n(), n()),
        lam(n(), add(v(0), f.clone())),
        lam(n(), add(v(0), v(2))),
    )
    .expr();
    let ty = Id(
        Sort(LevelExpr::zero()).expr(),
        pi(n(), eq(f, v(0))),
        pi(n(), eq(v(2), v(0))),
    )
    .expr();
    let p = simp.rw(&fun, &[rw_step(v(0))]).unwrap();
    let q = simp.rw(&ty, &[rw_step(v(0).app(v(1)))]).unwrap();
    let pointwise = Id(pi(n(), n()), lam(n(), v(3).app(v(0))), lam(n(), v(2))).expr();
    assert!(simp.rw(&pointwise, &[rw_step(v(0))]).is_err());
    assert!(simp.ext_pi(&pointwise).is_err());
    let eta = Id(pi(n(), n()), lam(n(), v(3).app(v(0))), v(2)).expr();
    let r = simp.ext_pi(&eta).unwrap();
    let compute = Id(pi(n(), n()), lam(n(), add(v(0), z())), lam(n(), v(0))).expr();
    let t = simp.rw(&compute, &[rw_step(c(1))]).unwrap();
    for (g, path) in [(fun, p), (ty, q), (eta, r), (compute, t)] {
        close_proof(&mut env, &ctx, g, path);
    }
}

#[test]
fn rw_polymorphic_and_reverse_pattern() {
    let mut env = arithmetic();
    let sort = Sort(LevelExpr::param(0)).expr();
    let id = declare(
        &mut env,
        Decl::Def {
            univ_params: 1,
            ty: pi(sort.clone(), pi(v(0), v(1))),
            body: lam(sort.clone(), lam(v(0), v(0))),
            reducible: true,
        },
    );
    let call = |level, ty, x| Const(id, vec![level]).expr().apps([ty, x]);
    let law = declare(
        &mut env,
        Decl::Def {
            univ_params: 1,
            ty: pi(
                sort.clone(),
                pi(
                    v(0),
                    Id(v(1), call(LevelExpr::param(0), v(1), v(0)), v(0)).expr(),
                ),
            ),
            body: lam(sort, lam(v(0), refl(v(1), v(0)))),
            reducible: false,
        },
    );
    let proof = Const(law, vec![LevelExpr::zero()]).expr();
    let ctx = [n()];
    let goal = eq(call(LevelExpr::zero(), n(), v(0)), v(0));
    for rule in [proof.clone(), proof.app(n())] {
        let p = Simp::in_context(&env, 0, &ctx)
            .rw(&goal, &[rw_step(rule)])
            .unwrap();
        close_proof(&mut env, &ctx, goal.clone(), p);
    }
    let goal = eq(v(0), add(z(), v(0)));
    let p = Simp::in_context(&env, 0, &ctx)
        .rw(
            &goal,
            &[RwStep {
                reverse: true,
                ..rw_step(c(3))
            }],
        )
        .unwrap();
    close_proof(&mut env, &ctx, goal, p);
}

#[test]
fn unfold_exact_heads() {
    let mut env = Draft::default();
    let ty = pi(n(), n());
    let f = def(&mut env, ty.clone(), lam(n(), s(v(0))));
    let g = def(&mut env, ty.clone(), c(f));
    let opaque = declare(
        &mut env,
        Decl::Def {
            univ_params: 0,
            ty,
            body: c(g),
            reducible: false,
        },
    );
    let start = c(g).app(z());
    let simp = Simp::new(&env);
    assert!(simp.unfold_eq(&start, &[f], 1).is_err());
    assert!(simp.unfold_eq(&start, &[f, g], 3).is_err());
    assert!(simp.unfold_eq(&c(opaque), &[opaque], 1).is_err());
    assert_eq!(simp.unfold_eq(&start, &[99], 1), Err(Error::Unknown(99)));
    for (i, expected) in [start.clone(), c(f).app(z()), s(z())]
        .into_iter()
        .enumerate()
    {
        let (end, p) = Simp::new(&env).unfold_eq(&start, &[g, f], i).unwrap();
        assert_eq!(end, expected);
        def(&mut env, eq(start.clone(), end), p);
    }
}

#[test]
fn sigma_ext_by_dependent_transport() {
    let mut env = Draft::default();
    let fiber = |x: Expr| eq(x.clone(), x);
    let sigma = Sigma(n(), fiber(v(0))).expr();
    let fst = |i| Fst(v(i)).expr();
    let snd = |i| Snd(v(i)).expr();
    let moved = rewrite_eq(n(), fst(2), fst(1), v(0), lam(n(), fiber(v(0))), snd(2)).unwrap();
    let ctx = [
        sigma.clone(),
        sigma.clone(),
        eq(fst(1), fst(0)),
        Id(fiber(fst(1)), moved, snd(1)).expr(),
    ];
    let goal = Id(sigma, v(3), v(2)).expr();
    let simp = Simp::in_context(&env, 0, &ctx);
    assert!(simp.ext_sigma(&goal, &v(1), &v(1)).is_err());
    let proof = simp.ext_sigma(&goal, &v(1), &v(0)).unwrap();
    close_proof(&mut env, &ctx, goal, proof);
}

#[test]
fn rw_steps_see_the_previous_result() {
    let mut env = Draft::default();
    // a, b, c, h : a = b, k : c = b
    let ctx = [n(), n(), n(), eq(v(2), v(1)), eq(v(1), v(2))];
    let goal = eq(s(v(4)), s(v(2)));
    let simp = Simp::in_context(&env, 0, &ctx);
    let forward = rw_step(v(1));
    let backward = RwStep {
        reverse: true,
        ..rw_step(v(0))
    };
    assert_eq!(
        simp.rw(&goal, &[backward.clone(), forward.clone()]),
        Err(ProofError::Rewrite {
            step: 0,
            residual: goal.clone(),
            occurrence: 0
        })
    );
    let path = simp.rw(&goal, &[forward, backward]).unwrap();
    close_proof(&mut env, &ctx, goal, path);
}

#[test]
fn rw_hidden_discriminant_in_constructor() {
    let mut env = arithmetic();
    // A transparent wrapper hides two calls beneath pair construction.
    let pair = Sigma(n(), n()).expr();
    let mk = |x, y| Pair(pair.clone(), x, y).expr();
    let lookup = |x| add(z(), x);
    let body = lam(n(), mk(lookup(v(0)), lookup(v(0))));
    let ty = pi(n(), pair.clone());
    let wrapper = c(def(&mut env, ty.clone(), body.clone()));
    let opaque = c(declare(&mut env, Decl::Def {
        univ_params: 0, ty, body, reducible: false,
    }));
    let ctx = [n(), n(), eq(lookup(v(1)), v(0))];
    let simp = Simp::in_context(&env, 0, &ctx);
    let rhs = mk(v(1), v(1));
    let goal = Id(pair.clone(), wrapper.app(v(2)), rhs.clone()).expr();
    let second = RwStep { occ: Some(1), ..rw_step(v(0)) };
    let middle = mk(lookup(v(2)), v(1));
    assert!(matches!(simp.rw(&goal, std::slice::from_ref(&second)),
        Err(ProofError::Endpoint { actual, .. }) if actual == middle));
    let steps = [second.clone(), rw_step(v(0))];
    let p = simp.rw(&goal, &steps).unwrap();
    let q = simp.rw_then(&goal, &steps, &refl(pair.clone(), rhs.clone())).unwrap();
    assert!(matches!(simp.rw(&goal, &[RwStep { occ: Some(2), ..second }]),
        Err(ProofError::Rewrite { occurrence: 2, .. })));
    let hidden = Id(pair, opaque.app(v(2)), rhs).expr();
    assert!(matches!(simp.rw(&hidden, &steps), Err(ProofError::Rewrite { .. })));
    close_proof(&mut env, &ctx, goal.clone(), p);
    close_proof(&mut env, &ctx, goal, q);
}

#[test]
fn rw_pair_pattern_and_literal_zero() {
    let mut env = arithmetic();
    let pair = Sigma(n(), n()).expr();
    let fst = |x| Fst(Pair(pair.clone(), x, z()).expr()).expr();
    let rule = c(def(&mut env, pi(n(), eq(fst(v(0)), v(0))),
        lam(n(), refl(n(), v(0)))));
    let ctx = [n()];
    let simp = Simp::in_context(&env, 0, &ctx);
    let goal = eq(s(fst(v(0))), s(v(0)));
    let p = simp.rw(&goal, &[rw_step(rule)]).unwrap();
    let zero = eq(add(v(0), NatLit(0).expr()), v(0));
    let q = simp.rw(&zero, &[rw_step(c(1))]).unwrap();
    assert!(matches!(simp.rw(&eq(add(v(0), NatLit(1).expr()), v(0)), &[rw_step(c(1))]),
        Err(ProofError::Rewrite { .. })));
    close_proof(&mut env, &ctx, goal, p);
    close_proof(&mut env, &ctx, zero, q);
}

#[test]
fn rw_expansion_limit_and_id_carrier() {
    let mut env = Draft::default();
    let mut head = s(z());
    for _ in 0..32 {
        head = c(def(&mut env, n(), head));
    }
    let too_deep = c(def(&mut env, n(), head.clone()));
    let ctx = [n(), eq(s(z()), v(0))];
    let simp = Simp::in_context(&env, 0, &ctx);
    let goal = eq(head.clone(), v(1));
    let p = simp.rw(&goal, &[rw_step(v(0))]).unwrap();
    assert!(matches!(simp.rw(&eq(too_deep, v(1)), &[rw_step(v(0))]),
        Err(ProofError::Rewrite { .. })));
    let carrier = eq(head.clone(), head.clone());
    let witness = refl(carrier.clone(), v(0));
    let hidden = Id(carrier, v(0), v(0)).expr();
    let extended = [ctx[0].clone(), ctx[1].clone(), eq(s(z()), s(z()))];
    let local = Simp::in_context(&env, 0, &extended);
    assert!(matches!(local.rw_then(&hidden, &[rw_step(v(1))], &witness),
        Err(ProofError::Rewrite { .. })));
    close_proof(&mut env, &ctx, goal, p);
}

#[path = "tactics/rat.rs"]
mod rat;

#[test]
fn generic_semiring_on_nat() {
    let mut env = arithmetic();
    let l = semiring(&mut env);
    let laws = AlgebraLemmas {
        add: c(l.add),
        zero: z(),
        add_assoc: l.add_assoc,
        add_comm: l.add_comm,
        add_zero: l.add_zero,
        group: None,
        product: Some(ProductLemmas {
            mul: c(l.mul),
            one: s(z()),
            mul_assoc: l.mul_assoc,
            mul_comm: l.mul_comm,
            mul_zero: l.mul_zero,
            mul_one: l.zero_add,
            left_distrib: l.left_distrib,
            mul_neg: None,
        }),
    };
    let ctx = [n(), n()];
    let simp = Simp::in_context(&env, 0, &ctx);
    let sum = eq(add(v(0), add(z(), v(1))), add(v(1), v(0)));
    simp.abel(&sum, &laws).unwrap();
    let goal = eq(
        mul(add(v(0), s(z())), v(1)),
        add(v(1), mul(v(1), v(0))),
    );
    assert_eq!(simp.abel(&goal, &laws), Err(Error::Mismatch));
    simp.ring(&goal, &laws).unwrap();
    let mut huge = v(0);
    for _ in 0..6 {
        huge = mul(huge, add(v(0), v(1)));
    }
    assert_eq!(simp.ring(&eq(huge, v(0)), &laws), Err(Error::Fuel));
    let bad = AlgebraLemmas { add_comm: refl(n(), z()), ..laws };
    assert!(simp.abel(&sum, &bad).is_err());
}

fn check_decl(env: &Draft, univ_params: u16, ctx: &[Expr], mut ty: Expr, mut body: Expr) {
    for t in ctx.iter().rev() {
        ty = Pi(t.clone(), ty).expr();
        body = Lam(t.clone(), body).expr();
    }
    env.check_decl(
        &Decl::Def {
            univ_params,
            ty,
            body,
            reducible: false,
        },
        1_000_000,
    )
    .unwrap();
}

#[test]
fn continuation_transports_both_endpoints_and_reports_residuals() {
    let env = Draft::default();
    // a b c d, a = b, d = c, b = d
    let ctx = [
        n(), n(), n(), n(),
        eq(v(3), v(2)), eq(v(1), v(2)), eq(v(4), v(2)),
    ];
    let simp = Simp::in_context(&env, 0, &ctx);
    let goal = eq(v(6), v(4));
    let steps = [rw_step(v(2)), RwStep { reverse: true, ..rw_step(v(1)) }];
    let p = simp.rw_then(&goal, &steps, &v(0)).unwrap();
    check_decl(&env, 0, &ctx, goal.clone(), p);
    assert_eq!(
        simp.rw_then(&goal, &steps, &v(2)),
        Err(ProofError::Endpoint {
            step: 2,
            expected: eq(v(5), v(3)),
            actual: eq(v(6), v(5)),
        })
    );
    assert_eq!(
        simp.rw_then(&goal, &[rw_step(v(2)), rw_step(v(2))], &v(0)),
        Err(ProofError::Rewrite {
            step: 1,
            residual: eq(v(5), v(4)),
            occurrence: 0,
        })
    );
    assert_eq!(
        simp.rw_then(&goal, &[rw_step(v(2)), rw_step(v(6))], &v(0)),
        Err(ProofError::NotEquality(1))
    );
}

#[test]
fn continuation_selects_one_relation_argument() {
    let mut env = Draft::default();
    let rel = assume(&mut env, pi(n(), pi(n(), Sort(LevelExpr::zero()).expr())));
    // x y, x = y, R x y
    let ctx = [n(), n(), eq(v(1), v(0)), rel.apps([v(2), v(1)])];
    let simp = Simp::in_context(&env, 0, &ctx);
    let target = rel.apps([v(3), v(3)]);
    let second = RwStep { occ: Some(1), ..rw_step(v(1)) };
    let p = simp.rw_then(&target, &[second], &v(0)).unwrap();
    check_decl(&env, 0, &ctx, target.clone(), p);
    let missing = RwStep { occ: Some(2), ..rw_step(v(1)) };
    assert_eq!(
        simp.rw_then(&target, &[missing], &v(0)),
        Err(ProofError::Rewrite { step: 0, residual: target, occurrence: 2 })
    );
}

#[test]
fn continuation_under_a_predicate_and_binder_uses_conversion() {
    let env = Draft::default();
    // P : Nat -> Type, x y, x = y, P y
    let ctx = [
        pi(n(), Sort(LevelExpr::zero()).expr()),
        n(), n(), eq(v(1), v(0)), v(3).app(v(1)),
    ];
    let simp = Simp::in_context(&env, 0, &ctx);
    let target = v(4).app(v(3));
    let p = simp.rw_then(&target, &[rw_step(v(1))], &v(0)).unwrap();
    check_decl(&env, 0, &ctx, target, p);

    // The codomain computes to P x before rewriting, P y afterwards.
    let app = lam(n(), v(5).app(v(0))).app(v(3));
    let target = pi(n(), k1::Fuel::new(1000).shift(&app, 1, 0).unwrap());
    let body = lam(n(), v(1));
    let p = simp.rw_then(&target, &[rw_step(v(1))], &body).unwrap();
    check_decl(&env, 0, &ctx, target, p);
    let same = v(4).app(v(2));
    let p = simp.rw_then(&same, &[], &v(0)).unwrap();
    check_decl(&env, 0, &ctx, same, p);
}

#[test]
fn continuation_rewrites_the_previous_predicate_argument() {
    let env = Draft::default();
    // P x becomes P y then P z using x = y and z = y.
    let ctx = [
        pi(n(), Sort(LevelExpr::zero()).expr()),
        n(),
        n(),
        n(),
        eq(v(2), v(1)),
        eq(v(1), v(2)),
        v(5).app(v(2)),
    ];
    let simp = Simp::in_context(&env, 0, &ctx);
    let target = v(6).app(v(5));
    let steps = [rw_step(v(2)), RwStep { reverse: true, ..rw_step(v(1)) }];
    let p = simp.rw_then(&target, &steps, &v(0)).unwrap();
    check_decl(&env, 0, &ctx, target, p);
}
