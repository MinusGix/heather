use CalcRel::*;
use heather_k1_tactics::*;
use k1::{Decl, Env, Error, Expr, Kind, LevelExpr, Node::*};

fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn n() -> Expr {
    Nat.expr()
}
fn lit(i: u64) -> Expr {
    NatLit(i).expr()
}
fn empty() -> Expr {
    Empty(LevelExpr::zero()).expr()
}
fn fixture() -> (Env, NatOrder) {
    let mut env = Env::default();
    let o = NatOrder::install(&mut env).unwrap();
    for i in 0..env.len() as u32 {
        assert!(matches!(
            env.decl(i).unwrap().kind,
            Kind::Def(_) | Kind::Opaque
        ));
    }
    (env, o)
}
fn step(rel: CalcRel, rhs: Expr, proof: Expr) -> CalcStep {
    CalcStep { rel, rhs, proof }
}
fn goal(o: &NatOrder, r: CalcRel, x: Expr, y: Expr) -> Expr {
    match r {
        Eq => Id(n(), x, y).expr(),
        Le => o.le(x, y),
        Lt => o.lt(x, y),
    }
}

// Independently check the requested conclusion, including local hypotheses.
fn check(env: &Env, univ_params: u16, ctx: &[Expr], mut ty: Expr, mut body: Expr) {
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
fn all_pairs_on_open_endpoints() {
    let (env, o) = fixture();
    for (a, b, r) in [
        (Eq, Eq, Eq),
        (Le, Eq, Le),
        (Eq, Le, Le),
        (Lt, Eq, Lt),
        (Eq, Lt, Lt),
        (Le, Le, Le),
        (Le, Lt, Lt),
        (Lt, Le, Lt),
        (Lt, Lt, Lt),
    ] {
        // x y z (x R y) (y S z)
        let ctx = [
            n(),
            n(),
            n(),
            goal(&o, a, v(2), v(1)),
            goal(&o, b, v(2), v(1)),
        ];
        let simp = Simp::in_context(&env, 0, &ctx);
        let p = simp
            .calc(&o, &v(4), &[step(a, v(3), v(1)), step(b, v(2), v(0))])
            .unwrap();
        check(&env, 0, &ctx, goal(&o, r, v(4), v(2)), p.clone());
        let again = simp.calc(&o, &v(4), &[step(r, v(2), p)]).unwrap();
        check(&env, 0, &ctx, goal(&o, r, v(4), v(2)), again);
    }
}

#[test]
fn generic_equality_and_empty_chain() {
    let (env, o) = fixture();
    // A : Sort u, x y : A, p : x = y, q : y = x
    let ctx = [
        Sort(LevelExpr::param(0)).expr(),
        v(0),
        v(1),
        Id(v(2), v(1), v(0)).expr(),
        Id(v(3), v(1), v(2)).expr(),
    ];
    let simp = Simp::in_context(&env, 1, &ctx);
    let cycle = [step(Eq, v(2), v(1)), step(Eq, v(3), v(0))];
    for steps in [&cycle[..], &[]] {
        let p = simp.calc(&o, &v(3), steps).unwrap();
        check(&env, 1, &ctx, Id(v(4), v(3), v(3)).expr(), p);
    }
    assert!(simp.linarith_chain(&o, [(1, v(1))]).is_err());
}

#[test]
fn mismatch_positions_even_when_both_types_reduce_to_unit() {
    let (env, o) = fixture();
    let ctx = [
        o.le(lit(0), lit(1)),
        o.lt(lit(1), lit(3)),
        o.lt(lit(2), lit(3)),
    ];
    let s = Simp::in_context(&env, 0, &ctx);
    let run = |last| s.calc(&o, &Zero.expr(), &[step(Le, lit(1), v(2)), last]);
    assert_eq!(
        run(step(Lt, lit(3), v(0))),
        Err(ProofError::Gap {
            step: 1,
            expected: lit(1),
            actual: lit(2)
        })
    );
    assert_eq!(
        run(step(Lt, lit(4), v(1))),
        Err(ProofError::Endpoint {
            step: 1,
            expected: lit(4),
            actual: lit(3)
        })
    );
    assert!(matches!(
        run(step(Le, lit(3), v(1))),
        Err(ProofError::Endpoint { step: 1, .. })
    ));
    assert!(matches!(
        run(step(Lt, lit(3), lit(1))),
        Err(ProofError::Endpoint { step: 1, .. })
    ));
    check(
        &env,
        0,
        &ctx,
        o.lt(lit(0), lit(3)),
        run(step(Lt, lit(3), v(1))).unwrap(),
    );
}

#[test]
fn weighted_open_combinations() {
    let (env, o) = fixture();
    // x y z, x=y, y<=z, x<z
    let ctx = [
        n(),
        n(),
        n(),
        Id(n(), v(2), v(1)).expr(),
        o.le(v(2), v(1)),
        o.lt(v(4), v(2)),
    ];
    let s = Simp::in_context(&env, 0, &ctx);
    let (x, y, z) = (v(5), v(4), v(3));
    let left = o.add(o.mul(lit(2), x.clone()), y.clone());
    let right = o.add(o.mul(lit(2), y), z.clone());
    let terms = vec![(2, v(2)), (1, v(1)), (0, v(0))];
    let p = s.linarith_chain(&o, terms).unwrap();
    check(&env, 0, &ctx, o.le(left.clone(), right.clone()), p.clone());
    let q = s.linarith_chain(&o, [(1, p), (3, v(0))]).unwrap();
    check(
        &env,
        0,
        &ctx,
        o.lt(
            o.add(left, o.mul(lit(3), x.clone())),
            o.add(right, o.mul(lit(3), z.clone())),
        ),
        q,
    );
    for (i, rhs) in [(0, z.clone()), (2, v(4))] {
        let p = s.linarith_chain(&o, [(1, v(0)), (1, v(i))]).unwrap();
        check(
            &env,
            0,
            &ctx,
            o.lt(o.add(x.clone(), x.clone()), o.add(z.clone(), rhs)),
            p,
        );
    }
    for terms in [vec![], vec![(0, v(0)), (0, v(1))]] {
        check(
            &env,
            0,
            &ctx,
            o.le(lit(0), lit(0)),
            s.linarith_chain(&o, terms).unwrap(),
        );
    }
}

#[test]
fn weighted_contradiction_and_strict_cycle() {
    let (env, o) = fixture();
    let ctx = [o.le(lit(5), lit(2)), o.lt(lit(1), lit(5))];
    let s = Simp::in_context(&env, 0, &ctx);
    for terms in [vec![(2, v(1)), (1, v(0))], vec![(1, v(1))]] {
        check(&env, 0, &ctx, empty(), s.linarith_chain(&o, terms).unwrap());
    }
    let ctx = [n(), n(), o.lt(v(1), v(0)), o.le(v(1), v(2))];
    let s = Simp::in_context(&env, 0, &ctx);
    check(
        &env,
        0,
        &ctx,
        empty(),
        s.linarith_chain(&o, [(2, v(1)), (2, v(0))]).unwrap(),
    );
    let p = s
        .calc(&o, &v(3), &[step(Lt, v(2), v(1)), step(Le, v(3), v(0))])
        .unwrap();
    check(&env, 0, &ctx, o.lt(v(3), v(3)), p.clone());
    check(
        &env,
        0,
        &ctx,
        empty(),
        s.linarith_chain(&o, [(1, p)]).unwrap(),
    );
}

#[test]
fn rejects_missing_installation_invalid_terms_and_self_reference() {
    let (env, o) = fixture();
    let s = Simp::new(&env);
    assert!(Simp::new(&Env::default()).calc(&o, &lit(0), &[]).is_err());
    assert!(s.linarith_chain(&o, [(0, n())]).is_err());
    assert!(s.linarith_chain(&o, [(1, v(0))]).is_err());
    let ctx = [o.le(v(0), lit(1))];
    let cyclic = Simp::in_context(&env, 0, &ctx);
    assert!(matches!(
        cyclic.linarith_chain(&o, [(1, v(0))]),
        Err(ProofError::Kernel(Error::Unbound(0)))
    ));
    assert!(cyclic.calc(&o, &lit(0), &[step(Le, lit(1), v(0))]).is_err());
}

#[test]
fn longer_mixed_chain_and_non_strict_cycle() {
    let (env, o) = fixture();
    // x y z, x <= y, y = z, z < x, y <= x
    let ctx = [
        n(),
        n(),
        n(),
        o.le(v(2), v(1)),
        Id(n(), v(2), v(1)).expr(),
        o.lt(v(2), v(4)),
        o.le(v(4), v(5)),
    ];
    let s = Simp::in_context(&env, 0, &ctx);
    let path = [
        step(Le, v(5), v(3)),
        step(Eq, v(4), v(2)),
        step(Lt, v(6), v(1)),
        step(Le, v(5), v(3)),
    ];
    check(
        &env,
        0,
        &ctx,
        o.lt(v(6), v(5)),
        s.calc(&o, &v(6), &path).unwrap(),
    );
    let terms = [(1, v(3)), (0, v(1)), (1, v(0))];
    check(
        &env,
        0,
        &ctx,
        o.le(o.add(v(6), v(5)), o.add(v(5), v(6))),
        s.linarith_chain(&o, terms).unwrap(),
    );
}

#[test]
fn closed_replay_without_hypotheses() {
    let (env, o) = fixture();
    let s = Simp::new(&env);
    let p = s.linarith_chain(&o, [(2, refl(n(), lit(3)))]).unwrap();
    check(&env, 0, &[], o.le(lit(6), lit(6)), p.clone());
    let q = s
        .calc(
            &o,
            &lit(6),
            &[step(Le, lit(6), p), step(Eq, lit(6), refl(n(), lit(6)))],
        )
        .unwrap();
    check(&env, 0, &[], o.le(lit(6), lit(6)), q);
}

#[test]
fn order_declarations_replay_with_opaque_bodies_after_a_prefix() {
    let mut env = k1::Draft::default();
    let prefix = Decl::Def {
        univ_params: 0,
        ty: n(),
        body: lit(42),
        reducible: true,
    };
    env.add(&prefix, 1_000_000).unwrap();
    let (o, decls) = NatOrder::install_with_decls(&mut env).unwrap();
    assert_eq!(decls.len() + 1, env.len());
    assert!(decls.iter().any(|d| matches!(d, Decl::Def { reducible: false, .. })));

    let mut all = vec![prefix];
    all.extend(decls);
    let bytes = k1::wire::encode(&all).unwrap();
    assert_eq!(k1::wire::decode(&bytes).unwrap(), all);
    let replay = k1::wire::replay(&bytes, Default::default()).unwrap();
    assert_eq!(replay.len(), env.len());
    let ctx = [n(), n(), n(), o.le(v(2), v(1)), o.lt(v(2), v(1))];
    let chain = [step(Le, v(3), v(1)), step(Lt, v(2), v(0))];
    let prove = |e| {
        let proof = Simp::in_context(e, 0, &ctx).calc(&o, &v(4), &chain).unwrap();
        check(e, 0, &ctx, o.lt(v(4), v(2)), proof.clone());
        proof
    };
    assert_eq!(prove(&env), prove(&replay));

    // A different absolute placement must not pass provenance checks.
    let (other, _) = fixture();
    assert!(Simp::new(&other).calc(&o, &lit(0), &[]).is_err());
}

fn rw(proof: Expr) -> RwStep {
    RwStep { proof, reverse: false, occ: None }
}

#[test]
fn continuation_transports_both_endpoints_and_reports_residuals() {
    let env = Env::default();
    let eq = |x, y| Id(n(), x, y).expr();
    // a b c d, a = b, d = c, b = d
    let ctx = [
        n(), n(), n(), n(),
        eq(v(3), v(2)), eq(v(1), v(2)), eq(v(4), v(2)),
    ];
    let simp = Simp::in_context(&env, 0, &ctx);
    let goal = eq(v(6), v(4));
    let steps = [rw(v(2)), RwStep { reverse: true, ..rw(v(1)) }];
    let p = simp.rw_then(&goal, &steps, &v(0)).unwrap();
    check(&env, 0, &ctx, goal.clone(), p);
    assert_eq!(
        simp.rw_then(&goal, &steps, &v(2)),
        Err(ProofError::Endpoint {
            step: 2,
            expected: eq(v(5), v(3)),
            actual: eq(v(6), v(5)),
        })
    );
    assert_eq!(
        simp.rw_then(&goal, &[rw(v(2)), rw(v(2))], &v(0)),
        Err(ProofError::Rewrite {
            step: 1,
            residual: eq(v(5), v(4)),
            occurrence: 0,
        })
    );
    assert_eq!(
        simp.rw_then(&goal, &[rw(v(2)), rw(v(6))], &v(0)),
        Err(ProofError::NotEquality(1))
    );
}

#[test]
fn continuation_selects_one_order_argument() {
    let (env, o) = fixture();
    for rel in [Le, Lt] {
        // x y, x = y, x R y
        let ctx = [
            n(), n(), Id(n(), v(1), v(0)).expr(), goal(&o, rel, v(2), v(1)),
        ];
        let simp = Simp::in_context(&env, 0, &ctx);
        let target = goal(&o, rel, v(3), v(3));
        let second = RwStep { occ: Some(1), ..rw(v(1)) };
        let p = simp.rw_then(&target, &[second], &v(0)).unwrap();
        check(&env, 0, &ctx, target.clone(), p);
        let missing = RwStep { occ: Some(2), ..rw(v(1)) };
        assert_eq!(
            simp.rw_then(&target, &[missing], &v(0)),
            Err(ProofError::Rewrite { step: 0, residual: target, occurrence: 2 })
        );
    }
}

#[test]
fn continuation_under_a_predicate_and_binder_uses_conversion() {
    let env = Env::default();
    // P : Nat -> Type, x y, x = y, P y
    let ctx = [
        Pi(n(), Sort(LevelExpr::zero()).expr()).expr(),
        n(), n(), Id(n(), v(1), v(0)).expr(), v(3).app(v(1)),
    ];
    let simp = Simp::in_context(&env, 0, &ctx);
    let target = v(4).app(v(3));
    let p = simp.rw_then(&target, &[rw(v(1))], &v(0)).unwrap();
    check(&env, 0, &ctx, target, p);

    // The codomain computes to P x before rewriting, P y afterwards.
    let app = Lam(n(), v(5).app(v(0))).expr().app(v(3));
    let target = Pi(n(), k1::Fuel::new(1000).shift(&app, 1, 0).unwrap()).expr();
    let body = Lam(n(), v(1)).expr();
    let p = simp.rw_then(&target, &[rw(v(1))], &body).unwrap();
    check(&env, 0, &ctx, target, p);
    let same = v(4).app(v(2));
    let p = simp.rw_then(&same, &[], &v(0)).unwrap();
    check(&env, 0, &ctx, same, p);
}

#[test]
fn continuation_rewrites_the_previous_predicate_argument() {
    let env = Env::default();
    // P x becomes P y then P z using x = y and z = y.
    let ctx = [
        Pi(n(), Sort(LevelExpr::zero()).expr()).expr(),
        n(),
        n(),
        n(),
        Id(n(), v(2), v(1)).expr(),
        Id(n(), v(1), v(2)).expr(),
        v(5).app(v(2)),
    ];
    let simp = Simp::in_context(&env, 0, &ctx);
    let target = v(6).app(v(5));
    let steps = [rw(v(2)), RwStep { reverse: true, ..rw(v(1)) }];
    let p = simp.rw_then(&target, &steps, &v(0)).unwrap();
    check(&env, 0, &ctx, target, p);
}

#[test]
fn long_order_paths_replay() {
    let mut env = k1::Draft::default();
    let (o, decls) = NatOrder::install_with_decls(&mut env).unwrap();
    for len in [8, 16, 32, 64, 128] {
        let ctx = [n(), o.le(v(0), v(0))];
        let steps = vec![step(Le, v(1), v(0)); len];
        let simp = Simp::in_context(&env, 0, &ctx);
        let p = simp.calc(&o, &v(1), &steps).unwrap();
        let mut all = decls.clone();
        all.push(Decl::Def {
            univ_params: 0,
            ty: Pi(n(), Pi(ctx[1].clone(), o.le(v(1), v(1))).expr()).expr(),
            body: Lam(n(), Lam(ctx[1].clone(), p).expr()).expr(),
            reducible: false,
        });
        let bytes = k1::wire::encode(&all).unwrap();
        assert_eq!(k1::wire::replay(&bytes, Default::default()).unwrap().len(), all.len());
    }
}

#[test]
fn long_paths_check_both_sides_of_the_split() {
    let (env, o) = fixture();
    let ctx: Vec<_> = (0..128).map(|i| o.le(lit(i), lit(i + 1))).collect();
    let mut steps: Vec<_> = (0..128)
        .map(|i| step(Le, lit(i + 1), v(127 - i as u32)))
        .collect();
    let simp = Simp::in_context(&env, 0, &ctx);
    let proof = simp.calc(&o, &lit(0), &steps).unwrap();
    check(&env, 0, &ctx, o.le(lit(0), lit(128)), proof);
    steps[64].proof = steps[63].proof.clone();
    assert!(matches!(
        simp.calc(&o, &lit(0), &steps),
        Err(ProofError::Gap { step: 64, .. })
    ));
    steps[63].rhs = lit(65);
    assert!(matches!(
        simp.calc(&o, &lit(0), &steps),
        Err(ProofError::Endpoint { step: 63, .. })
    ));
}
