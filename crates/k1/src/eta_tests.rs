// Shared with the arena parity harness, which also checks each signature.
fn structure(fields: Vec<FieldDecl>) -> Decl {
    Decl::IndBlock(IndBlock {
        eta: true, univ_params: 0, params: vec![],
        members: vec![member(vec![ctor(fields)])],
    })
}

#[test]
fn eta_requires_one_nonrecursive_unindexed_constructor() {
    let one = member(vec![ctor(vec![])]);
    let mut indexed = one.clone();
    indexed.indices.push(nat());
    indexed.ctors[0].result_indices.push(zero());
    for members in [
        vec![one.clone(), one],
        vec![member(vec![ctor(vec![]), ctor(vec![])])],
        vec![indexed],
        vec![member(vec![ctor(vec![rec(0)])])],
    ] {
        let d = Decl::IndBlock(IndBlock { eta: true, univ_params: 0, params: vec![], members });
        assert_eq!(Env::default().add(&d, GAS), Err(Error::InvalidBlock));
    }
}

#[test]
fn eta_project_dependent_fields_and_compare_neutrals() {
    let mut env = Env::default();
    let proof = Id(nat(), var(0), var(0)).expr();
    assert_eq!(env.add(&structure(vec![Plain(nat()), Plain(proof)]), GAS), Ok(0..4));
    add(&mut env, axiom(con(0)));
    add(&mut env, axiom(con(0)));
    let rebuild = |s: Expr| con(1).app(con(2).app(s.clone())).app(con(3).app(s));
    assert_eq!(env.def_eq(0, &con(4), &rebuild(con(4)), GAS), Ok(true));
    assert_eq!(env.def_eq(0, &con(4), &con(5), GAS), Ok(false));
    let f = lam(con(0), var(0));
    let g = lam(con(0), rebuild(var(0)));
    assert_eq!(env.def_eq(0, &f, &g, GAS), Ok(true));
    let r = Refl(nat(), zero()).expr();
    let s = con(1).app(zero()).app(r.clone());
    assert_eq!(env.whnf(0, &con(2).app(s.clone()), GAS), Ok(zero()));
    assert_eq!(env.whnf(0, &con(3).app(s), GAS), Ok(r));
}

#[test]
fn nested_eta_irrelevance_does_not_demand_the_target() {
    let mut env = Env::default();
    add(&mut env, structure(vec![]));
    add(&mut env, structure(vec![
        Plain(Unit(z()).expr()), Plain(Squash(nat()).expr()),
        Plain(SEq(nat(), zero(), zero()).expr()), Plain(con(0)),
    ]));
    for id in [0, 2] {
        let ty = con(id);
        let start = env.add(&axiom(ty.clone()), GAS).unwrap().start;
        add(&mut env, axiom(ty.clone()));
        let step = lam(nat(), lam(ty.clone(), var(0)));
        let slow = ElimNat(lam(nat(), ty), con(start), step, lit(100_000)).expr();
        assert!(env.whnf(0, &slow, 5000).is_err());
        assert_eq!(env.def_eq(0, &slow, &con(start + 1), 5000), Ok(true));
    }
}
