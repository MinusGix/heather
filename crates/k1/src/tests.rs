use super::*;
use FieldDecl::*;
const GAS: u64 = 1_000_000;
fn z() -> L {
    L::zero()
}
fn nat() -> Expr {
    Nat.expr()
}
fn zero() -> Expr {
    Zero.expr()
}
fn succ(x: Expr) -> Expr {
    Succ(x).expr()
}
fn lit(n: u64) -> Expr {
    NatLit(n).expr()
}
fn ty() -> Expr {
    Sort(z()).expr()
}
fn con(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn poly(i: u32) -> Expr {
    Const(i, vec![z()]).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn axiom(t: Expr) -> Decl {
    Decl::Axiom {
        univ_params: 0,
        ty: t,
    }
}
fn def(t: Expr, x: Expr) -> Decl {
    Decl::Def {
        univ_params: 0,
        ty: t,
        body: x,
        reducible: true,
    }
}
fn eq(env: &Env, a: Expr, b: Expr) {
    assert_eq!(env.def_eq(0, &a, &b, GAS), Ok(true))
}
fn add(env: &mut Env, d: Decl) {
    env.add(&d, GAS).unwrap();
}
fn ctor(fields: Vec<FieldDecl>) -> CtorDecl {
    CtorDecl {
        fields,
        result_indices: vec![],
    }
}
fn rec(member: u16) -> FieldDecl {
    Rec {
        member,
        tele: vec![],
        indices: vec![],
    }
}
fn member(ctors: Vec<CtorDecl>) -> IndDecl {
    IndDecl {
        indices: vec![],
        sort: z(),
        ctors,
    }
}
fn block(members: Vec<IndDecl>) -> Decl {
    Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members,
    })
}
fn stream(fields: Vec<FieldDecl>) -> Decl {
    Decl::CoInd(CoIndDecl {
        univ_params: 0,
        params: vec![],
        indices: vec![],
        sort: z(),
        fields,
    })
}

#[test]
fn canonical_floors_and_offsets() {
    let p = L::param(0);
    let q = L::param(1);
    let one = L::constant(1);
    let two = L::constant(2);
    let p1 = p.succ().unwrap();
    let p2 = p1.succ().unwrap();
    assert!(one.max(&p).is_leq(&z().max(&p1)));
    assert!(!p1.is_leq(&one.max(&p)));
    assert_eq!(two.max(&p2), z().max(&p2));
    assert!(!two.is_leq(&p1));
    assert!(!p.is_leq(&q));
    let l = q.max(&p2).max(&p1);
    assert_eq!(l.offsets(), &[(0, 2), (1, 0)]);
    assert_eq!(
        l.subst(&[q.clone(), p]).unwrap(),
        q.succ().unwrap().succ().unwrap().max(&L::param(0))
    );
    assert_eq!(L::constant(u64::MAX).succ(), Err(Error::Overflow));
    assert_eq!(p1.subst(&[L::constant(u64::MAX)]), Err(Error::Overflow));
    assert_eq!(p1.subst(&[]), Err(Error::Level));
}

/// Levels are compared by their written form. That must be the same as
/// comparing their values for every choice of the parameters. Both kernels
/// share this code, so comparing them with each other can't find a mistake.
#[test]
fn levels_mean_what_they_compute() {
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut below = |n: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; (seed >> 11) % n };
    let mut level = || (0..below(4)).fold(L::constant(below(4)), |l, _| {
        l.max(&L::param(below(3) as u16).add(below(4)).unwrap())
    });
    // Offsets are at most 3 and floors at most 6, so 8 tells any two apart.
    let points: Vec<[u64; 3]> = (0..729).map(|i| [i % 9, i / 9 % 9, i / 81]).collect();
    let value = |l: &L, at: &[u64; 3]| l.offsets().iter().fold(l.floor(), |n, &(p, k)| n.max(at[p as usize] + k));
    let (mut below_or_equal, mut same) = (0, 0);
    for _ in 0..3000 {
        let (a, b, args) = (level(), level(), [level(), level(), level()]);
        assert!(a.validate(3).is_ok());
        let holds = |f: &dyn Fn(u64, u64) -> bool| points.iter().all(|at| f(value(&a, at), value(&b, at)));
        assert_eq!(a.is_leq(&b), holds(&|x, y| x <= y), "{a:?} <= {b:?}");
        assert_eq!(a == b, holds(&|x, y| x == y), "{a:?} = {b:?}");
        below_or_equal += u32::from(a.is_leq(&b));
        same += u32::from(a == b);
        let (max, next, other) = (a.max(&b), a.succ().unwrap(), a.subst(&args).unwrap());
        for at in &points {
            assert_eq!(value(&max, at), value(&a, at).max(value(&b, at)));
            assert_eq!(value(&next, at), value(&a, at) + 1);
            let inner = [0, 1, 2].map(|i| value(&args[i], at));
            assert_eq!(value(&other, at), value(&a, &inner), "{a:?} at {args:?}");
        }
        assert!(max.validate(3).is_ok() && next.validate(3).is_ok() && other.validate(3).is_ok());
    }
    assert!(below_or_equal > 300 && same > 30);
}

#[test]
fn polymorphic_identity_and_absolute_globals() {
    let mut env = Env::default();
    let u = Sort(L::param(0)).expr();
    add(
        &mut env,
        Decl::Def {
            univ_params: 1,
            ty: pi(u.clone(), pi(var(0), var(1))),
            body: lam(u, lam(var(0), var(0))),
            reducible: true,
        },
    );
    let term = poly(0).app(nat()).app(lit(8));
    for _ in 0..1000 {
        add(&mut env, axiom(nat()))
    }
    eq(&env, term.clone(), lit(8));
    assert_eq!(term.loose_bvars(), 0);
    assert_eq!(env.infer(0, &con(0), GAS), Err(Error::Level));
    assert_eq!(
        env.infer(0, &Const(0, vec![L::param(0)]).expr(), GAS),
        Err(Error::Level)
    );
    assert_eq!(env.infer(0, &var(0), GAS), Err(Error::Unbound(0)));
    assert!(
        env.check_decl(&def(Sort(L::constant(1)).expr(), nat()), GAS)
            .is_err()
    );
    assert!(env.check_decl(&def(ty(), ty()), GAS).is_err());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| env.check_decl(&def(nat(), term.clone()), GAS).unwrap());
        }
    });
}

#[test]
fn substitution_avoids_capture_and_preserves_metadata() {
    let mut f = Fuel::new(GAS);
    let body = lam(nat(), var(1));
    assert_eq!(body.loose_bvars(), 1);
    assert_eq!(f.sub(&body, &var(1)).unwrap(), lam(nat(), var(2)));
    assert_eq!(f.shift(&var(u32::MAX as usize), 1, 0), Err(Error::Overflow));
    assert_eq!(Fuel::new(0).sub(&body, &var(1)), Err(Error::Fuel));
    assert_eq!(Fuel::new(0).shift(&con(7), 2, 0), Ok(con(7)));
}

#[test]
fn eta_for_functions_pairs_and_unit() {
    let mut env = Env::default();
    add(&mut env, axiom(pi(nat(), nat())));
    eq(&env, con(0), lam(nat(), con(0).app(var(0))));
    let sig = Sigma(ty(), var(0)).expr();
    add(&mut env, axiom(sig.clone()));
    eq(
        &env,
        con(1),
        Pair(sig.clone(), Fst(con(1)).expr(), Snd(con(1)).expr()).expr(),
    );
    eq(&env, Snd(Pair(sig, nat(), lit(7)).expr()).expr(), lit(7));
    add(&mut env, axiom(Unit(z()).expr()));
    eq(&env, con(2), Triv(z()).expr());
}

#[test]
fn nat_elimination_and_literal_spelling() {
    let env = Env::default();
    let step = lam(nat(), lam(nat(), succ(succ(var(0)))));
    eq(
        &env,
        ElimNat(lam(nat(), nat()), zero(), step, lit(3)).expr(),
        lit(6),
    );
    eq(&env, succ(lit(u64::MAX - 1)), lit(u64::MAX));
    assert_eq!(env.def_eq(0, &zero(), &lit(1), GAS), Ok(false));
}

#[test]
fn j_abstracts_the_endpoint_no_k_or_uip() {
    let mut env = Env::default();
    // Abstract A and a, with a neutral loop p. K would turn p into refl.
    add(&mut env, axiom(ty()));
    add(&mut env, axiom(con(0)));
    let loops = Id(con(0), con(1), con(1)).expr();
    add(&mut env, axiom(loops.clone()));
    let refl = Refl(con(0), con(1)).expr();
    let family = lam(con(0), lam(Id(con(0), con(1), var(0)).expr(), nat()));
    eq(&env, J(family, zero(), refl.clone()).expr(), zero());
    assert_eq!(env.def_eq(0, &refl, &con(2), GAS), Ok(false));
    let fixed = lam(
        con(0),
        lam(
            loops.clone(),
            Id(loops.clone(), refl.clone(), var(0)).expr(),
        ),
    );
    let attempt = J(fixed, Refl(loops.clone(), refl.clone()).expr(), con(2)).expr();
    assert_eq!(
        env.add(&def(Id(loops, refl, con(2)).expr(), attempt), GAS),
        Err(Error::Mismatch)
    );
}

#[test]
fn strict_proofs_are_irrelevant_without_transport() {
    let mut env = Env::default();
    let s = SEq(nat(), zero(), zero()).expr();
    add(&mut env, axiom(s));
    eq(&env, con(0), SRefl(nat(), zero()).expr());
    let m = lam(nat(), lam(Id(nat(), zero(), var(0)).expr(), nat()));
    assert_eq!(
        env.infer(0, &J(m, zero(), con(0)).expr(), GAS),
        Err(Error::Expected("Id"))
    );
    let sq = Squash(nat()).expr();
    let packed = MkSquash(nat(), zero()).expr();
    eq(&env, packed.clone(), MkSquash(nat(), lit(2)).expr());
    let family = lam(sq, nat());
    let bad = ElimSquash(family.clone(), lam(nat(), var(0)), packed.clone()).expr();
    assert_eq!(env.infer(0, &bad, GAS), Err(Error::Mismatch));
    let good = ElimSquash(
        family,
        lam(nat(), MkSquash(nat(), var(0)).expr()),
        packed.clone(),
    )
    .expr();
    assert_eq!(env.whnf(0, &good, GAS), Ok(packed.clone()));
    assert!(env.infer(0, &UnsquashEmpty(packed).expr(), GAS).is_err());
}

#[test]
fn opaque_theorems_still_check_and_do_not_unfold() {
    let mut env = Env::default();
    let opaque = |body| Decl::Def {
        univ_params: 0,
        ty: nat(),
        body,
        reducible: false,
    };
    assert!(env.add(&opaque(nat()), GAS).is_err());
    add(&mut env, opaque(zero()));
    assert_eq!(env.whnf(0, &con(0), GAS), Ok(con(0)));
    assert_eq!(env.def_eq(0, &con(0), &zero(), GAS), Ok(false));
}

#[test]
fn negative_and_nested_occurrences_are_rejected() {
    let env = Env::default();
    for field in [
        Plain(pi(con(0), Empty(z()).expr())),
        Plain(pi(pi(con(0), nat()), nat())),
        Plain(Squash(con(0)).expr()),
        Rec {
            member: 0,
            tele: vec![pi(con(0), nat())],
            indices: vec![],
        },
        Rec {
            member: 0,
            tele: vec![con(0)],
            indices: vec![],
        },
    ] {
        for d in [
            block(vec![member(vec![ctor(vec![field.clone()])])]),
            stream(vec![field.clone()]),
        ] {
            assert_eq!(env.check_decl(&d, GAS).unwrap_err(), Error::InvalidBlock)
        }
    }
    let mutual = block(vec![
        member(vec![ctor(vec![Plain(pi(con(1), nat()))])]),
        member(vec![]),
    ]);
    assert_eq!(
        env.check_decl(&mutual, GAS).unwrap_err(),
        Error::InvalidBlock
    );
}

#[test]
fn predicativity_includes_recursive_domains_and_mutual_members() {
    let env = Env::default();
    for field in [
        Plain(ty()),
        Plain(Sort(L::constant(1)).expr()),
        Rec {
            member: 0,
            tele: vec![ty()],
            indices: vec![],
        },
    ] {
        for d in [
            block(vec![member(vec![ctor(vec![field.clone()])])]),
            stream(vec![field.clone()]),
        ] {
            assert_eq!(env.check_decl(&d, GAS).unwrap_err(), Error::Level);
        }
    }
    let mut big = member(vec![]);
    big.sort = L::constant(1);
    assert_eq!(
        env.check_decl(&block(vec![member(vec![ctor(vec![rec(1)])]), big]), GAS)
            .unwrap_err(),
        Error::Level
    );
}

#[test]
fn mutual_iota_selects_the_sibling_recursor() {
    let mut env = Env::default();
    // Even, Odd, zero, evenSucc, oddSucc, recEven, recOdd.
    add(
        &mut env,
        block(vec![
            member(vec![ctor(vec![]), ctor(vec![rec(1)])]),
            member(vec![ctor(vec![rec(0)])]),
        ]),
    );
    let step = |i| lam(con(i), lam(nat(), succ(var(0))));
    let two = con(3).app(con(4).app(con(2)));
    let count = poly(5).apps([
        lam(con(0), nat()),
        lam(con(1), nat()),
        zero(),
        step(1),
        step(0),
        two,
    ]);
    eq(&env, count, lit(2));
}

fn vec_decl() -> Decl {
    Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 1,
        params: vec![Sort(L::param(0)).expr()],
        members: vec![IndDecl {
            indices: vec![nat()],
            sort: L::param(0),
            ctors: vec![
                CtorDecl {
                    fields: vec![],
                    result_indices: vec![zero()],
                },
                CtorDecl {
                    fields: vec![
                        Plain(nat()),
                        Plain(var(1)),
                        Rec {
                            member: 0,
                            tele: vec![],
                            indices: vec![var(1)],
                        },
                    ],
                    result_indices: vec![succ(var(2))],
                },
            ],
        }],
    })
}

#[test]
fn indexed_polymorphic_vec_length() {
    let mut env = Env::default();
    add(&mut env, vec_decl());
    let vec = poly(0).app(nat());
    let nil = poly(1).app(nat());
    let cons = poly(2).app(nat());
    let singleton = cons.apps([zero(), lit(7), nil.clone()]);
    assert!(
        env.infer(0, &cons.apps([lit(1), lit(7), nil]), GAS)
            .is_err()
    );
    let m = lam(nat(), lam(vec.app(var(0)), nat()));
    let s = lam(
        nat(),
        lam(nat(), lam(vec.app(var(1)), lam(nat(), succ(var(0))))),
    );
    let rec = Const(3, vec![z(), z()]).expr().apps([nat(), m, zero(), s]);
    eq(&env, rec.app(lit(1)).app(singleton.clone()), lit(1));
    assert_eq!(
        env.infer(0, &rec.app(zero()).app(singleton), GAS),
        Err(Error::Mismatch)
    );
}

#[test]
fn infinitary_tree_ih_is_a_function() {
    let mut env = Env::default();
    let branch = Rec {
        member: 0,
        tele: vec![nat()],
        indices: vec![],
    };
    add(
        &mut env,
        block(vec![member(vec![ctor(vec![]), ctor(vec![branch])])]),
    );
    let tree = con(2).app(lam(nat(), con(1)));
    let step = lam(
        pi(nat(), con(0)),
        lam(pi(nat(), nat()), succ(var(0).app(zero()))),
    );
    eq(
        &env,
        poly(3).apps([lam(con(0), nat()), zero(), step, tree]),
        lit(1),
    );
}

#[test]
fn stream_observations_only_no_eta_or_open_unfolding() {
    let mut env = Env::default();
    add(&mut env, stream(vec![Plain(nat()), rec(0)]));
    let builder = poly(3).apps([nat(), lam(nat(), var(0)), lam(nat(), succ(var(0)))]);
    let open = lam(nat(), builder.app(var(0)));
    assert_eq!(env.whnf(0, &open, 500), Ok(open));
    add(&mut env, axiom(nat()));
    let neutral = builder.app(con(4));
    assert_eq!(env.whnf(0, &neutral, 500), Ok(neutral.clone()));
    eq(&env, con(1).app(con(2).app(neutral)), succ(con(4)));
    let start = builder.app(zero());
    eq(
        &env,
        con(1).app(con(2).app(con(2).app(start.clone()))),
        lit(2),
    );
    let copy = poly(3).apps([con(0), con(1), con(2), start.clone()]);
    assert_eq!(env.def_eq(0, &start, &copy, GAS), Ok(false));
}

#[test]
fn indexed_observation_with_a_function_telescope() {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::CoInd(CoIndDecl {
            univ_params: 0,
            params: vec![ty()],
            indices: vec![nat()],
            sort: z(),
            fields: vec![
                Plain(var(1)),
                Rec {
                    member: 0,
                    tele: vec![nat()],
                    indices: vec![succ(var(0))],
                },
            ],
        }),
    );
    let builder = poly(3).apps([
        nat(),
        lam(nat(), nat()),
        lam(nat(), lam(nat(), var(0))),
        lam(nat(), lam(nat(), lam(nat(), succ(var(1))))),
    ]);
    let root = builder.app(zero()).app(lit(4));
    let next = con(2).apps([nat(), zero(), root, lit(8)]);
    eq(&env, con(1).apps([nat(), lit(9), next]), lit(5));
}

/// S.{u} : Sort u, with next.{u} : S → Unit.{u} → S. The corecursor is S.corec.{u,v}.
fn reacting() -> Env {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::CoInd(CoIndDecl {
            univ_params: 1,
            params: vec![],
            indices: vec![],
            sort: L::param(0),
            fields: vec![Rec { member: 0, tele: vec![Unit(L::param(0)).expr()], indices: vec![] }],
        }),
    );
    env
}
/// next.{at} (S.corec.{ls} Nat (λ n _. n) 0), where the step is for S.{1}.
fn next(at: u64, ls: Vec<L>) -> Expr {
    let step = lam(nat(), lam(Unit(L::constant(1)).expr(), var(1)));
    Const(1, vec![L::constant(at)]).expr().app(Const(2, ls).expr().apps([nat(), step, zero()]))
}

#[test]
fn a_projection_takes_the_levels_of_the_corec() {
    let env = reacting();
    let domain = |t: &Expr| match &*env.checker(0, GAS).whnf(t).unwrap() {
        Lam(a, _) => a.clone(),
        e => panic!("{e:?}"),
    };
    let ls = vec![L::constant(1), z()];
    let typed = next(1, ls.clone());
    env.infer(0, &typed, GAS).unwrap();
    assert_eq!(domain(&typed), Unit(L::constant(1)).expr());
    // Not well typed, so only this reduction can tell the two levels apart.
    let mixed = next(2, ls);
    assert_eq!(env.infer(0, &mixed, GAS), Err(Error::Mismatch));
    assert_eq!(domain(&mixed), Unit(L::constant(1)).expr());
}

#[test]
fn a_corec_without_levels_is_refused() {
    let mut env = reacting();
    let bad = next(1, vec![]);
    assert_eq!(env.infer(0, &bad, GAS), Err(Error::Level));
    assert_eq!(env.whnf(0, &bad, GAS), Err(Error::Level));
    assert_eq!(env.def_eq(0, &bad, &bad, GAS), Err(Error::Level));
    let ty = Pi(Unit(L::constant(1)).expr(), Const(0, vec![L::constant(1)]).expr()).expr();
    assert_eq!(env.add(&def(ty, bad.clone()), GAS), Err(Error::Level));
    // Type checking comes first in all of these. Reduction alone refuses it too.
    assert_eq!(env.checker(0, GAS).whnf(&bad), Err(Error::Level));
}

#[test]
fn fuel_failure_is_atomic_even_during_signature_generation() {
    for d in [vec_decl(), stream(vec![Plain(nat()), rec(0)])] {
        let mut env = Env::default();
        for gas in 0..=GAS {
            match env.add(&d, gas) {
                Err(Error::Fuel) => assert!(env.is_empty()),
                Ok(ids) => {
                    assert_eq!(ids, 0..4);
                    break;
                }
                Err(e) => panic!("{e:?}"),
            }
        }
        assert_eq!(env.len(), 4);
        assert_eq!(env.add(&def(nat(), zero()), 1), Err(Error::Fuel));
        assert_eq!(env.len(), 4);
        assert_eq!(env.infer(0, &con(4), GAS), Err(Error::Unknown(4)));
    }
}

#[test]
fn flat_wire_round_trip_replay_and_malformed_inputs() {
    let ds = [
        vec_decl(),
        stream(vec![Plain(nat()), rec(0)]),
        axiom(nat()),
        def(nat(), con(8)),
    ];
    let bytes = wire::encode(&ds).unwrap();
    let decoded = wire::decode(&bytes).unwrap();
    assert_eq!(decoded, ds);
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    eq(&env, con(9), con(8));
    for end in 0..bytes.len() {
        assert!(wire::decode(&bytes[..end]).is_err())
    }
    let mut extra = bytes;
    extra.push(0);
    assert!(wire::decode(&extra).is_err());
    // First node cannot reference itself.
    assert!(wire::decode(b"K1\0\x02\x01\0\0\0\x09\0\0\0\0\0\0\0\0").is_err());
}

#[test]
fn nominal_equality_also_requires_a_variable_endpoint() {
    // Eq A a : A -> Type with one constructor at index a.
    let mut env = Env::default();
    add(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![ty(), var(0)],
            members: vec![IndDecl {
                indices: vec![var(1)],
                sort: z(),
                ctors: vec![CtorDecl {
                    fields: vec![],
                    result_indices: vec![var(0)],
                }],
            }],
        }),
    );
    let family = con(0).apps([nat(), zero()]);
    let refl = con(1).apps([nat(), zero()]);
    let rec = poly(2).apps([nat(), zero()]);
    let motive = lam(nat(), lam(family.app(var(0)), nat()));
    eq(
        &env,
        rec.apps([motive, lit(42), zero(), refl.clone()]),
        lit(42),
    );
    let loops = family.app(zero());
    add(&mut env, axiom(loops.clone()));
    let k = lam(
        nat(),
        lam(
            loops.clone(),
            Id(loops.clone(), refl.clone(), var(0)).expr(),
        ),
    );
    let bad = rec.apps([k, Refl(loops, refl).expr(), zero(), con(3)]);
    assert_eq!(env.infer(0, &bad, GAS), Err(Error::Mismatch));
}

#[test]
fn checked_list_length_and_computation_lemma() {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![ty()],
            members: vec![member(vec![
                ctor(vec![]),
                ctor(vec![Plain(var(0)), rec(0)]),
            ])],
        }),
    );
    let list = |a| con(0).app(a);
    let length_ty = pi(ty(), pi(list(var(0)), nat()));
    let motive = lam(list(var(0)), nat());
    let step = lam(var(0), lam(list(var(1)), lam(nat(), succ(var(0)))));
    let length = lam(ty(), poly(3).apps([var(0), motive, zero(), step]));
    add(&mut env, def(length_ty, length));
    let xs = con(2).apps([nat(), lit(17), con(1).app(nat())]);
    let lhs = con(4).apps([nat(), xs]);
    add(
        &mut env,
        def(Id(nat(), lhs, lit(1)).expr(), Refl(nat(), lit(1)).expr()),
    );
}

#[test]
fn large_elimination_and_saturated_spine_with_extra_arguments() {
    let mut env = Env::default();
    add(
        &mut env,
        block(vec![member(vec![ctor(vec![]), ctor(vec![])])]),
    );
    let rec = Const(3, vec![L::constant(1)]).expr();
    eq(
        &env,
        rec.apps([lam(con(0), ty()), nat(), Unit(z()).expr(), con(1)]),
        nat(),
    );
    let f = poly(3).apps([
        lam(con(0), pi(nat(), nat())),
        lam(nat(), zero()),
        lam(nat(), var(0)),
        con(2),
    ]);
    eq(&env, f.app(lit(12)), lit(12));
}

#[test]
fn recursive_child_cannot_be_inspected_by_a_later_field_or_index() {
    let mut env = Env::default();
    let dependent = Plain(Id(nat(), var(0), zero()).expr());
    let d = block(vec![member(vec![ctor(vec![rec(0), dependent])])]);
    assert_eq!(env.add(&d, GAS), Err(Error::InvalidBlock));
    let d = block(vec![IndDecl {
        indices: vec![nat()],
        sort: z(),
        ctors: vec![CtorDecl {
            fields: vec![Rec {
                member: 0,
                tele: vec![],
                indices: vec![zero()],
            }],
            result_indices: vec![var(0)],
        }],
    }]);
    assert_eq!(env.add(&d, GAS), Err(Error::InvalidBlock));
    assert!(env.is_empty());
}

#[test]
fn out_of_scope_indices_and_future_ids_do_not_publish_a_partial_block() {
    let mut env = Env::default();
    let d = block(vec![IndDecl {
        indices: vec![nat()],
        sort: z(),
        ctors: vec![CtorDecl {
            fields: vec![],
            result_indices: vec![var(0)],
        }],
    }]);
    assert_eq!(env.add(&d, GAS), Err(Error::Unbound(0)));
    let d = stream(vec![Plain(nat()), Plain(con(1))]);
    assert_eq!(env.add(&d, GAS), Err(Error::InvalidBlock));
    assert_eq!(env.add(&def(nat(), con(0)), GAS), Err(Error::Unknown(0)));
    assert!(env.is_empty());
}

#[test]
fn depth_is_independent_of_fuel() {
    let mut env = Env::default();
    let deep = (0..200).fold(zero(), |x, _| succ(x));
    assert_eq!(env.add(&def(nat(), deep), GAS), Err(Error::Depth));
    let wide = block(vec![member(vec![ctor(vec![]); 500])]);
    assert_eq!(env.add(&wide, GAS), Err(Error::Depth));
    assert!(env.is_empty())
}

#[test]
fn strict_empty_elimination_and_unsquashing() {
    let mut env = Env::default();
    let empty = Empty(z()).expr();
    let strict = SEmpty(z()).expr();
    add(&mut env, axiom(empty.clone()));
    add(&mut env, axiom(strict.clone()));
    let absurd = ElimEmpty(lam(empty.clone(), nat()), con(0)).expr();
    let strict_absurd = ElimSEmpty(lam(strict, nat()), con(1)).expr();
    add(&mut env, def(nat(), absurd));
    add(&mut env, def(nat(), strict_absurd));
    let packed = MkSquash(empty, con(0)).expr();
    assert_eq!(env.whnf(0, &UnsquashEmpty(packed).expr(), GAS), Ok(con(0)));
}

fn unit() -> Expr {
    Unit(z()).expr()
}

fn triangle(t: Expr, h: Expr) {
    let mut env = Env::default();
    add(&mut env, axiom(t.clone()));
    add(&mut env, axiom(t));
    let terms = [con(0), con(1), h];
    for a in &terms {
        for b in &terms {
            eq(&env, a.clone(), b.clone())
        }
    }
}

#[test]
fn unit_function_eta_transitive() {
    triangle(pi(nat(), unit()), lam(nat(), Triv(z()).expr()));
}

#[test]
fn sigma_unit_eta_transitive() {
    let t = Sigma(unit(), unit()).expr();
    triangle(
        t.clone(),
        Pair(t, Triv(z()).expr(), Triv(z()).expr()).expr(),
    );
}

#[test]
fn nested_eta_irrelevance() {
    let t = Sigma(pi(nat(), unit()), unit()).expr();
    let pair = Pair(t.clone(), lam(nat(), Triv(z()).expr()), Triv(z()).expr()).expr();
    triangle(pi(nat(), t), lam(nat(), pair));
}

#[test]
fn dependent_beta_preserves_checking() {
    let mut env = Env::default();
    let t = pi(nat(), unit());
    add(&mut env, axiom(t.clone()));
    add(&mut env, axiom(t.clone()));
    add(&mut env, axiom(pi(t, ty())));
    let p = |a| con(2).app(a);
    add(&mut env, axiom(p(con(0))));
    let redex = lam(p(lam(nat(), Triv(z()).expr())), var(0)).app(con(3));
    add(&mut env, def(p(con(1)), redex.clone()));
    let reduct = env.whnf(0, &redex, GAS).unwrap();
    assert_eq!(reduct, con(3));
    add(&mut env, def(p(con(1)), reduct));
}

#[test]
fn conversion_equivalence_small_terms() {
    for cod in [unit(), nat()] {
        let mut env = Env::default();
        let t = pi(nat(), cod.clone());
        add(&mut env, axiom(t.clone()));
        add(&mut env, axiom(t.clone()));
        let mut terms = vec![
            con(0),
            con(1),
            lam(
                nat(),
                if cod == nat() {
                    zero()
                } else {
                    Triv(z()).expr()
                },
            ),
        ];
        for e in terms.clone() {
            terms.push(lam(nat(), e.app(var(0))));
            terms.push(lam(t.clone(), var(0)).app(e));
        }
        let same = |a, b| env.def_eq(0, a, b, GAS).unwrap();
        for a in &terms {
            assert!(same(a, a));
            for b in &terms {
                assert_eq!(same(a, b), same(b, a));
                for c in &terms {
                    assert!(!same(a, b) || !same(b, c) || same(a, c));
                }
            }
        }
    }
}

#[test]
fn relevant_neutrals_remain_distinct() {
    let mut env = Env::default();
    add(&mut env, stream(vec![Plain(unit())]));
    for t in [pi(nat(), nat()), Sigma(nat(), unit()).expr(), con(0)] {
        let id = env.len() as u32;
        add(&mut env, axiom(t.clone()));
        add(&mut env, axiom(t));
        assert_eq!(env.def_eq(0, &con(id), &con(id + 1), GAS), Ok(false));
    }
}

#[test]
fn linear_neutral_spine() {
    let mut env = Env::default();
    let n = 100;
    add(&mut env, axiom((0..n).fold(nat(), |t, _| pi(nat(), t))));
    let spine = |x| con(0).apps(vec![x; n]);
    // Isolate conversion from the cost of checking both terms.
    let mut c = env.checker(0, 10 * n as u64);
    assert_eq!(c.equal(&spine(zero()), &spine(lit(0)), &nat()), Ok(true));
}

#[test]
fn nat_accumulator_cleanup() {
    // Iterate (rec, x) -> rec (succ x) in the WHNF loop.
    let env = Env::default();
    let t = pi(nat(), nat());
    let step = lam(nat(), lam(t.clone(), lam(nat(), var(1).app(succ(var(0))))));
    let n = 30_000;
    let run = |body, gas| {
        env.whnf(
            0,
            &ElimNat(
                lam(nat(), t.clone()),
                lam(nat(), body),
                step.clone(),
                lit(n),
            )
            .expr()
            .app(zero()),
            gas,
        )
    };
    let result = run(var(0), 10 * GAS).unwrap();
    let mut head = &result;
    for _ in 0..n {
        let Succ(x) = &**head else { panic!() };
        head = x;
    }
    assert_eq!(*head, zero());
    drop(result);
    assert_eq!(run(lit(7), 10 * GAS).unwrap(), lit(7));
    assert!(matches!(run(var(0), 300_000), Err(Error::Fuel)));
}

#[test]
fn wide_level_substitution() {
    for n in [32u16, 256, 1024] {
        let source = L {
            constant: 0,
            params: (0..n).map(|i| (i, 0)).collect(),
        };
        let ids: Vec<_> = (0..n).map(L::param).collect();
        assert_eq!(source.subst(&ids).unwrap(), source);
        let overlap: Vec<_> = (0..n)
            .map(|i| L::param(i).max(&L::param((i + 1) % n)))
            .collect();
        assert_eq!(source.subst(&overlap).unwrap(), source);
        let collision: Vec<_> = (0..n)
            .map(|i| L {
                constant: i.into(),
                params: vec![(60000, i.into())],
            })
            .collect();
        assert_eq!(source.subst(&collision).unwrap(), collision[n as usize - 1]);
        let term = Sort(source.clone()).expr();
        let cost = 1 + 3 * u64::from(n);
        assert_eq!(Fuel::new(cost).levels(&term, &ids), Ok(term.clone()));
        assert_eq!(Fuel::new(cost - 1).levels(&term, &ids), Err(Error::Fuel));
        assert_eq!(
            Fuel::new(20).levels(&Sort(L::param(0)).expr(), &[source]),
            Err(Error::Fuel)
        );
    }
}

#[test]
fn numeric_level_substitution() {
    fn eval(l: &L, v: &[u64]) -> u64 {
        l.offsets()
            .iter()
            .fold(l.floor(), |a, &(i, k)| a.max(v[i as usize] + k))
    }
    let p = L::param(0);
    let q = L::param(1);
    let levels = [
        z(),
        L::constant(3),
        p.clone(),
        q.clone(),
        p.succ().unwrap().max(&q),
    ];
    for l in &levels {
        for a in &levels {
            for b in &levels {
                let result = l.subst(&[a.clone(), b.clone()]).unwrap();
                for v in [[0, 0], [1, 7], [9, 2]] {
                    assert_eq!(eval(&result, &v), eval(l, &[eval(a, &v), eval(b, &v)]));
                }
            }
        }
    }
}

#[test]
fn wire_limits_and_replay() {
    use wire::{Limits, encode, replay};
    let decl = Decl::Axiom {
        univ_params: 1,
        ty: Unit(L::param(0)).expr(),
    };
    let bytes = encode(&[decl.clone(), decl]).unwrap();
    let limits = Limits {
        nodes: 1,
        elements: 3,
        offsets: 1,
        declarations: 2,
        fuel: 4,
    };
    assert_eq!(replay(&bytes, limits).unwrap().len(), 2);
    for small in [
        Limits { nodes: 0, ..limits },
        Limits {
            elements: 2,
            ..limits
        },
        Limits {
            offsets: 0,
            ..limits
        },
        Limits {
            declarations: 1,
            ..limits
        },
    ] {
        assert!(matches!(replay(&bytes, small), Err(Error::Wire)));
    }
    assert!(matches!(
        replay(&bytes, Limits { fuel: 3, ..limits }),
        Err(Error::Fuel)
    ));
    for (decl, error) in [
        (axiom(Unit(L::param(0)).expr()), Error::Level),
        (def(nat(), Triv(z()).expr()), Error::Mismatch),
        (
            block(vec![member(vec![ctor(vec![Plain(pi(con(0), nat()))])])]),
            Error::InvalidBlock,
        ),
    ] {
        let bytes = encode(&[decl]).unwrap();
        assert!(wire::decode(&bytes).is_ok());
        assert_eq!(replay(&bytes, Limits::default()).unwrap_err(), error);
    }
}

#[test]
fn wire_bad_headers_tags_counts_and_offsets() {
    let bytes = wire::encode(&[axiom(nat())]).unwrap();
    for i in [0, 3, 8, 13] {
        let mut bad = bytes.clone();
        bad[i] = 255;
        assert_eq!(wire::decode(&bad), Err(Error::Wire));
    }
    for i in [4, 9] {
        let mut bad = bytes.clone();
        bad[i..i + 4].copy_from_slice(&2u32.to_le_bytes());
        assert!(wire::decode(&bad).is_err());
    }
    for params in [vec![(0, 0), (0, 0)], vec![(1, 0), (0, 0)]] {
        let bytes = wire::encode(&[axiom(
            Sort(L {
                constant: 0,
                params,
            })
            .expr(),
        )])
        .unwrap();
        assert_eq!(wire::decode(&bytes), Err(Error::Level));
    }
}

#[test]
fn wire_shared_dag_depth() {
    // Both children point back to the same node. Check longest path without unfolding.
    let n = nesting::limit() as u32;
    for count in [n, n + 1] {
        let mut bytes = b"K1\0\x02".to_vec();
        bytes.extend(count.to_le_bytes());
        bytes.push(25);
        for i in 0..count - 1 {
            bytes.push(5);
            bytes.extend(i.to_le_bytes());
            bytes.extend(i.to_le_bytes());
        }
        bytes.extend(0u32.to_le_bytes());
        assert_eq!(wire::decode(&bytes).is_ok(), count == n);
    }
}

#[test]
fn large_uniform_parameters_allow_small_dependent_indices() {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![ty()],
            members: vec![IndDecl {
                indices: vec![var(0)],
                ..member(vec![])
            }],
        }),
    );
    add(
        &mut env,
        Decl::CoInd(CoIndDecl {
            univ_params: 0,
            params: vec![ty()],
            indices: vec![var(0)],
            sort: z(),
            fields: vec![Plain(nat())],
        }),
    );
}

fn reject_large_index(d: Decl) {
    let mut env = Env::default();
    add(&mut env, axiom(nat()));
    assert_eq!(env.add(&d, GAS), Err(Error::Level));
    assert_eq!(env.len(), 1);
    assert_eq!(env.infer(0, &con(0), GAS), Ok(nat()));
}

#[test]
fn empty_inductive_rejects_large_index() {
    reject_large_index(block(vec![IndDecl {
        indices: vec![ty()],
        ..member(vec![])
    }]));
}

#[test]
fn second_index_depends_on_first_and_parameter() {
    // (P : Nat -> Sort 1) (n : Nat) (x : P n)
    let family = |sort| {
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![pi(nat(), Sort(L::constant(1)).expr())],
            members: vec![IndDecl {
                indices: vec![nat(), var(1).app(var(0))],
                sort,
                ctors: vec![],
            }],
        })
    };
    add(&mut Env::default(), family(L::constant(1)));
    reject_large_index(family(z()));
}

#[test]
fn mutual_index_bound_uses_each_member_sort_atomically() {
    let indexed = |sort| IndDecl {
        indices: vec![ty()],
        sort,
        ctors: vec![],
    };
    reject_large_index(block(vec![indexed(L::constant(1)), indexed(z())]));
}

#[test]
fn coinductive_rejects_large_index() {
    reject_large_index(Decl::CoInd(CoIndDecl {
        univ_params: 0,
        params: vec![],
        indices: vec![ty()],
        sort: z(),
        fields: vec![Plain(nat())],
    }));
}

#[test]
fn incomparable_index_and_family_levels_are_rejected() {
    let params = vec![Sort(L::param(0)).expr()];
    reject_large_index(Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 2,
        params: params.clone(),
        members: vec![IndDecl {
            indices: vec![var(0)],
            sort: L::param(1),
            ctors: vec![],
        }],
    }));
    reject_large_index(Decl::CoInd(CoIndDecl {
        univ_params: 2,
        params,
        indices: vec![var(0)],
        sort: L::param(1),
        fields: vec![],
    }));
}

#[test]
fn maximal_variable_is_unbound() {
    let env = Env::default();
    assert_eq!(
        env.infer(0, &Var(u32::MAX).expr(), GAS),
        Err(Error::Unbound(u32::MAX))
    );
}

#[test]
fn atom_conversion_at_fuel_and_depth_limits() {
    let mut env = Env::default();
    env.check_decl(&def(nat(), zero()), 4).unwrap();
    assert_eq!(
        env.check_decl(&def(nat(), zero()), 3).unwrap_err(),
        Error::Fuel
    );
    add(&mut env, axiom(nat()));
    let body = (0..159).fold(con(0), |x, _| succ(x));
    env.check_decl(&def(nat(), body.clone()), GAS).unwrap();
    assert_eq!(
        env.check_decl(&def(nat(), succ(body)), GAS).unwrap_err(),
        Error::Depth
    );
}

include!("eta_tests.rs");

#[test]
fn wire_shares_independently_allocated_subtrees() {
    let a = succ(zero());
    let b = succ(zero());
    assert!(!std::ptr::eq(&*a, &*b));
    let bytes = wire::encode(&[def(nat(), a), def(nat(), b)]).unwrap();
    assert_eq!(u32::from_le_bytes(bytes[4..8].try_into().unwrap()), 3);
    let ds = wire::decode(&bytes).unwrap();
    let [Decl::Def { body: x, .. }, Decl::Def { body: y, .. }] = &ds[..] else { panic!() };
    assert!(std::ptr::eq(&**x, &**y));
}

/// Two equal terms that were built apart, each with a lot of sharing inside.
/// As trees they have 2^100 nodes, so they can't be compared part by part.
#[test]
fn wire_writes_equal_terms_from_two_places() {
    let tower = || (0..100).fold(nat(), |t, _| Sigma(t.clone(), t).expr());
    let once = wire::encode(&[axiom(tower())]).unwrap();
    let twice = wire::encode(&[axiom(tower()), axiom(tower())]).unwrap();
    assert_eq!(twice[4..8], once[4..8]);
    assert_eq!(wire::decode(&twice).unwrap().len(), 2);
}

#[test]
fn eta_wire_v2() {
    let ds = [structure(vec![Plain(nat())])];
    let mut bytes = wire::encode(&ds).unwrap();
    assert!(bytes.starts_with(b"K1\0\x02"));
    assert_eq!(wire::decode(&bytes).unwrap(), ds);
    let env = wire::replay(&bytes, Default::default()).unwrap();
    assert!(matches!(env.decl(2).unwrap().kind, Kind::StructProj { ctor: 1, params: 0, field: 0 }));
    for i in 0..bytes.len() { assert!(wire::decode(&bytes[..i]).is_err()); }
    bytes[3] = 1;
    assert!(wire::decode(&bytes).is_err());
}

#[test]
fn elim_nat_ignores_expanding_step_at_zero() {
    let env = Env::default();
    let motive = lam(nat(), nat());
    let ty = pi(nat(), pi(nat(), nat()));
    let step = ElimNat(lam(nat(), ty.clone()), lam(nat(), lam(nat(), var(0))),
        lam(nat(), lam(ty, var(0))), lit(100_000)).expr();
    assert_eq!(env.whnf(0, &step, 2000), Err(Error::Fuel));
    let e = ElimNat(motive, lit(7), step, lit(0)).expr();
    assert_eq!(env.whnf(0, &e, 2000), Ok(lit(7)));
}

#[test]
fn empty_eliminators_skip_proof_inference() {
    let mut env = Env::default();
    for (i, (domain, elim)) in [(Empty(z()), ElimEmpty as fn(Expr, Expr) -> Node),
                                (SEmpty(z()), ElimSEmpty)].into_iter().enumerate() {
        let t = domain.expr();
        add(&mut env, axiom(t.clone()));
        let p = con(i as u32);
        let expensive = (0..40).fold(p.clone(), |a, _| lam(t.clone(), var(0)).app(a));
        let m = lam(t, nat());
        let a = elim(m.clone(), expensive).expr();
        let b = elim(m, p).expr();
        assert_eq!(env.def_eq(0, &a, &b, GAS), Ok(true));
        assert_eq!(env.checker(0, 100).equal(&a, &b, &nat()), Ok(true));
    }
}

#[test]
fn a_vacant_id_is_unknown_until_it_is_filled() {
    let axiom = |ty: Expr| Decl::Axiom { univ_params: 0, ty };
    let alias = |id| Decl::Def { univ_params: 0, ty: Nat.expr(), body: Const(id, vec![]).expr(), reducible: true };
    let mut env = Env::default();
    env.leave(2);
    assert_eq!(env.add(&alias(0), GAS), Err(Error::Unknown(0)));
    // An entry sees the IDs before its own, and not itself or a later one.
    assert_eq!(env.add(&axiom(Nat.expr()), GAS), Ok(2..3));
    for id in [1, 2] { assert_eq!(env.fill(1, &alias(id), GAS), Err(Error::Unknown(id))); }
    assert_eq!(env.fill(0, &axiom(Nat.expr()), GAS), Ok(0..1));
    assert_eq!(env.fill(1, &alias(0), GAS), Ok(1..2));
    assert_eq!(env.fill(1, &axiom(Nat.expr()), GAS), Err(Error::InvalidBlock));
    assert_eq!(env.len(), 3);
    assert_eq!(env.def_eq(0, &Const(0, vec![]).expr(), &Const(1, vec![]).expr(), GAS), Ok(true));
    // The last one may be filled too, with nothing after it.
    env.leave(4);
    assert_eq!(env.fill(3, &alias(1), GAS), Ok(3..4));
}

#[test]
fn unfolding_exposes_the_same_recursor_before_it_needs_the_scrutinee() {
    let mut env = Env::default();
    // 0 Bit, 1 off, 2 on, 3 rec. The test counts down to off.
    add(&mut env, block(vec![member(vec![ctor(vec![]), ctor(vec![])])]));
    let delayed = |n: Expr| ElimNat(lam(nat(), con(0)), con(1), lam(nat(), lam(con(0), var(0))), n).expr();
    let choose = |n: Expr, v: Expr| poly(3).apps([lam(con(0), nat()), v, lit(9), delayed(n)]);
    let (m, n) = collision(NatLit(0));
    add(&mut env, def(pi(nat(), nat()), lam(nat(), choose(var(0), lit(m)))));
    let call = |k| con(4).app(lit(k));
    assert_eq!(env.def_eq(0, &call(100_000), &choose(lit(100_000), lit(m)), 5_000), Ok(true));
    // A different branch with the same hash must still be told apart.
    assert_eq!(env.def_eq(0, &call(2), &choose(lit(2), lit(n)), GAS), Ok(false));
}

#[test]
fn equal_spellings_with_universes_are_not_evaluated() {
    let mut env = Env::default();
    // `count.{u}` counts its argument down while mentioning `u` in its step body.
    let step = lam(nat(), lam(nat(), lam(Unit(L::param(0)).expr(), succ(var(1))).app(Triv(L::param(0)).expr())));
    let count = lam(nat(), ElimNat(lam(nat(), nat()), zero(), step, var(0)).expr());
    add(&mut env, Decl::Def { univ_params: 1, ty: pi(nat(), nat()), body: count, reducible: true });
    add(&mut env, axiom(pi(nat(), ty())));
    let at = |level: L| con(1).app(Const(0, vec![level]).expr().app(lit(100_000)));
    assert_eq!(env.def_eq(0, &at(z()), &at(z()), 200), Ok(true));
    // Another universe is another spelling, so this has to count.
    assert_eq!(env.def_eq(0, &at(z()), &at(L::constant(1)), 200), Err(Error::Fuel));
}

/// Two numbers that give a node of this kind the same hash, where the number is
/// what it starts with. Such a pair takes a few seconds to find, so whoever
/// writes a false proof can have one.
fn collision(kind: Node) -> (u64, u64) {
    let mut h = crate::hash::Fixed::default();
    std::hash::Hash::hash(&std::mem::discriminant(&kind), &mut h);
    let s = std::hash::Hasher::finish(&h) ^ 0x2d35_8dcc_aa6c_78a5;
    (s ^ 0x6c36_1271_f6cc_ee7c, s ^ 0x4aae_7ae8_d866_38a2)
}

/// Equal hashes decide nothing. Every kind of term is compared part by part,
/// each part with its own counterpart. Here all hashes are the same.
#[test]
fn terms_with_equal_hashes_are_told_apart() {
    let expr = |node: Node| Expr::forged(node, 0);
    let one: [fn(Expr) -> Node; 5] = [Fst, Snd, Squash, UnsquashEmpty, Succ];
    let two: [fn(Expr, Expr) -> Node; 9] = [Pi, Lam, Sigma, App, Refl, SRefl, MkSquash, ElimEmpty, ElimSEmpty];
    let three: [fn(Expr, Expr, Expr) -> Node; 5] = [Pair, Id, SEq, J, ElimSquash];
    // Each place of each kind holds one of two terms.
    let pick = |bits: usize, i: usize| lit((bits >> i & 1) as u64);
    let mut terms = vec![];
    for f in one { terms.extend((0..2).map(|k| expr(f(pick(k, 0))))) }
    for f in two { terms.extend((0..4).map(|k| expr(f(pick(k, 0), pick(k, 1))))) }
    for f in three { terms.extend((0..8).map(|k| expr(f(pick(k, 0), pick(k, 1), pick(k, 2))))) }
    terms.extend((0..16).map(|k| expr(ElimNat(pick(k, 0), pick(k, 1), pick(k, 2), pick(k, 3)))));
    let levels = [z(), L::constant(1), L::param(0), L::param(1), L::param(0).succ().unwrap()];
    for l in &levels {
        terms.extend([Sort, Unit, Triv, Empty, SEmpty].map(|f| expr(f(l.clone()))));
        for r in &levels { terms.extend((0..2).map(|i| expr(Const(i, vec![l.clone(), r.clone()])))) }
        terms.extend((0..2).map(|i| expr(Const(i, vec![l.clone()]))));
    }
    terms.extend([Var(0), Var(1), Nat, Zero, NatLit(1), NatBig(vec![0, 1]), NatBig(vec![1, 1])].map(expr));
    let env = Env::default();
    let same = |x: &Expr, y: &Expr| env.checker(9, GAS).same(x, y).unwrap();
    for (i, x) in terms.iter().enumerate() {
        for (j, y) in terms.iter().enumerate() {
            if i == j { continue }
            assert!(!same(x, y), "{x:?} and {y:?}");
            // As a part of another term, too.
            assert!(!same(&expr(App(nat(), x.clone())), &expr(App(nat(), y.clone()))), "{x:?} and {y:?}");
        }
    }
}

/// Terms with more parts than the kernel looks at are not taken for equal,
/// wherever they differ.
#[test]
fn a_long_term_is_not_cut_short() {
    let (m, n) = collision(NatLit(0));
    let env = Env::default();
    let grow: [fn(Expr) -> Expr; 3] = [|e| App(e, Zero.expr()).expr(), |e| App(Zero.expr(), e).expr(), |e| Succ(e).expr()];
    for f in grow {
        let long = |k: u64, size: usize| (0..size).fold(lit(k), |e, _| f(e));
        for size in [10, 1000, 2047, 2048, 2049, 4094, 4095, 4096, 4097, 9000] {
            let mut c = env.checker(0, GAS);
            assert_eq!(long(m, size).structural_hash(), long(n, size).structural_hash());
            assert_eq!(c.same(&long(m, size), &long(n, size)), Ok(false), "{size}");
            // A yes may be missed there. A no costs no more than the limit.
            if size < 2000 { assert_eq!(c.same(&long(m, size), &long(m, size)), Ok(true)) }
            assert!(c.f.remaining() >= GAS - 2 * 4096);
        }
    }
}

/// Statements about two numbers that are true if the numbers are equal, in each
/// place where the kernel compares. Two numbers with the same hash prove none.
#[test]
fn equal_hashes_prove_nothing_false() {
    let mut env = Env::default();
    add(&mut env, axiom(pi(nat(), ty()))); // 0: P
    let p = |n: u64| con(0).app(lit(n));
    let equation = |t: Expr, x: Expr, y: Expr| def(Id(t.clone(), x.clone(), y).expr(), Refl(t, x).expr());
    let into = |x: Expr, y: Expr| def(pi(x.clone(), y), lam(x, var(0)));
    let pair = |m: u64, n: u64| Pair(Sigma(nat(), nat()).expr(), lit(m), lit(n)).expr();
    let sort = |n: u64| Sort(L::constant(n)).expr();
    type Claim<'a> = &'a dyn Fn(u64, u64) -> Decl;
    let claims: [(Node, Claim); 9] = [
        (NatLit(0), &|m, n| equation(nat(), lit(m), lit(n))),
        (NatLit(0), &|m, n| equation(nat(), succ(lit(m)), succ(lit(n)))),
        (NatLit(0), &|m, n| equation(Sigma(nat(), nat()).expr(), pair(m, n), pair(n, m))),
        (NatLit(0), &|m, n| equation(ty(), Id(nat(), lit(m), lit(m)).expr(), Id(nat(), lit(m), lit(n)).expr())),
        (NatLit(0), &|m, n| equation(pi(nat(), nat()), lam(nat(), lit(m)), lam(nat(), lit(n)))),
        (NatLit(0), &|m, n| into(p(m), p(n))),
        (NatLit(0), &|m, n| into(Squash(p(m)).expr(), Squash(p(n)).expr())),
        (NatLit(0), &|m, n| into(pi(p(m), nat()), pi(p(n), nat()))),
        (Sort(z()), &|m, n| into(sort(m), sort(n))),
    ];
    for (i, (kind, claim)) in claims.into_iter().enumerate() {
        let node = if matches!(kind, Sort(_)) { sort } else { lit };
        let (m, n) = collision(kind);
        assert!(m != n && node(m).structural_hash() == node(n).structural_hash());
        assert!(env.check_decl(&claim(m, m), GAS).is_ok(), "{i}");
        assert_eq!(env.check_decl(&claim(m, n), GAS).err(), Some(Error::Mismatch), "{i}");
    }
}

/// Two terms that differ in one place, for each place that is easy to forget.
/// The hash on top is forged, so the comparison has to find the place itself.
#[test]
fn a_difference_in_one_place_is_found() {
    let mut env = Env::default();
    add(&mut env, axiom(pi(nat(), pi(nat(), pi(nat(), ty()))))); // 0: a type about three numbers
    add(&mut env, Decl::Axiom { univ_params: 1, ty: Sort(L::param(0).succ().unwrap()).expr() }); // 1: a type in each universe
    let p = |x: Expr, y: Expr, z: Expr| con(0).apps([x, y, z]);
    let id = |x: Expr, y: Expr| Id(nat(), x, y).expr();
    let level = |l: L| Const(1, vec![l]).expr();
    let into = |x: Expr, y: Expr| def(pi(x.clone(), y), lam(x, var(0)));
    let three = |t: Expr| (0..3).fold(t, |t, _| pi(nat(), t));
    let count = |motive: Expr, n: Expr| ElimNat(motive, nat(), lam(nat(), lam(ty(), var(0))), n).expr();
    // Each is a pair of types. No function goes from one to the other by itself.
    let types: Vec<(&str, Expr, Expr)> = vec![
        ("a universe", pi(nat(), level(z())), pi(nat(), level(L::constant(1)))),
        ("a universe below a sort", pi(level(z()), Sort(z()).expr()), pi(level(z()), Sort(L::constant(1)).expr())),
        ("a variable under three binders", three(p(var(2), var(1), var(0))), three(p(var(2), var(2), var(0)))),
        ("a variable under three binders and a sum", three(Sigma(nat(), p(var(3), var(1), var(0))).expr()), three(Sigma(nat(), p(var(2), var(1), var(0))).expr())),
        ("the third part of an equation", three(id(var(2), var(1))), three(id(var(2), var(0)))),
        ("the second part of an equation", three(id(var(2), var(1))), three(id(var(0), var(1)))),
        ("a type in bars", three(Squash(p(var(0), var(1), var(2))).expr()), three(Squash(p(var(0), var(1), var(1))).expr())),
    ];
    for (what, x, y) in &types {
        assert_eq!(env.checker(9, GAS).same(&forge(x), &forge(y)), Ok(false), "{what}");
        assert_eq!(env.checker(9, GAS).same(&forge(x), &forge(&copy(x))), Ok(true), "{what}");
        for (x, y) in [(x, y), (y, x)] {
            assert_eq!(env.check_decl(&into(x.clone(), y.clone()), GAS).err(), Some(Error::Mismatch), "{what}");
            assert!(env.check_decl(&into(x.clone(), copy(x)), GAS).is_ok(), "{what}");
        }
    }
    // Written differently, but equal by the other rules: a no isn't the last word.
    let computes = App(lam(nat(), nat()), zero()).expr();
    let proof = |n: u64| MkSquash(nat(), lit(n)).expr();
    let about = |x: Expr| Id(Squash(nat()).expr(), x.clone(), x).expr();
    let equal: Vec<(&str, Expr, Expr)> = vec![
        ("the type of a λ", lam(nat(), succ(var(0))), lam(computes.clone(), succ(var(0)))),
        ("the motive of a recursor", count(lam(nat(), ty()), lit(2)), count(lam(computes, ty()), lit(2))),
        ("a proof in bars", about(proof(1)), about(proof(2))),
    ];
    for (what, x, y) in &equal {
        assert_eq!(env.checker(9, GAS).same(&forge(x), &forge(y)), Ok(false), "{what}");
        assert_eq!(env.def_eq(0, x, y, GAS), Ok(true), "{what}");
    }
    // The type of a λ and a motive can also make the term another one.
    let open = |motive: Expr| lam(nat(), count(motive, var(0)));
    let wrong = [("the type of a λ", lam(nat(), zero()), lam(ty(), zero())),
        ("the motive of a recursor", open(lam(nat(), ty())), open(lam(nat(), Sort(L::constant(1)).expr())))];
    for (what, x, y) in &wrong {
        assert_eq!(env.checker(9, GAS).same(&forge(x), &forge(y)), Ok(false), "{what}");
        assert_ne!(env.def_eq(0, x, y, GAS), Ok(true), "{what}");
    }
}

/// The same term with a hash that all of them have.
fn forge(e: &Expr) -> Expr { Expr::forged(e.map(&mut (), |_, x, _| Ok(copy(x)), |_, l| Ok(l.clone())).unwrap(), 0) }
/// The same term, sharing nothing.
fn copy(e: &Expr) -> Expr { e.map(&mut (), |_, x, _| Ok(copy(x)), |_, l| Ok(l.clone())).unwrap().expr() }

/// Up to 4,096 parts are compared by their spelling. One more, and the kernel
/// goes the ordinary way, with the same answers.
#[test]
fn a_term_over_the_limit_goes_the_old_way() {
    let env = Env::default();
    // All types, so that each part has one: 4095 parts, and `more` on top.
    fn types(depth: usize, at: &mut usize, odd: usize) -> Expr {
        if depth == 0 {
            *at += 1;
            return if *at == odd { Unit(z()).expr() } else { nat() };
        }
        let left = types(depth - 1, at, odd);
        pi(left, types(depth - 1, at, odd))
    }
    let tree = |more: usize, odd: usize| (0..more).fold(types(11, &mut 0, odd), |t, _| Squash(t).expr());
    fn parts(e: &Expr) -> usize { let mut n = 1; e.map(&mut n, |n, x, _| { *n += parts(x); Ok(x.clone()) }, |_, l| Ok(l.clone())).unwrap(); n }
    for more in [0, 1, 2, 3] {
        let size = 4095 + more;
        assert_eq!(parts(&tree(more, 0)), size);
        let by_spelling = env.checker(0, GAS).same(&tree(more, 0), &tree(more, 0));
        assert_eq!(by_spelling, Ok(size <= 4096), "{size}");
        assert_eq!(env.def_eq(0, &tree(more, 0), &tree(more, 0), GAS), Ok(true), "{size}");
        // One leaf is another type: the first, some in between, and the last.
        for odd in [1, 2, 1000, 1024, 1025, 2047, 2048] {
            assert_eq!(env.checker(0, GAS).same(&forge(&tree(more, 0)), &forge(&tree(more, odd))), Ok(false), "{size} {odd}");
            assert_eq!(env.def_eq(0, &tree(more, 0), &tree(more, odd), GAS), Ok(false), "{size} {odd}");
        }
    }
}

/// Equal spellings are equal only where they mean the same: the same variables,
/// and universes. And a term is typed before it is compared.
#[test]
fn equal_spellings_need_the_same_variables_and_types() {
    let mut env = Env::default();
    add(&mut env, axiom(pi(nat(), ty()))); // 0: P
    let p = |i: usize| con(0).app(var(i));
    // `λ x y (h: P x). h : ∀ x y, P x → P y`. Both types are `P` of a variable.
    let ty_of = |i, j| pi(nat(), pi(nat(), pi(p(i), p(j))));
    let proof = |i| lam(nat(), lam(nat(), lam(p(i), var(0))));
    assert!(env.check_decl(&def(ty_of(1, 2), proof(1)), GAS).is_ok());
    assert_eq!(env.check_decl(&def(ty_of(1, 1), proof(1)), GAS).err(), Some(Error::Mismatch));
    // `h: P x` under one more binder is written `P (var 1)`, which is another `x` there.
    let bad = pi(nat(), pi(p(0), pi(nat(), p(0))));
    assert_eq!(env.check_decl(&def(bad, lam(nat(), lam(p(0), lam(nat(), var(1))))), GAS).err(), Some(Error::Mismatch));
    // Not typed, but the same on both sides.
    let wrong = nat().app(zero());
    assert!(env.check_decl(&def(Id(nat(), wrong.clone(), wrong.clone()).expr(), Refl(nat(), wrong).expr()), GAS).is_err());
    // `Unit.{0}` and `Unit.{1}` are different types, also below a pair.
    let units = |l| Sigma(nat(), Unit(L::constant(l)).expr()).expr();
    let empty = |l| Sigma(nat(), Empty(L::constant(l)).expr()).expr();
    let at = |t: Expr, u: Expr| def(pi(t.clone(), u), lam(t, var(0)));
    for f in [units as fn(u64) -> Expr, empty] {
        assert!(env.check_decl(&at(f(1), f(1)), GAS).is_ok());
        assert_eq!(env.check_decl(&at(f(0), f(1)), GAS).err(), Some(Error::Mismatch));
    }
}

/// Every kind of term is found to be the same as a copy of itself, without
/// evaluating the count to 100,000 in it.
#[test]
fn a_term_is_compared_with_itself_without_evaluating_it() {
    let mut env = Env::default();
    let count = lam(nat(), ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), succ(var(0)))), var(0)).expr());
    add(&mut env, def(pi(nat(), nat()), count));
    add(&mut env, axiom(pi(nat(), ty())));
    let slow = |more: u64| con(0).app(lit(100_000 + more));
    let family = |x: Expr| con(1).app(x);
    let terms: Vec<Box<dyn Fn(u64) -> Expr>> = vec![
        Box::new(|k| succ(slow(k))),
        Box::new(|k| family(succ(succ(slow(k))))),
        Box::new(|k| Pair(Sigma(nat(), nat()).expr(), slow(k), zero()).expr()),
        Box::new(|k| Id(nat(), succ(slow(k)), zero()).expr()),
        Box::new(|k| Squash(family(succ(slow(k)))).expr()),
        Box::new(|k| Sigma(nat(), family(succ(slow(k)))).expr()),
        Box::new(|k| ElimNat(lam(nat(), nat()), succ(slow(k)), lam(nat(), lam(nat(), var(0))), zero()).expr()),
    ];
    for t in &terms { assert_eq!(env.def_eq(0, &t(0), &t(0), 300), Ok(true), "{:?}", t(0)) }
    // Where they differ, it has to count.
    for t in &terms[..4] { assert_eq!(env.def_eq(0, &t(0), &t(1), 300), Err(Error::Fuel)) }
}

/// A step that reads or copies a large number or level pays by its size. A
/// file of 2 MB with one number could otherwise keep a replay busy for hours.
#[test]
fn large_atoms_cost_more_fuel() {
    let big = |words: usize| { let mut n = vec![0; words]; n[words - 1] = 1; NatBig(n).expr() };
    let wide = |params: u16| (0..params).fold(z(), |l, i| l.max(&L::param(i)));
    // Take one off, and drop the result.
    let step = |n: Expr| ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), zero())), n).expr();
    let env = Env::default();
    for (small, large) in [(big(2), big(1600)), (Sort(wide(2)).expr(), Sort(wide(1600)).expr())] {
        assert!(env.infer(1600, &small, 1).is_ok());
        assert_eq!(env.infer(1600, &large, 100), Err(Error::Fuel));
        assert!(env.infer(1600, &large, 101).is_ok());
    }
    let need = |n: Expr| (0..).find(|&gas| env.whnf(0, &step(n.clone()), gas).is_ok()).unwrap();
    // Once to infer the number's type, and once to take one off.
    assert_eq!(need(big(1600)) - need(big(2)), 200);
    // Two equal numbers, each written out.
    assert_eq!(env.def_eq(0, &big(2), &big(2), 20), Ok(true));
    assert_eq!(env.def_eq(0, &big(1600), &big(1600), 200), Err(Error::Fuel));
    assert_eq!(env.def_eq(0, &big(1600), &big(1600), 2000), Ok(true));
}

/// The context of a reduction is checked like everything else.
#[test]
fn reduction_needs_a_context_of_types() {
    let env = Env::default();
    assert_eq!(env.whnf_in(0, &[nat()], &Succ(var(0)).expr(), 1000), Ok(Succ(var(0)).expr()));
    for ctx in [vec![NatLit(0).expr()], vec![nat(), var(0)], vec![Sort(L::param(0)).expr()], vec![var(0)]] {
        assert!(matches!(env.whnf_in(0, &ctx, &nat(), 1000), Err(Error::Mismatch | Error::Expected(_) | Error::Level | Error::Unbound(0))), "{ctx:?}");
    }
}

#[test]
fn draft_assume_refuses_occupied_slots() {
    let mut draft = Draft::default();
    // Add at the end, leave a gap, and fill the vacant slot.
    assert_eq!(draft.assume(0, def(nat(), lit(1))), Ok(()));
    assert_eq!(draft.assume(2, axiom(nat())), Ok(()));
    assert!(draft.is_vacant(1));
    let opaque = Decl::Def {
        univ_params: 0,
        ty: nat(),
        body: lit(2),
        reducible: false,
    };
    assert_eq!(draft.assume(1, opaque.clone()), Ok(()));
    assert_eq!(draft.len(), 3);
    // Occupied slots cannot be overwritten, whether added by `assume` or `add`.
    assert_eq!(draft.add(&def(nat(), lit(3)), GAS), Ok(3..4));
    for id in 0..4 {
        for d in [def(nat(), lit(9)), opaque.clone(), axiom(ty())] {
            assert_eq!(draft.assume(id, d), Err(Error::InvalidBlock), "slot {id}");
        }
    }
    // Original entries remain intact.
    assert_eq!(draft.def_eq(0, &con(0), &lit(1), GAS), Ok(true));
    assert!(matches!(draft.decl(1).unwrap().kind, Kind::Opaque));
    assert!(matches!(draft.decl(2).unwrap().kind, Kind::Axiom));
    assert_eq!(draft.def_eq(0, &con(3), &lit(3), GAS), Ok(true));
    // Unsupported declaration kinds and overflowing IDs are refused without mutating.
    assert_eq!(draft.assume(4, block(vec![member(vec![])])), Err(Error::InvalidBlock));
    assert_eq!(draft.assume(u32::MAX, axiom(nat())), Err(Error::Overflow));
    assert_eq!(draft.len(), 4);
}

#[test]
fn env_to_draft_is_one_way_copy() {
    let mut env = Env::default();
    env.add(&def(nat(), lit(7)), GAS).unwrap();
    let mut draft = env.to_draft();
    assert_eq!(draft.len(), 1);
    assert_eq!(draft.def_eq(0, &con(0), &lit(7), GAS), Ok(true));
    draft.assume(1, axiom(nat())).unwrap();
    assert_eq!(draft.len(), 2);
    assert_eq!(env.len(), 1);
    let owned = Draft::from_env(env);
    assert_eq!(owned.len(), 1);
    assert_eq!(owned.infer(0, &con(0), GAS), Ok(nat()));
}

#[test]
fn same_calls_projection_and_negative_controls() {
    let mut env = Env::default();
    let struct_decl = |fields: Vec<Expr>| Decl::IndBlock(IndBlock {
        eta: true,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: z(),
            ctors: vec![CtorDecl {
                fields: fields.into_iter().map(FieldDecl::Plain).collect(),
                result_indices: vec![],
            }],
        }],
    });
    // 0..5: Box { val: Nat, tag: Nat }
    let box_id = env.add(&struct_decl(vec![nat(), nat()]), GAS).unwrap().start;
    let box_ty = || con(box_id);
    let box_mk = |a: Expr, b: Expr| con(box_id + 1).apps([a, b]);
    let box_val = |x: Expr| con(box_id + 2).app(x);
    let op_ty = || pi(box_ty(), box_ty());
    // Ops { f: Box -> Box, g: Box -> Box }
    let ops_id = env.add(&struct_decl(vec![op_ty(), op_ty()]), GAS).unwrap().start;
    // Super { ops: Ops }
    let super_id = env.add(&struct_decl(vec![con(ops_id)]), GAS).unwrap().start;
    // Polymorphic wrapper defined BEFORE `heavy` (models `RingExpr::value` being older than `CReal::mul`).
    let poly_apply = env.add(&def(
        pi(op_ty(), pi(box_ty(), box_ty())),
        lam(op_ty(), lam(box_ty(), var(1).app(var(0)))),
    ), GAS).unwrap().start;
    // Universe-polymorphic identity function for negative universe control.
    let poly_id = env.add(&Decl::Def {
        univ_params: 1,
        ty: pi(Sort(L::param(0)).expr(), Sort(L::param(0)).expr()),
        body: lam(Sort(L::param(0)).expr(), var(0)),
        reducible: true,
    }, GAS).unwrap().start;
    // Expensive function whose body blows past small fuel if unfolded.
    let big_count = ElimNat(
        lam(nat(), nat()),
        box_val(var(0)),
        lam(nat(), lam(nat(), succ(var(0)))),
        lit(200_000),
    ).expr();
    let heavy_id = env.add(&def(op_ty(), lam(box_ty(), box_mk(big_count, zero()))), GAS).unwrap().start;
    let light_a = env.add(&def(op_ty(), lam(box_ty(), box_mk(zero(), zero()))), GAS).unwrap().start;
    let light_b = env.add(&def(op_ty(), lam(box_ty(), box_mk(lit(1), zero()))), GAS).unwrap().start;
    let inst_ops = env.add(&def(con(ops_id), con(ops_id + 1).apps([con(heavy_id), con(light_b)])), GAS).unwrap().start;
    let inst_super = env.add(&def(con(super_id), con(super_id + 1).app(con(inst_ops))), GAS).unwrap().start;
    let inst_light = env.add(&def(con(ops_id), con(ops_id + 1).apps([con(light_a), con(light_b)])), GAS).unwrap().start;
    let opaque_box = env.add(&axiom(box_ty()), GAS).unwrap().start;

    let proj_super = |x: Expr| con(ops_id + 2).apps([con(super_id + 2).app(con(inst_super)), x]);
    let proj_ops = |x: Expr| con(ops_id + 2).apps([con(inst_ops), x]);
    // 1. Nested superclass projection chain meets `heavy` without unfolding `heavy` or opening `Box`.
    assert_eq!(
        env.def_eq(0, &proj_super(proj_ops(con(opaque_box))), &con(heavy_id).app(con(heavy_id).app(con(opaque_box))), 5_000),
        Ok(true),
    );
    // 2. Older polymorphic caller meets newer `heavy` via `seen_l`/`seen_r` without unfolding `heavy`'s body.
    assert_eq!(
        env.def_eq(0, &con(poly_apply).apps([con(heavy_id), con(opaque_box)]), &con(heavy_id).app(con(opaque_box)), 5_000),
        Ok(true),
    );
    // 3. Negative controls: different heads, different fields, different args, different universes.
    assert_eq!(
        env.def_eq(0, &con(ops_id + 2).apps([con(inst_light), con(opaque_box)]), &con(ops_id + 3).apps([con(inst_light), con(opaque_box)]), GAS),
        Ok(false),
    );
    assert_eq!(
        env.def_eq(0, &con(light_a).app(con(opaque_box)), &con(light_b).app(con(opaque_box)), GAS),
        Ok(false),
    );
    assert_eq!(
        env.def_eq(0, &box_mk(zero(), zero()), &box_mk(lit(1), zero()), GAS),
        Ok(false),
    );
    let u0 = Const(poly_id, vec![L::zero().succ().unwrap()]).expr().app(Sort(L::zero()).expr());
    let u1 = Const(poly_id, vec![L::zero().succ().unwrap().succ().unwrap()]).expr().app(Sort(L::zero().succ().unwrap()).expr());
    assert!(matches!(env.def_eq(0, &u0, &u1, GAS), Ok(false) | Err(Error::Mismatch)));
    // 4. Trial fuel exhaustion falls back cleanly without falsely saying Ok(true).
    assert_eq!(
        env.def_eq(0, &con(heavy_id).app(box_mk(zero(), zero())), &con(heavy_id).app(box_mk(lit(1), zero())), 2_000),
        Err(Error::Fuel),
    );
}

#[test]
fn levels_skips_universe_closed_subterms() {
    let ptr_eq = |a: &Expr, b: &Expr| std::ptr::eq(&**a, &**b);
    let args = [L::constant(3), L::constant(5)];
    let closed_const = Const(7, vec![z(), L::constant(2)]).expr();
    let closed_lam = lam(nat(), closed_const.app(var(0)));
    let closed_pi = pi(Sort(L::constant(1)).expr(), closed_const.app(var(0)));
    let closed_app = closed_lam.app(lit(9));
    for e in [
        nat(),
        zero(),
        lit(5),
        NatBig(vec![0, 1]).expr(),
        var(0),
        Sort(L::constant(2)).expr(),
        Unit(z()).expr(),
        Triv(L::constant(1)).expr(),
        Empty(z()).expr(),
        SEmpty(L::constant(3)).expr(),
        Const(7, vec![]).expr(),
        closed_const,
        closed_lam,
        closed_pi,
        closed_app.clone(),
    ] {
        assert!(!e.has_univ_params(), "{e:?}");
        let out = Fuel::new(0).levels(&e, &args).unwrap();
        assert!(ptr_eq(&e, &out), "{e:?}");
    }
    // In a mixed term, universe-closed children keep their exact allocation.
    let mixed = App(Sort(L::param(0)).expr(), closed_app.clone()).expr();
    assert!(mixed.has_univ_params());
    let out = Fuel::new(GAS).levels(&mixed, &args).unwrap();
    let App(left, right) = &*out else { panic!("{out:?}") };
    assert_eq!(left, &Sort(L::constant(3)).expr());
    assert!(ptr_eq(right, &closed_app));
    // Empty args still skips a term that has universe parameters.
    let open = Sort(L::param(0)).expr();
    assert!(open.has_univ_params());
    let same = Fuel::new(0).levels(&open, &[]).unwrap();
    assert!(ptr_eq(&open, &same));
}

#[test]
fn levels_substitutes_every_node_variant() {
    let p = L::param(0);
    let q = L::constant(4);
    let args = [q.clone()];
    let before = Sort(p.clone()).expr();
    let after = Sort(q.clone()).expr();
    let check = |src: Expr, dst: Expr| {
        assert!(src.has_univ_params(), "{src:?}");
        assert!(!dst.has_univ_params(), "{dst:?}");
        assert_eq!(Fuel::new(GAS).levels(&src, &args), Ok(dst));
    };

    let level_nodes: [fn(L) -> Node; 5] = [Sort, Unit, Triv, Empty, SEmpty];
    for f in level_nodes {
        check(f(p.clone()).expr(), f(q.clone()).expr());
    }
    check(Const(3, vec![p.clone()]).expr(), Const(3, vec![q.clone()]).expr());
    check(Const(3, vec![z(), p.clone()]).expr(), Const(3, vec![z(), q.clone()]).expr());
    check(Const(3, vec![p, z()]).expr(), Const(3, vec![q, z()]).expr());

    let one: [fn(Expr) -> Node; 5] = [Fst, Snd, Squash, UnsquashEmpty, Succ];
    let two: [fn(Expr, Expr) -> Node; 9] = [
        Pi, Lam, Sigma, App, Refl, SRefl, MkSquash, ElimEmpty, ElimSEmpty,
    ];
    let three: [fn(Expr, Expr, Expr) -> Node; 5] = [Pair, Id, SEq, J, ElimSquash];
    for f in one {
        check(f(before.clone()).expr(), f(after.clone()).expr());
    }
    for f in two {
        check(f(before.clone(), nat()).expr(), f(after.clone(), nat()).expr());
        check(f(nat(), before.clone()).expr(), f(nat(), after.clone()).expr());
    }
    for f in three {
        check(f(before.clone(), nat(), nat()).expr(), f(after.clone(), nat(), nat()).expr());
        check(f(nat(), before.clone(), nat()).expr(), f(nat(), after.clone(), nat()).expr());
        check(f(nat(), nat(), before.clone()).expr(), f(nat(), nat(), after.clone()).expr());
    }
    check(
        ElimNat(before.clone(), nat(), nat(), nat()).expr(),
        ElimNat(after.clone(), nat(), nat(), nat()).expr(),
    );
    check(
        ElimNat(nat(), before.clone(), nat(), nat()).expr(),
        ElimNat(nat(), after.clone(), nat(), nat()).expr(),
    );
    check(
        ElimNat(nat(), nat(), before.clone(), nat()).expr(),
        ElimNat(nat(), nat(), after.clone(), nat()).expr(),
    );
    check(
        ElimNat(nat(), nat(), nat(), before).expr(),
        ElimNat(nat(), nat(), nat(), after).expr(),
    );

    // End-to-end polymorphic recursor: `id_vec.{u}` uses `Vec.rec.{u, u}` inside a definition.
    let mut env = Env::default();
    add(&mut env, vec_decl());
    let u = L::param(0);
    let vec_u = Const(0, vec![u.clone()]).expr();
    let nil_u = Const(1, vec![u.clone()]).expr();
    let cons_u = Const(2, vec![u.clone()]).expr();
    let rec_u = Const(3, vec![u.clone(), u.clone()]).expr();
    let a = Sort(u).expr();
    let motive = lam(nat(), lam(vec_u.app(var(1)).app(var(0)), vec_u.app(var(2)).app(var(1))));
    let step = lam(
        nat(),
        lam(
            var(1),
            lam(
                vec_u.app(var(2)).app(var(1)),
                lam(vec_u.app(var(3)).app(var(2)), cons_u.apps([var(4), var(3), var(2), var(0)])),
            ),
        ),
    );
    let body = lam(a.clone(), rec_u.apps([var(0), motive, nil_u.app(var(0)), step]));
    let ty_def = pi(a, pi(nat(), pi(vec_u.app(var(1)).app(var(0)), vec_u.app(var(2)).app(var(1)))));
    assert!(body.has_univ_params());
    add(
        &mut env,
        Decl::Def {
            univ_params: 1,
            ty: ty_def,
            body,
            reducible: true,
        },
    );
    let one_vec = Const(2, vec![L::constant(1)])
        .expr()
        .apps([ty(), zero(), nat(), Const(1, vec![L::constant(1)]).expr().app(ty())]);
    let call = Const(4, vec![L::constant(1)])
        .expr()
        .apps([ty(), lit(1), one_vec.clone()]);
    eq(&env, call, one_vec);
}

#[test]
fn whnf_handles_deep_pending_elim_nat() {
    let env = Env::default();
    let motive = lam(nat(), nat());
    let step = |body| lam(nat(), lam(nat(), body));
    // Force the IH at every step so WHNF suspends one ElimNat frame per iteration.
    let inner = ElimNat(motive.clone(), zero(), step(zero()), var(0)).expr();
    let fold = |n| ElimNat(motive.clone(), zero(), step(inner.clone()), lit(n)).expr();
    assert_eq!(env.whnf(0, &fold(8_200), GAS), Ok(zero()));
    assert_eq!(env.whnf(0, &fold(300_000), 10 * GAS), Err(Error::Depth));
}
