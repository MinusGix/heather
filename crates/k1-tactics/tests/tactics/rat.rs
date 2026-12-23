use super::*;

fn fixture() -> (Env, Vec<Decl>, NatLemmas, RatIds) {
    let mut env = arithmetic();
    let laws = semiring(&mut env);
    let mut ds: Vec<_> = (0..env.len())
        .map(|i| {
            let entry = env.decl(i as u32).unwrap();
            let k1::Kind::Def(body) = &entry.kind else {
                panic!("unexpected assumption")
            };
            Decl::Def {
                univ_params: 0,
                reducible: true,
                ty: entry.ty.clone(),
                body: body.clone(),
            }
        })
        .collect();
    let mut push = |d: Decl| {
        ds.push(d.clone());
        declare(&mut env, d)
    };
    let ctor = |ts: Vec<Expr>| CtorDecl {
        fields: ts.into_iter().map(FieldDecl::Plain).collect(),
        result_indices: vec![],
    };
    let block = |eta, ctors| {
        Decl::IndBlock(IndBlock {
            eta,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: LevelExpr::zero(),
                ctors,
            }],
        })
    };
    let int = push(block(false, vec![ctor(vec![n()]), ctor(vec![n()])]));
    let rat = push(block(true, vec![ctor(vec![c(int), n()])]));
    let def = |ty, body| Decl::Def {
        univ_params: 0,
        reducible: true,
        ty,
        body,
    };
    let neg = push(def(
        pi(n(), c(int)),
        lam(
            n(),
            ElimNat(
                lam(n(), c(int)),
                c(int + 1).app(z()),
                lam(n(), lam(c(int), c(int + 2).app(v(1)))),
                v(0),
            )
            .expr(),
        ),
    ));
    let cross = |x, y| {
        let den = s(c(rat + 3).app(y));
        let den = k1::Fuel::new(1000).shift(&den, 1, 0).unwrap();
        Const(int + 3, vec![LevelExpr::zero()]).expr().apps([
            lam(c(int), c(int)),
            lam(n(), c(int + 1).app(mul(v(0), den.clone()))),
            lam(n(), c(neg).app(mul(s(v(0)), den))),
            c(rat + 2).app(x),
        ])
    };
    let same = push(def(
        pi(c(rat), pi(c(rat), Sort(LevelExpr::zero()).expr())),
        lam(
            c(rat),
            lam(
                c(rat),
                Id(c(int), cross(v(1), v(0)), cross(v(0), v(1))).expr(),
            ),
        ),
    ));
    (
        env,
        ds,
        laws,
        RatIds {
            same,
            mk_rat: rat + 1,
            int,
            of_nat: int + 1,
            neg_succ: int + 2,
            neg_of_nat: neg,
        },
    )
}

fn goal(ids: RatIds, sign: u32) -> Expr {
    let fraction = |x| c(ids.mk_rat).apps([c(sign).app(x), z()]);
    c(ids.same).apps([fraction(add(v(1), v(0))), fraction(add(v(0), v(1)))])
}

#[test]
fn fractions_replay() {
    let (env, mut ds, laws, ids) = fixture();
    let ctx = [n(), n()];
    let simp = Simp::in_context(&env, 0, &ctx);
    let frac = |x, y| c(ids.mk_rat).apps([c(ids.of_nat).app(x), y]);
    let same = |a, b| c(ids.same).apps([a, b]);
    let g = same(frac(s(v(0)), v(0)), frac(s(v(1)), v(1)));
    for goal in [goal(ids, ids.of_nat), goal(ids, ids.neg_succ), g] {
        let p = simp.rat_ring(&goal, ids, &laws, None).unwrap();
        ds.push(Decl::Def {
            univ_params: 0,
            reducible: false,
            ty: pi(n(), pi(n(), goal)),
            body: lam(n(), lam(n(), p)),
        });
    }
    assert!(
        simp.rat_ring(&same(frac(s(z()), v(0)), frac(s(z()), v(1))), ids, &laws, None)
            .is_err()
    );
    k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
}

#[test]
#[ignore]
fn rat_ring_latency() {
    let (env, _, laws, ids) = fixture();
    let ctx = [n(), n()];
    let simp = Simp::in_context(&env, 0, &ctx);
    let g = goal(ids, ids.of_nat);
    let mut times = vec![];
    for _ in 0..31 {
        let t = std::time::Instant::now();
        simp.rat_ring(&g, ids, &laws, None).unwrap();
        times.push(t.elapsed());
    }
    times.remove(0);
    times.sort();
    println!("rat_ring median {:?} p95 {:?}", times[14], times[28]);
}
