use heather_k1_tactics::*;
use k1::{CtorDecl, Decl, Env, Error, Expr, FieldDecl, IndBlock, IndDecl, LevelExpr, Node::*};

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
fn declare(env: &mut Env, d: Decl) -> u32 {
    env.add(&d, 1_000_000).unwrap().start
}
fn def(env: &mut Env, ty: Expr, body: Expr) -> u32 {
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
fn assume(env: &mut Env, ty: Expr) -> Expr {
    c(declare(env, Decl::Axiom { univ_params: 0, ty }))
}

fn arithmetic() -> Env {
    let mut env = Env::default();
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

#[test]
fn length_of_append_nil() {
    let mut env = Env::default();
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
