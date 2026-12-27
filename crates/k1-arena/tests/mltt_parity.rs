//! Differential checks comparing `k1` and `k1-arena` on the shared closed-MLTT fragment
//! (formerly checked alongside K0 in `crates/k1-k0-check`).
use k1::{Decl, Expr, LevelExpr as L, Node::*, wire};

#[derive(Debug, PartialEq, Clone, Copy)]
enum Outcome {
    Accept,
    Reject,
    Exhausted,
}
use Outcome::*;

fn verdict(result: k1::Result<()>) -> Outcome {
    match result {
        Ok(()) => Accept,
        Err(k1::Error::Fuel) => Exhausted,
        Err(k1::Error::Mismatch | k1::Error::Expected(_) | k1::Error::Unbound(_)) => Reject,
        Err(e) => panic!("unexpected replay failure: {e:?}"),
    }
}

fn run(defs: &[Decl], fuel: u64) -> [Outcome; 2] {
    let limits = wire::Limits {
        fuel,
        ..Default::default()
    };
    let replay = |items: &[Decl]| {
        let bytes = wire::encode(items).unwrap();
        [
            verdict(wire::replay(&bytes, limits).map(|_| ())),
            verdict(k1_arena::replay(&bytes, limits).map(|_| ())),
        ]
    };
    if defs.len() > 1 {
        assert_eq!(replay(&defs[..defs.len() - 1]), [Accept; 2]);
    }
    replay(defs)
}

const GAS: u64 = 1_000_000;
fn def(ty: Expr, body: Expr) -> Decl {
    Decl::Def {
        univ_params: 0,
        ty,
        body,
        reducible: true,
    }
}
fn check(d: Decl) -> [Outcome; 2] {
    run(&[d], GAS)
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn nat() -> Expr {
    Nat.expr()
}
fn z() -> Expr {
    Zero.expr()
}
fn lit(i: u64) -> Expr {
    NatLit(i).expr()
}
fn succ(x: Expr) -> Expr {
    Succ(x).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn id(t: Expr, x: Expr, y: Expr) -> Expr {
    Id(t, x, y).expr()
}
fn refl(t: Expr, x: Expr) -> Expr {
    Refl(t, x).expr()
}
fn unit() -> Expr {
    Unit(L::zero()).expr()
}
fn star() -> Expr {
    Triv(L::zero()).expr()
}
fn empty() -> Expr {
    Empty(L::zero()).expr()
}
fn sort(i: u64) -> Expr {
    Sort(L::constant(i)).expr()
}
fn pair_ty() -> Expr {
    Sigma(sort(0), v(0)).expr()
}
fn pair() -> Expr {
    Pair(pair_ty(), nat(), lit(2)).expr()
}
fn equal(t: Expr, x: Expr, y: Expr) -> Decl {
    def(id(t.clone(), x.clone(), y), refl(t, x))
}
fn abstract_over(a: Expr, d: Decl) -> Decl {
    let Decl::Def { ty, body, .. } = d else {
        unreachable!()
    };
    def(pi(a.clone(), ty), lam(a, body))
}
fn eta(t: Expr, expanded: Expr) -> Decl {
    abstract_over(t.clone(), equal(t, v(0), expanded))
}
fn compose() -> Decl {
    [
        sort(0),
        sort(0),
        sort(0),
        pi(v(1), v(1)),
        pi(v(3), v(3)),
        v(4),
    ]
    .into_iter()
    .rev()
    .fold(def(v(3), v(2).app(v(1).app(v(0)))), |d, a| {
        abstract_over(a, d)
    })
}
fn fold(n: Expr, base: Expr, step: Expr) -> Expr {
    ElimNat(lam(nat(), nat()), base, lam(nat(), lam(nat(), step)), n).expr()
}
fn add(a: Expr, b: Expr) -> Expr {
    fold(a, b, succ(v(0)))
}
fn path(y: Expr) -> Expr {
    id(nat(), z(), y)
}
fn r() -> Expr {
    refl(nat(), z())
}
fn motive(body: Expr) -> Expr {
    lam(nat(), lam(path(v(0)), body))
}
fn induction(result: Expr, family: Expr, base: Expr) -> Decl {
    abstract_over(
        nat(),
        abstract_over(
            path(v(0)),
            def(result, J(motive(family), base, v(0)).expr()),
        ),
    )
}
fn transitivity() -> Decl {
    let m = lam(nat(), lam(id(nat(), v(4), v(0)), path(v(1))));
    let d = def(path(v(1)), J(m, v(2), v(0)).expr());
    abstract_over(
        nat(),
        abstract_over(
            path(v(0)),
            abstract_over(nat(), abstract_over(id(nat(), v(2), v(0)), d)),
        ),
    )
}
fn fixed_endpoint() -> Decl {
    let loops = path(z());
    let m = lam(nat(), lam(loops.clone(), id(loops.clone(), r(), v(0))));
    abstract_over(
        loops.clone(),
        def(
            id(loops.clone(), r(), v(0)),
            J(m, refl(loops, r()), v(0)).expr(),
        ),
    )
}
fn strict() -> Expr {
    SEq(nat(), z(), z()).expr()
}
fn sr() -> Expr {
    SRefl(nat(), z()).expr()
}
fn pack(x: Expr) -> Expr {
    MkSquash(nat(), x).expr()
}
fn squash() -> Expr {
    Squash(nat()).expr()
}

macro_rules! cases {
    ($($name:ident: $expected:ident, $d:expr;)*) => {$(
        #[test] fn $name() { assert_eq!(check($d), [$expected; 2]); }
    )*}
}
cases! {
    composition: Accept, compose();
    beta: Accept, equal(nat(), lam(nat(), v(0)).app(z()), z());
    dependent_pair: Accept, def(pair_ty(), pair());
    first: Accept, equal(sort(0), Fst(pair()).expr(), nat());
    second: Accept, equal(nat(), Snd(pair()).expr(), lit(2));
    bad_pair: Reject, def(pair_ty(), Pair(pair_ty(), nat(), star()).expr());
    pi_eta: Accept, eta(pi(nat(), nat()), lam(nat(), v(1).app(v(0))));
    sigma_eta: Accept, eta(pair_ty(), Pair(pair_ty(), Fst(v(0)).expr(), Snd(v(0)).expr()).expr());
    unit_eta: Accept, eta(unit(), star());
    literal_zero: Accept, equal(nat(), lit(0), z());
    literal_succ: Accept, equal(nat(), lit(2), succ(succ(z())));
    addition: Accept, equal(nat(), add(lit(3), lit(4)), lit(7));
    multiplication: Accept, equal(nat(), fold(lit(3), z(), add(lit(4), v(0))), lit(12));
    wrong_sum: Reject, equal(nat(), add(lit(1), lit(2)), lit(4));
    bad_step: Reject, def(nat(), fold(z(), z(), star()));
    symmetry: Accept, induction(id(nat(), v(1), z()), id(nat(), v(1), z()), r());
    transitive: Accept, transitivity();
    congruence: Accept, induction(id(nat(), succ(z()), succ(v(1))), id(nat(), succ(z()), succ(v(1))), refl(nat(), succ(z())));
    j_beta: Accept, equal(nat(), J(motive(nat()), lit(3), r()).expr(), lit(3));
    no_k: Reject, fixed_endpoint();
    no_uip: Reject, abstract_over(path(z()), abstract_over(path(z()), equal(path(z()), v(1), v(0))));
    empty_elim: Accept, abstract_over(empty(), def(nat(), ElimEmpty(lam(empty(), nat()), v(0)).expr()));
    bad_empty: Reject, def(nat(), ElimEmpty(lam(empty(), nat()), star()).expr());
    sort_successor: Accept, def(sort(2), sort(1));
    pi_max: Accept, def(sort(3), pi(sort(2), nat()));
    no_cumulativity: Reject, def(sort(1), nat());
    type_in_type: Reject, def(sort(0), sort(0));
    wrong_unit_level: Reject, def(unit(), Triv(L::constant(1)).expr());
    bad_domain: Reject, def(nat(), lam(nat(), v(0)).app(star()));
    non_function: Reject, def(nat(), z().app(z()));
    dangling: Reject, def(nat(), v(0));
    escaped: Reject, abstract_over(nat(), def(nat(), v(1)));
    strict_irrelevance: Accept, abstract_over(strict(), equal(strict(), v(0), sr()));
    strict_no_j: Reject, def(nat(), J(motive(nat()), z(), sr()).expr());
    strict_empty: Accept, abstract_over(SEmpty(L::zero()).expr(), def(nat(), ElimSEmpty(lam(SEmpty(L::zero()).expr(), nat()), v(0)).expr()));
    squash_irrelevance: Accept, equal(squash(), pack(z()), pack(lit(1)));
    squash_elim: Accept, def(squash(), ElimSquash(lam(squash(), nat()), lam(nat(), pack(v(0))), pack(z())).expr());
    squash_empty: Accept, abstract_over(Squash(empty()).expr(), def(empty(), UnsquashEmpty(v(0)).expr()));
    no_escape: Reject, def(nat(), UnsquashEmpty(pack(z())).expr());
}

#[test]
fn empty_conversion() {
    let d = abstract_over(empty(), abstract_over(empty(), equal(empty(), v(1), v(0))));
    assert_eq!(check(d), [Accept; 2]);
}

#[test]
fn polymorphic_identity() {
    let u = Sort(L::param(0)).expr();
    let poly = Decl::Def {
        univ_params: 1,
        ty: pi(u.clone(), pi(v(0), v(1))),
        body: lam(u, lam(v(0), v(0))),
        reducible: true,
    };
    for (level, t, x, want) in [
        (0, nat(), z(), Accept),
        (1, sort(0), nat(), Accept),
        (1, nat(), z(), Reject),
    ] {
        let args = vec![L::constant(level)];
        let use_id = equal(
            t.clone(),
            Const(0, args).expr().apps([t, x.clone()]),
            x,
        );
        assert_eq!(run(&[poly.clone(), use_id], GAS), [want; 2]);
    }
}

#[test]
fn theorem_opacity() {
    for (reducible, want) in [(true, Accept), (false, Reject)] {
        let proof = Decl::Def {
            univ_params: 0,
            ty: path(z()),
            body: r(),
            reducible,
        };
        let consumer = equal(path(z()), Const(0, vec![]).expr(), r());
        assert_eq!(run(&[proof, consumer], GAS), [want; 2]);
    }
    assert_eq!(
        check(Decl::Def {
            univ_params: 0,
            ty: path(z()),
            body: z(),
            reducible: false,
        }),
        [Reject; 2]
    );
}

#[test]
fn out_of_fuel() {
    assert_eq!(run(&[compose()], 0), [Exhausted; 2]);
}
