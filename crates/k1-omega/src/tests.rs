use super::*;
use std::time::{Duration, Instant};
const FUEL: u64 = 5_000_000;
fn lit(i: u64) -> Expr {
    NatLit(i).expr()
}
fn ne(x: Expr, y: Expr) -> Expr {
    pi(eq(x, y), bot())
}
struct Fixture {
    env: Env,
    l: NatPrelude,
}
impl Fixture {
    fn new() -> Self {
        let mut env = Env::default();
        let l = NatPrelude::install(&mut env).unwrap();
        Self { env, l }
    }
    fn add(&self, x: Expr, y: Expr) -> Expr {
        c(self.l.add).apps([x, y])
    }
    fn m(&self, x: Expr, y: Expr) -> Expr {
        c(self.l.mul).apps([x, y])
    }
    fn le(&self, x: Expr, y: Expr) -> Expr {
        c(self.l.le).apps([x, y])
    }
    fn lt(&self, x: Expr, y: Expr) -> Expr {
        c(self.l.lt).apps([x, y])
    }
    fn run(&mut self, num: usize, hs: &[Expr], goal: Expr) -> Result<(Duration, Duration)> {
        let mut ctx = vec![n(); num];
        let mut f = k1::Fuel::new(FUEL);
        for (i, h) in hs.iter().enumerate() {
            ctx.push(f.shift(h, i, 0)?)
        }
        let g = f.shift(&goal, hs.len(), 0)?;
        let now = Instant::now();
        let d = prove(&self.l, &ctx, &g, FUEL)?;
        let solve = now.elapsed();
        let now = Instant::now();
        self.env.add(&d, FUEL)?;
        Ok((solve, now.elapsed()))
    }
}
macro_rules! check {
    ($name:ident,$t:ident,$num:expr,$hs:expr,$g:expr) => {
        #[test]
        fn $name() {
            let mut $t = Fixture::new();
            $t.run($num, &$hs, $g).unwrap();
        }
    };
}
check!(concrete, t, 0, [], eq(t.add(lit(3), lit(4)), lit(7)));
check!(
    scaled,
    t,
    1,
    [],
    t.le(
        t.add(t.m(lit(2), v(0)), lit(3)),
        t.add(t.m(lit(2), v(0)), lit(5))
    )
);
check!(double, t, 1, [], eq(t.add(v(0), v(0)), t.m(lit(2), v(0))));
check!(right, t, 1, [], eq(t.add(v(0), v(0)), t.m(v(0), lit(2))));
check!(
    distribute,
    t,
    2,
    [],
    eq(
        t.add(t.m(lit(2), v(0)), t.m(lit(2), v(1))),
        t.m(lit(2), t.add(v(0), v(1)))
    )
);
check!(
    farkas,
    t,
    2,
    [
        t.le(t.add(t.m(lit(2), v(0)), v(1)), lit(10)),
        t.le(lit(4), v(0)),
        t.le(lit(3), v(1))
    ],
    bot()
);
check!(
    difference,
    t,
    3,
    [t.le(v(0), v(1)), t.le(t.add(v(1), lit(1)), v(2))],
    t.lt(v(0), v(2))
);
check!(
    cycle,
    t,
    3,
    [
        t.le(v(0), v(1)),
        t.le(t.add(v(1), lit(1)), v(2)),
        t.le(v(2), v(0))
    ],
    bot()
);
check!(
    diseq,
    t,
    2,
    [ne(v(0), v(1)), t.le(v(0), v(1))],
    t.lt(v(0), v(1))
);
check!(ne_goal, t, 2, [t.lt(v(1), v(0))], ne(v(0), v(1)));
#[test]
fn chain() {
    let mut t = Fixture::new();
    let mut hs: Vec<_> = (0..20).map(|i| t.le(v(i), v(i + 1))).collect();
    t.run(21, &hs, t.le(v(0), v(20))).unwrap();
    hs.push(t.lt(v(20), v(0)));
    t.run(21, &hs, bot()).unwrap();
}
check!(zero, t, 0, [], eq(z(), lit(0)));
check!(successor, t, 1, [], eq(s(v(0)), t.add(v(0), lit(1))));
check!(nonnegative, t, 1, [], t.le(z(), v(0)));
check!(strict, t, 1, [], t.lt(v(0), s(v(0))));
check!(product_zero, t, 1, [], eq(t.m(v(0), z()), z()));
check!(
    computed_factor,
    t,
    1,
    [],
    eq(t.m(t.add(lit(1), lit(2)), v(0)), t.m(v(0), lit(3)))
);
check!(commute, t, 2, [], eq(t.add(v(0), v(1)), t.add(v(1), v(0))));
check!(
    subst,
    t,
    2,
    [eq(v(0), s(v(1)))],
    eq(t.m(v(0), lit(2)), t.add(s(v(1)), s(v(1))))
);
check!(
    cancel,
    t,
    2,
    [eq(t.m(lit(3), v(0)), t.m(lit(3), v(1)))],
    eq(v(0), v(1))
);
check!(
    bound,
    t,
    2,
    [t.le(t.add(v(0), v(1)), lit(9)), t.le(lit(3), v(0))],
    t.le(v(1), lit(6))
);
check!(inconsistent, t, 1, [t.lt(v(0), z())], bot());
check!(distinct, t, 2, [ne(v(0), v(1)), eq(v(1), v(0))], bot());
check!(
    two_splits,
    t,
    1,
    [ne(v(0), z()), ne(v(0), lit(1))],
    t.le(lit(2), v(0))
);
check!(
    ex_falso,
    t,
    1,
    [eq(v(0), z()), eq(v(0), lit(1))],
    eq(z(), lit(2))
);
check!(
    rounded_bound,
    t,
    1,
    [t.le(t.m(lit(2), v(0)), lit(5))],
    t.le(v(0), lit(2))
);
check!(
    unequal_weights,
    t,
    2,
    [
        t.le(t.m(lit(3), v(0)), t.m(lit(2), v(1))),
        t.le(lit(3), v(0)),
        t.le(v(1), lit(4))
    ],
    bot()
);

macro_rules! reject {
    ($name:ident,$t:ident,$num:expr,$hs:expr,$g:expr,$err:pat) => {
        #[test]
        fn $name() {
            let mut $t = Fixture::new();
            let e = $t.run($num, &$hs, $g).unwrap_err();
            assert!(matches!(e, $err), "{e:?}");
        }
    };
}
reject!(
    bad_equality,
    t,
    0,
    [],
    eq(lit(3), lit(2)),
    Unproved(Some(_))
);
reject!(bad_disequality, t, 1, [], ne(v(0), v(0)), Unproved(Some(_)));
reject!(
    bad_strict,
    t,
    2,
    [t.le(v(0), v(1))],
    t.lt(v(0), v(1)),
    Unproved(Some(_))
);
reject!(
    sat,
    t,
    2,
    [
        t.le(t.add(v(0), v(1)), lit(7)),
        t.le(lit(4), v(0)),
        t.le(lit(3), v(1))
    ],
    bot(),
    Unproved(Some(_))
);
check!(
    fractional,
    t,
    1,
    [eq(t.m(lit(2), v(0)), lit(1))],
    bot()
);
reject!(nonlinear, t, 2, [], eq(t.m(v(0), v(1)), z()), Nonlinear);
reject!(unknown, t, 1, [], eq(c(900), v(0)), Unsupported);
reject!(unsupported, t, 0, [], n(), Unsupported);
reject!(
    big_product,
    t,
    0,
    [],
    eq(t.m(lit(u64::MAX), lit(u64::MAX)), z()),
    Overflow
);
reject!(
    elimination_overflow,
    t,
    1,
    [
        t.le(t.m(lit(u64::MAX), v(0)), lit(1)),
        t.le(lit(u64::MAX), v(0))
    ],
    bot(),
    Overflow
);
reject!(large_proof, t, 0, [], t.le(z(), lit(u64::MAX)), Fuel);
#[test]
fn witness() {
    let mut t = Fixture::new();
    let e = t
        .run(
            2,
            &[t.le(lit(3), v(0)), eq(v(1), s(v(0)))],
            t.lt(v(1), lit(4)),
        )
        .unwrap_err();
    assert_eq!(e, Unproved(Some(BTreeMap::from([(2, 3), (3, 4)]))));
}
#[test]
fn fuel() {
    let t = Fixture::new();
    for k in 0..10 {
        assert_eq!(prove(&t.l, &[n()], &t.le(v(0), v(0)), k), Err(Fuel));
    }
    assert_eq!(prove(&t.l, &vec![n(); 10000], &bot(), FUEL), Err(Fuel));
}
#[test]
fn deep() {
    let mut t = Fixture::new();
    let x = (0..5000).fold(z(), |x, _| s(x));
    assert_eq!(t.run(0, &[], eq(x, z())), Err(Fuel));
}
#[test]
fn benchmark_100() {
    let mut t = Fixture::new();
    let (mut solve, mut check) = (Duration::ZERO, Duration::ZERO);
    for i in 0..100 {
        let k = i % 4 + 1;
        let a = i / 4 % 5;
        let b = i / 20;
        let hs = [t.le(lit(a), v(0)), t.le(lit(b), v(1))];
        let goal = t.le(lit(k * a + b), t.add(t.m(lit(k), v(0)), v(1)));
        let (p, q) = t.run(2, &hs, goal).unwrap();
        solve += p;
        check += q;
    }
    eprintln!("100 weighted bounds, solve + emit {solve:?}, Env::add {check:?}");
}

#[test]
fn library() {
    let mut t = Fixture::new();
    t.l = NatPrelude::install(&mut t.env).unwrap();
    let goal = t.lt(v(0), s(v(0)));
    prove_and_add(&t.l, &mut t.env, &[n()], &goal, FUEL).unwrap();
    assert_eq!(
        prove_and_add(&t.l, &mut Env::default(), &[n()], &goal, FUEL),
        Err(Kernel(k1::Error::Unknown(t.l.add)))
    );
    for i in 0..t.env.len() {
        assert!(!matches!(
            t.env.decl(i as u32).unwrap().kind,
            k1::Kind::Axiom
        ));
    }
}

#[test]
fn bad_law_rejected() {
    let mut env = k1::Draft::default();
    let (laws, mut decls) = NatPrelude::install_with_decls(&mut env).unwrap();
    let ty = env.decl(laws.absurd).unwrap().ty.clone();
    decls[laws.absurd as usize] = Decl::Axiom { univ_params: 0, ty };
    let mut foreign = Env::default();
    for d in &decls {
        foreign.add(d, FUEL).unwrap();
    }
    let goal = c(laws.lt).apps([v(0), s(v(0))]);
    // Zero search fuel makes the order of validation observable.
    for fuel in [0, FUEL] {
        assert_eq!(
            prove_and_add(&laws, &mut foreign, &[n()], &goal, fuel),
            Err(Kernel(k1::Error::Mismatch))
        );
    }
    assert_eq!(foreign.len(), env.len());
}

#[test]
fn replay_installed_block() {
    let mut env = k1::Draft::default();
    let (laws, decls) = NatPrelude::install_with_decls(&mut env).unwrap();
    assert_eq!(decls.len(), env.len());
    let mut replay = Env::default();
    for d in &decls {
        replay.add(d, FUEL).unwrap();
    }
    let goal = eq(c(laws.mul).apps([lit(2), v(0)]), c(laws.add).apps([v(0), v(0)]));
    let decl = prove(&laws, &[n()], &goal, FUEL).unwrap();
    let id = env.add(&decl, FUEL).unwrap().start;
    assert_eq!(prove_and_add(&laws, &mut replay, &[n()], &goal, FUEL), Ok(id));
    assert_eq!(env.decl(id).unwrap().ty, replay.decl(id).unwrap().ty);
}

#[test]
fn refute_before_disequalities() {
    let mut t = Fixture::new();
    for mut ctx in [
        vec![t.le(lit(1), lit(0))],
        vec![n(), eq(t.m(lit(2), v(0)), lit(1))],
    ] {
        ctx.extend(vec![ne(lit(0), lit(1)); 20]);
        let proof = prove_with_limit(&t.l, &ctx, &bot(), FUEL, 1, COUNTED).unwrap();
        t.env.add(&proof, FUEL).unwrap();
    }
}

#[test]
fn disequality_budget_is_shared_across_siblings() {
    let t = Fixture::new();
    // Processed in reverse. Each x != 1 admits both branches until
    // the final 0 != 0. The depth fits, but the whole tree does not.
    let mut ctx = vec![n(); 8];
    ctx.push(ne(z(), z()));
    for i in 0..8 {
        ctx.push(ne(v(2 * i + 1), lit(1)));
    }
    assert_eq!(prove(&t.l, &ctx, &bot(), u64::MAX), Err(Fuel));
}

reject!(unbound, t, 0, [], eq(v(0), v(0)), Unsupported);

reject!(even_sat, t, 1, [eq(t.m(lit(2), v(0)), lit(4))], bot(), Unproved(Some(_)));
reject!(offset_sat, t, 2, [eq(t.m(lit(2), v(0)), t.add(t.m(lit(2), v(1)), lit(2)))],
    bot(), Unproved(Some(_)));
check!(strict_half, t, 1, [t.lt(t.m(lit(2), v(0)), lit(3))], t.le(v(0), lit(1)));
check!(split_parity, t, 2, [ne(v(0), z()), eq(t.m(lit(2), v(0)), s(t.m(lit(2), v(1))))], bot());
// Eliminating x from x+y=3 and x=y produces 2*y=3.
check!(projected_cut, t, 2, [eq(t.add(v(0), v(1)), lit(3)), eq(v(0), v(1))], bot());
// n = 4*a and 3*n = 2*b+1. Taking n out first loses nothing.
check!(equation_first, t, 3, [eq(v(0), t.m(lit(4), v(1))), eq(t.m(lit(3), v(0)), s(t.m(lit(2), v(2))))], bot());
reject!(equation_sat, t, 3, [eq(v(0), t.m(lit(4), v(1))), eq(t.m(lit(3), v(0)), t.m(lit(2), v(2)))], bot(), Unproved(Some(_)));

#[test]
fn benchmark_integer() {
    let mut t = Fixture::new();
    let (mut solve, mut check) = (Duration::ZERO, Duration::ZERO);
    for (a, b) in [
        (t.m(lit(2), v(0)), lit(1)),
        (t.m(lit(2), v(0)), s(t.m(lit(2), v(1)))),
        (t.add(t.m(lit(3), v(0)), t.m(lit(6), v(1))), lit(4)),
        (t.add(t.m(lit(2), v(0)), t.m(lit(2), v(1))), lit(5)),
        (s(t.add(v(0), v(0))), t.add(v(1), v(1))),
    ] {
        let (p, q) = t.run(2, &[], ne(a, b)).unwrap();
        solve += p;
        check += q;
    }
    eprintln!("5 integer contradictions, solve + emit {solve:?}, Env::add {check:?}");
}

#[test]
fn benchmark_large() {
    let mut t = Fixture::new();
    let (mut solve, mut check) = (Duration::ZERO, Duration::ZERO);
    for (hs, goal) in [
        (vec![eq(t.add(t.m(lit(200), v(0)), t.m(lit(300), v(1))), lit(1))], bot()),
        (vec![t.le(lit(500), s(t.m(lit(2), v(0))))], t.le(lit(250), v(0))),
        (vec![t.le(v(0), lit(100))], t.le(v(0), lit(1000))),
        (vec![t.le(v(0), lit(1000)), t.lt(lit(1000), v(0))], bot()),
        (vec![t.le(v(0), lit(10000))], t.lt(v(0), lit(10001))),
    ] {
        let (p, q) = t.run(2, &hs, goal).unwrap();
        solve += p;
        check += q;
    }
    eprintln!("5 large bounds, solve + emit {solve:?}, Env::add {check:?}");
}

check!(large_coefficient, t, 1, [], ne(t.m(lit(10000), v(0)), lit(1)));
check!(large_weight, t, 1, [t.le(v(0), lit(1))], t.le(t.m(v(0), lit(1000)), lit(1000)));
check!(factor_sum, t, 1, [], eq(t.add(t.m(lit(200), v(0)), t.m(lit(300), v(0))),
    t.m(lit(500), v(0))));
check!(zero_factor, t, 2, [], eq(t.m(t.m(z(), v(0)), v(1)), z()));
reject!(large_sat, t, 2, [eq(t.add(t.m(lit(200), v(0)), t.m(lit(300), v(1))), lit(1000))],
    bot(), Unproved(_));

check!(split_interval, t, 2, [eq(t.add(t.m(lit(2), v(0)), t.m(lit(3), v(1))), lit(1))], bot());
reject!(split_sat, t, 2, [eq(t.add(t.m(lit(2), v(0)), t.m(lit(3), v(1))), lit(3))],
    bot(), Unproved(Some(_)));

#[test]
fn cut_budget() {
    let mut t = Fixture::new();
    // Repeating a claim costs nothing.
    let hs = vec![eq(t.m(lit(2), v(0)), lit(1)); 17];
    t.run(1, &hs, bot()).unwrap();
    // x + 1 <= y takes a cut at each step, and the end needs all of them.
    let climb = |t: &Fixture, n: u32| {
        let mut hs: Vec<_> = (1..n).map(|i| t.lt(t.m(lit(2), v(i)), t.m(lit(2), v(i - 1)))).collect();
        hs.push(t.lt(v(0), lit((n - 1).into())));
        hs
    };
    let hs = climb(&t, 12);
    t.run(12, &hs, bot()).unwrap();
    let hs = climb(&t, 40);
    assert_eq!(t.run(40, &hs, bot()), Err(Fuel));
}

// k = 256*q + n, k = 2*p + r and n = 2*s + u with r, u < 2.
check!(nested_remainder, t, 7, [
    eq(t.add(t.m(lit(256), v(0)), v(1)), v(2)),
    eq(t.add(t.m(lit(2), v(3)), v(4)), v(2)), t.lt(v(4), lit(2)),
    eq(t.add(t.m(lit(2), v(5)), v(6)), v(1)), t.lt(v(6), lit(2))],
    eq(v(4), v(6)));
// Bit 2 of a byte and of its complement, with each product and quotient as a
// variable of its own, and some facts twice, as `ground` finds them.
#[test]
fn bit_of_complement() {
    let mut t = Fixture::new();
    let split = |t: &Fixture, x, y, r, q, k| [
        eq(t.add(v(y), v(r)), v(x)), t.lt(v(r), lit(k)), eq(v(y), t.m(lit(k), v(q)))];
    let mut hs = vec![eq(v(1), lit(1)), eq(v(2), lit(1)), t.lt(v(0), lit(256))];
    for _ in 0..2 {
        for (x, y, r, q, k) in [(4, 3, 1, 7, 2), (6, 5, 2, 10, 2), (0, 8, 9, 4, 4), (13, 11, 12, 6, 4)] {
            hs.extend(split(&t, x, y, r, q, k));
        }
    }
    hs.extend([t.le(v(13), lit(256)), eq(t.add(v(13), s(v(0))), lit(256))]);
    t.run(14, &hs, bot()).unwrap();
}
reject!(nested_remainder_not_dividing, t, 7, [
    eq(t.add(t.m(lit(256), v(0)), v(1)), v(2)),
    eq(t.add(t.m(lit(32), v(3)), v(4)), v(2)), t.lt(v(4), lit(32)),
    eq(t.add(t.m(lit(16), v(5)), v(6)), v(1)), t.lt(v(6), lit(16))],
    eq(v(4), v(6)), Unproved(Some(_)));

check!(sub_bound, t, 2, [], t.le(nat_sub(v(1), v(0)), v(1)));
check!(sub_cancel, t, 2, [t.le(v(0), v(1))],
    eq(t.add(v(0), nat_sub(v(1), v(0))), v(1)));
check!(sub_truncated, t, 2, [t.lt(v(1), v(0))], eq(nat_sub(v(1), v(0)), z()));
check!(sub_contradiction, t, 2, [t.lt(v(1), nat_sub(v(1), v(0)))], bot());

reject!(sub_no_order, t, 2, [], eq(t.add(v(0), nat_sub(v(1), v(0))), v(1)),
    Unproved(Some(_)));
reject!(sub_consistent, t, 2, [t.lt(z(), nat_sub(v(1), v(0)))], bot(), Unproved(Some(_)));
reject!(sub_multiple, t, 2, [], eq(nat_sub(v(0), v(1)), nat_sub(v(1), v(0))), Unproved(Some(_)));

// The measure of a loop that counts up: n - (i + 1) < n - i when i < n.
check!(sub_counts_up, t, 2, [t.lt(v(1), v(0))],
    t.lt(nat_sub(v(0), s(v(1))), nat_sub(v(0), v(1))));
check!(sub_nested, t, 3, [],
    eq(nat_sub(nat_sub(v(0), v(1)), v(2)), nat_sub(v(0), t.add(v(1), v(2)))));
reject!(sub_too_many, t, 6, [], eq((1..6).fold(z(), |x, i| t.add(x, nat_sub(v(0), v(i)))), z()), Unsupported);

check!(not_le, t, 2, [pi(t.le(v(1), v(0)), bot())], t.lt(v(0), v(1)));
check!(not_lt, t, 2, [pi(t.lt(v(1), v(0)), bot())], t.le(v(0), v(1)));
check!(not_le_goal, t, 2, [t.lt(v(0), v(1))], pi(t.le(v(1), v(0)), bot()));
check!(not_lt_goal, t, 2, [t.le(v(0), v(1))], pi(t.lt(v(1), v(0)), bot()));
reject!(not_le_weak, t, 2, [pi(t.lt(v(1), v(0)), bot())], t.lt(v(0), v(1)), Unproved(Some(_)));

#[test]
fn sub_budget_and_model() {
    let mut t = Fixture::new();
    let d = nat_sub(v(1), v(0));
    let goal = t.le(d.clone(), v(1));
    assert_eq!(prove_with_limit(&t.l, &[n(), n()], &goal, FUEL, 2, COUNTED), Err(Fuel));
    prove_and_add(&t.l, &mut t.env, &[n(), n()], &goal, FUEL).unwrap();
    let Err(Unproved(Some(model))) = t.run(2, &[], t.lt(d, v(1))) else { panic!() };
    assert!(model.keys().all(|&i| i < 2));
    assert!(model[&1].saturating_sub(model[&0]).max(0) >= model[&1]);
}

fn projected(a: Expr, b: Expr) -> Expr {
    Pair(Sigma(n(), n()).expr(), a, b).expr()
}

fn predecessor(x: Expr) -> Expr {
    rec(n(), z(), v(1), x)
}

#[test]
fn projected_match_in_hypothesis_and_conclusion() {
    let mut t = Fixture::new();
    let p = projected(s(v(1)), v(0));
    let x = predecessor(Fst(p.clone()).expr());
    let y = Snd(p).expr();
    let h = t.le(x.clone(), y.clone());
    let goal = t.lt(t.add(x, lit(1)), t.add(y, lit(2)));
    t.run(2, &[h], goal).unwrap();
    t.run(0, &[], eq(predecessor(lit(0)), z())).unwrap();
}

reject!(wrong_projection, t, 2, [], eq(Fst(projected(v(1), v(0))).expr(), v(0)),
    Unproved(Some(_)));
reject!(wrong_match, t, 1, [], eq(predecessor(s(v(0))), s(v(0))), Unproved(Some(_)));
reject!(neutral_match, t, 1, [], eq(predecessor(v(0)), z()), Unsupported);

#[test]
fn match_selects_arithmetic_goal() {
    let mut t = Fixture::new();
    // A match returning a proposition, with an impossible zero branch.
    let branch = eq(t.add(v(1), lit(1)), s(v(1)));
    let goal = rec(Sort(LevelExpr::zero()).expr(), bot(), branch, s(v(0)));
    prove_and_add(&t.l, &mut t.env, &[n()], &goal, FUEL).unwrap();
}

#[test]
fn sealed_uniqueness_and_mul_comm_replay() {
    let mut env = k1::Draft::default();
    let (l, mut ds) = NatPrelude::install_with_decls(&mut env).unwrap();
    let le = |i| c(l.le).apps([v(i + 1), v(i)]);
    let ctx = [n(), n(), le(0), le(1)];
    ds.push(Decl::Def {
        univ_params: 0,
        reducible: false,
        ty: bind(&ctx, Id(le(2), v(1), v(0)).expr(), pi),
        body: bind(&ctx, c(l.le_unique()).apps([v(3), v(2), v(1), v(0)]), lam),
    });
    let mul = |a,b| c(l.mul).apps([a,b]);
    ds.push(Decl::Def {
        univ_params: 0,
        reducible: false,
        ty: bind(&[n(),n()], eq(mul(v(1),v(0)),mul(v(0),v(1))), pi),
        body: bind(&[n(),n()], c(l.mul_comm).apps([v(0),v(1)]), lam),
    });
    k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
}

#[test]
#[ignore]
fn arithmetic_latency() {
    use int::{Constraint, IntOrder, Linear};
    let t = Fixture::new();
    let mut draft = t.env.to_draft();
    let (o, _) = IntOrder::install(&mut draft, &t.l).unwrap();
    let (x,y) = (Linear::Var(1),Linear::Var(0));
    let le = |a,b| Constraint::Le(a,b);
    let hs = [le(Linear::OfNat(0),x.clone()), le(Linear::OfNat(0),y.clone())];
    let g = le(Linear::OfNat(0),Linear::Add(Box::new(x),Box::new(y)));
    let ctx = [n(), t.le(t.m(lit(2),v(0)),lit(5))];
    let cuts = [cutsat::Cut::Derive(t.le(v(1),lit(2)))];
    let goal = t.lt(v(1),lit(3));
    for name in ["int_omega","cutsat"] {
        let mut times = vec![];
        for _ in 0..31 {
            let start = Instant::now();
            if name == "cutsat" {
                cutsat(&t.l,&draft,&ctx,&cuts,&goal,FUEL).unwrap();
            } else {
                o.int_omega(&draft,2,&hs,&g,FUEL).unwrap();
            }
            times.push(start.elapsed());
        }
        times.remove(0);
        times.sort();
        println!("{name} median {:?} p95 {:?}",times[14],times[28]);
    }
}

/// Words give many equations with a shared unknown. Combining all their rows
/// with each other would be too much.
#[test]
fn equations_are_substituted() {
    let mut t = Fixture::new();
    // [low, high, half, twice, middle, top, bits]: the middle of a range.
    let hs = [
        t.lt(v(6), v(5)), eq(t.add(v(4), v(6)), v(5)), t.le(v(3), v(4)), t.lt(v(4), t.add(v(3), lit(2))),
        eq(v(3), t.add(v(2), v(2))), eq(v(1), t.add(v(6), v(2))), t.lt(v(5), v(0)), t.lt(v(1), v(0)), t.lt(v(4), v(0)),
    ];
    let goal = t.lt(nat_sub(v(5), s(v(1))), nat_sub(v(5), v(6)));
    t.run(7, &hs, goal).unwrap();
}

#[test]
fn replay_overflow_returns_err() {
    let t = Fixture::new();
    let big = NatBig(vec![u64::MAX, i64::MAX as u64]).expr();
    let check_overflow = |num: usize, hs: &[Expr]| {
        let mut ctx = vec![n(); num];
        let mut f = k1::Fuel::new(FUEL);
        for (i, h) in hs.iter().enumerate() {
            ctx.push(f.shift(h, i, 0).unwrap());
        }
        assert_eq!(prove_large(&t.l, &ctx, &bot(), FUEL), Err(Overflow));
    };
    // Constant addition overflow in `merge`: `big + big` after cancelling `big` during solving.
    check_overflow(1, &[
        t.le(t.add(v(0), big.clone()), big.clone()),
        t.le(t.add(lit(1), big.clone()), t.add(v(0), big.clone())),
    ]);
    // Coefficient addition overflow in `merge`: `big * x + big * x`.
    check_overflow(2, &[
        t.le(t.add(t.m(big.clone(), v(1)), v(0)), t.m(big.clone(), v(1))),
        t.le(t.add(lit(1), t.m(big.clone(), v(1))), t.add(v(0), t.m(big.clone(), v(1)))),
    ]);
    // Constant scaling overflow in `scale`: `2 * big` when weight 2 is applied to the first bound.
    check_overflow(1, &[
        t.le(t.add(v(0), big.clone()), big),
        t.le(lit(1), t.m(lit(2), v(0))),
    ]);
}

#[test]
fn shared_dag_stays_linear_and_opaque_head_rejects_fast() {
    let t = Fixture::new();
    // Depth-25 shared DAG: 2^25 tree paths, 26 distinct nodes.
    let mut dag = v(0);
    for _ in 0..25 {
        dag = t.add(dag.clone(), dag);
    }
    // Proving a bound over a shared DAG stays linear in distinct nodes.
    let goal = t.le(dag.clone(), dag.clone());
    prove_large(&t.l, &[n()], &goal, 100_000).unwrap();
    // An opaque head applied to a huge DAG is rejected before descending into its argument.
    let opaque = t.lt(c(900).app(dag.clone()), lit(10));
    assert_eq!(prove(&t.l, &[n()], &opaque, 100), Err(Unsupported));
    // Unsupported goal rejects before inspecting unrelated hypotheses.
    let big_ctx = vec![n(), t.le(c(900).app(dag), lit(1))];
    assert_eq!(prove(&t.l, &big_ctx, &opaque, 100), Err(Unsupported));
}

#[test]
fn deep_shared_dag_and_unary_elim_nat_guard() {
    let t = Fixture::new();
    // Depth-64 shared DAG passes without hitting the old depth-64 cap.
    let mut dag = v(0);
    for _ in 0..64 {
        dag = t.add(dag.clone(), dag);
    }
    let goal = t.le(dag.clone(), dag);
    prove_large(&t.l, &[n()], &goal, 1_000_000).unwrap();

    // O(1) predecessor `ElimNat` lowers large literals without unary countdown.
    let motive = lam(n(), n());
    let pred_step = lam(n(), lam(n(), v(1)));
    let pred_big = ElimNat(motive.clone(), z(), pred_step, lit(500_000)).expr();
    prove_large(&t.l, &[], &eq(pred_big, lit(499_999)), 100_000).unwrap();

    // Unrecognized `ElimNat` on a large literal rejects as Unsupported immediately
    // rather than peeling one-by-one until fuel exhaustion.
    let double_step = lam(n(), lam(n(), s(s(v(0)))));
    let slow_big = ElimNat(motive, z(), double_step, lit(500_000)).expr();
    assert_eq!(prove_large(&t.l, &[], &eq(slow_big, lit(1_000_000)), 100_000), Err(Unsupported));
}

