#![forbid(unsafe_code)]
//! Definitions that are almost an operation with a shortcut. Whether they get
//! one or not, they must compute what they say.
mod build;
use build::*;
use k1::{Expr, LevelExpr as L, Node::*};
use k1_arena::Arena;

/// Recursions that keep a number and a bit, with every small change to the
/// start and to the two cases of the step. Only the right ones halve.
#[test]
fn halving() {
    type Case = (u64, u64, u32);
    // `(from, add, bit)`: the number is `from * half + add`.
    let cases: Vec<Case> = [0, 1].into_iter().flat_map(|from| (0..3).flat_map(move |add| (0..2).map(move |bit| (from, add, bit)))).collect();
    let run = |start: (u64, u32), even: Case, odd: Case, n: u64| (0..n).fold(start, |(half, bit), _| {
        let (from, add, bit) = if bit == 0 { even } else { odd };
        (from * half + add, bit)
    });
    let mut found = 0;
    for start in [(0, 0), (0, 1), (1, 0)] {
        for &even in &cases {
            for &odd in &cases {
                let mut db = Arena::new(true);
                let halves = Halving::new(&mut db);
                let pair = || con(halves.pair);
                let (half, bit) = (con(halves.pair + 2).app(v(0)), con(halves.pair + 3).app(v(0)));
                let arm = |(from, add, bit): Case| {
                    let number = (0..add).fold(if from == 1 { half.clone() } else { lit(0) }, |x, _| succ(x));
                    halves.make(number, bit)
                };
                let step = Const(halves.bit + 3, vec![L::zero()]).expr().apps([lam(con(halves.bit), pair()), arm(even), arm(odd), bit]);
                let body = ElimNat(lam(nat(), pair()), halves.make(lit(start.0), start.1), lam(nat(), lam(pair(), step)), v(0)).expr();
                let id = insert(&mut db, &def(pi(nat(), pair()), lam(nat(), body)), GAS).unwrap().start;
                let halves_all = (0..12).all(|n| run(start, even, odd, n) == (n / 2, (n % 2) as u32 ^ start.1)) && start.0 == 0;
                assert_eq!(db.shortcut(id), halves_all, "{start:?}, {even:?}, {odd:?}");
                found += usize::from(halves_all);
                for n in 0..7 {
                    let (half, bit) = run(start, even, odd, n);
                    let r = same(&mut db, &con(id).app(lit(n)), &halves.make(lit(half), bit));
                    assert_eq!(r, Ok(true), "{start:?}, {even:?}, {odd:?} at {n}");
                }
            }
        }
    }
    assert_eq!(found, 2);
}

/// The same for recursions like multiplication and power.
#[test]
fn products_and_powers() {
    let rec = |base: Expr, step: Expr, n: Expr| ElimNat(lam(nat(), nat()), base, lam(nat(), lam(nat(), step)), n).expr();
    let add = |a: Expr, b: Expr| rec(b, succ(v(0)), a);
    let binary = |body: Expr| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), body)));
    let mut found = [0; 2];
    for start in 0..3 {
        for more in 0..2 {
            for twice in [false, true] {
                let mut db = Arena::new(true);
                // The right one first: a power needs it. Inside a step the
                // variables are the answer so far, the count, and `y` and `x`.
                let product = |start: u64, more: u64, twice: bool| {
                    let ih = (0..more).fold(v(0), |x, _| succ(x));
                    binary(rec(lit(start), add(v(2), if twice { add(v(2), ih) } else { ih }), v(1)))
                };
                insert(&mut db, &product(0, 0, false), GAS).unwrap();
                assert!(db.shortcut(0));
                insert(&mut db, &product(start, more, twice), GAS).unwrap();
                let once = con(0).apps([v(3), v(0)]);
                let ih = (0..more).fold(once.clone(), |x, _| succ(x));
                insert(&mut db, &binary(rec(lit(start), if twice { con(0).apps([v(3), ih]) } else { ih }, v(0))), GAS).unwrap();
                let right = [(start, more, twice) == (0, 0, false), (start, more, twice) == (1, 0, false)];
                assert_eq!([db.shortcut(1), db.shortcut(2)], right, "{start}, {more}, {twice}");
                for (n, right) in found.iter_mut().zip(right) { *n += usize::from(right); }
                let times = if twice { 2 } else { 1 };
                for (a, b) in [(0, 0), (0, 3), (1, 0), (3, 0), (1, 4), (3, 2), (2, 3)] {
                    let mul = (0..a).fold(start, |x, _| times * b + x + more);
                    let pow = (0..b).fold(start, |x, _| (a * x + more) * if twice { a } else { 1 });
                    for (id, r) in [(1, mul), (2, pow)] {
                        assert_eq!(same(&mut db, &con(id).apps([lit(a), lit(b)]), &lit(r)), Ok(true), "{id} at {a} and {b}: {start}, {more}, {twice}");
                    }
                }
            }
        }
    }
    assert_eq!(found, [1, 1]);
}

/// Recursions like subtraction count both numbers down at once. Every small
/// change to what the step does with them must compute what it says.
#[test]
fn counting_two_numbers_down() {
    // Inside the step, outermost first: `k`, `ih`, `m`, `j` and `last`, the
    // answer for `j` and the same `k`.
    #[derive(Clone, Copy, Debug)]
    enum Arg { J, NextJ, Last, M, K, Two }
    use Arg::*;
    // The answer for `n` and `m`, with `ih(arg)` or `Succ(arg)` in the step.
    fn run(n: u64, m: u64, arg: Arg, down: bool, end: Arg) -> u64 {
        if n == 0 { return m + 5; }
        let k = n - 1;
        let pick = |arg, m, j, last| match arg { J => j, NextJ => j + 1, Last => last, M => m, K => k, Two => 2 };
        (0..m).fold(pick(end, m, 0, 0), |last, j| {
            // At the end there is no `j`, and only `m` and `k` are used.
            let x = pick(arg, m, j, last);
            if down { run(k, x, arg, down, end) } else { x + 1 }
        })
    }
    let mut db = Arena::new(true);
    let fun = || pi(nat(), nat());
    for end in [K, M, Two] {
        for arg in [J, NextJ, Last, M, K, Two] {
            for down in [true, false] {
                let x = match arg { J => v(1), NextJ => succ(v(1)), Last => v(0), M => v(2), K => v(4), Two => lit(2) };
                let z = match end { K => v(2), M => v(0), _ => lit(2) };
                let next = if down { v(3).app(x) } else { succ(x) };
                let inner = ElimNat(lam(nat(), nat()), z, lam(nat(), lam(nat(), next)), v(0)).expr();
                let step = lam(nat(), lam(fun(), lam(nat(), inner)));
                let base = lam(nat(), (0..5).fold(v(0), |x, _| succ(x)));
                let f = lam(nat(), ElimNat(lam(nat(), fun()), base, step, v(0)).expr());
                let id = insert(&mut db, &def(pi(nat(), fun()), f), GAS).unwrap().start;
                // Counting down from the last answer grows like a tower of powers.
                let most = if matches!(arg, Last) { 3 } else { 5 };
                for (n, m) in (0..most).flat_map(|n| (0..5).map(move |m| (n, m))) {
                    let r = run(n, m, arg, down, end);
                    let r = same(&mut db, &con(id).apps([lit(n), lit(m)]), &lit(r));
                    assert_eq!(r, Ok(true), "{arg:?}, {down}, {end:?} at {n} and {m}");
                }
            }
        }
    }
}

/// Repeated invariant addition in `ElimNat` (`λ _ ih. add c ih` and inline
/// `ElimNat _ ih succ_step c`) must collapse in O(1) without firing on
/// reversed, binder-dependent, or damaged addition steps.
#[test]
fn repeated_addition_step() {
    use k1::{Decl as KDecl, Env, Fuel};
    let rec = |base: Expr, step: Expr, n: Expr| ElimNat(lam(nat(), nat()), base, lam(nat(), lam(nat(), step)), n).expr();
    let inline_add = |a: Expr, b: Expr| rec(b, succ(v(0)), a);
    let binary = |body: Expr| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), body)));
    let small_eq = |small: &Env, arity: usize, a: &Expr, b: &Expr| {
        let wrap = |mut e: Expr| { for _ in 0..arity { e = lam(nat(), e); } e };
        small.def_eq(0, &wrap(a.clone()), &wrap(b.clone()), GAS)
    };

    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    let mut small = Env::default();
    let add_decl = binary(inline_add(v(1), v(0)));
    let add_id = insert(&mut db, &add_decl, GAS).unwrap().start;
    small.add(&add_decl, GAS).unwrap();
    let add = |a: Expr, b: Expr| con(add_id).apps([a, b]);

    // Huge literal count with `add c ih` (the exact Hotspot A shape: `(2^63 - 1) * 2`).
    let big_n: u64 = (1u64 << 63) - 1;
    let unfolded_mul2 = rec(lit(0), add(lit(2), v(0)), lit(big_n));
    let before = db.unary_nat_steps;
    let got = db.evaluate_nat(0, &[], &unfolded_mul2, &mut Fuel::new(10_000)).unwrap();
    assert_eq!(got, lit(big_n * 2));
    assert_eq!(db.unary_nat_steps - before, 0);

    // Overflowing `u64` product (`big_n * 3` -> `NatBig`) and `c = 0`.
    let before = db.unary_nat_steps;
    let big3 = rec(lit(5), add(lit(3), v(0)), lit(big_n));
    let expected = add(lit(5), add(lit(big_n), add(lit(big_n), lit(big_n))));
    assert_eq!(same(&mut db, &big3, &expected), Ok(true));
    assert_eq!(db.unary_nat_steps - before, 0);

    let zero_step = rec(lit(42), add(lit(0), v(0)), lit(big_n));
    let before = db.unary_nat_steps;
    assert_eq!(db.evaluate_nat(0, &[], &zero_step, &mut Fuel::new(10_000)).unwrap(), lit(42));
    assert_eq!(db.unary_nat_steps - before, 0);

    // Inline `ElimNat` addition and closed non-literal addend (`add 1 2`).
    let before = db.unary_nat_steps;
    let inline = rec(lit(7), inline_add(add(lit(1), lit(2)), v(0)), lit(1_000_000));
    assert_eq!(db.evaluate_nat(0, &[], &inline, &mut Fuel::new(10_000)).unwrap(), lit(3_000_007));
    assert_eq!(db.unary_nat_steps - before, 0);

    // Outer `Var` addend (`λ y. ElimNat _ 0 (λ _ ih. add y ih) big_n`) on known and unknown `y`.
    let bound_addend = lam(nat(), rec(lit(0), add(v(2), v(0)), lit(1_000_000)));
    let before = db.unary_nat_steps;
    assert_eq!(db.evaluate_nat(0, &[], &bound_addend.clone().app(lit(9)), &mut Fuel::new(10_000)).unwrap(), lit(9_000_000));
    assert_eq!(db.unary_nat_steps - before, 0);
    assert_eq!(db.evaluate_nat(0, &[], &bound_addend.clone().app(lit(0)), &mut Fuel::new(10_000)).unwrap(), lit(0));
    // Unknown `y` and `2 + y` must stay stuck cleanly and match `k1`.
    let ctx = vec![nat()];
    let on_x = rec(lit(0), add(v(2), v(0)), lit(3));
    let on_x_unfolded = add(v(0), add(v(0), add(v(0), lit(0))));
    assert_eq!(db.agree(0, &ctx, &on_x, &on_x_unfolded, &mut Fuel::new(GAS)), Ok(true));
    assert_eq!(small_eq(&small, 1, &on_x, &on_x_unfolded), Ok(true));
    let plus_y = add(lit(2), v(0));
    let with_plus_y = lam(nat(), rec(lit(0), add(v(2), v(0)), lit(3))).app(plus_y.clone());
    let expected_plus_y = add(plus_y.clone(), add(plus_y.clone(), add(plus_y, lit(0))));
    assert_eq!(db.agree(0, &ctx, &with_plus_y, &expected_plus_y, &mut Fuel::new(GAS)), Ok(true));
    assert_eq!(small_eq(&small, 1, &with_plus_y, &expected_plus_y), Ok(true));

    // Open target `big_n + x` with unknown `x`: collapses to `2*big_n + rec ... x`.
    let open_target = rec(lit(0), add(lit(2), v(0)), add(lit(big_n), v(0)));
    let tail = rec(lit(0), add(lit(2), v(0)), v(0));
    let rhs_ok = add(lit(big_n * 2), tail.clone());
    let rhs_bad = add(lit(big_n * 2 + 1), tail.clone());
    let before = db.unary_nat_steps;
    assert_eq!(db.agree(0, &ctx, &open_target, &rhs_ok, &mut Fuel::new(GAS)), Ok(true));
    assert_eq!(db.unary_nat_steps - before, 0);
    assert_eq!(db.agree(0, &ctx, &open_target, &rhs_bad, &mut Fuel::new(GAS)), Ok(false));
    // Zero addend with open target `big_n + x`: equals `tail`, NOT `0`.
    let open_zero = rec(lit(0), add(lit(0), v(0)), add(lit(big_n), v(0)));
    let tail_zero = rec(lit(0), add(lit(0), v(0)), v(0));
    let before = db.unary_nat_steps;
    assert_eq!(db.agree(0, &ctx, &open_zero, &tail_zero, &mut Fuel::new(GAS)), Ok(true));
    assert_eq!(db.unary_nat_steps - before, 0);
    assert_eq!(db.agree(0, &ctx, &open_zero, &lit(0), &mut Fuel::new(GAS)), Ok(false));

    // Misuse 1: reversed `add ih 2` must NOT collapse when `base = x` is stuck (`add x 2 != Succ(Succ(x))`).
    let reversed = rec(v(0), add(v(0), lit(2)), lit(1));
    let two_succ = succ(succ(v(0)));
    assert_eq!(db.agree(0, &ctx, &reversed, &two_succ, &mut Fuel::new(GAS)), Ok(false));
    assert_eq!(small_eq(&small, 1, &reversed, &two_succ), Ok(false));

    // Misuse 2: step mentioning `k` (`Var(1)`) or `ih` (`Var(0)`) in the addend must NOT collapse.
    let triangular = rec(lit(0), add(v(1), v(0)), lit(6));
    assert_eq!(same(&mut db, &triangular, &lit(15)), Ok(true));
    let doubling = rec(lit(1), add(v(0), v(0)), lit(5));
    assert_eq!(same(&mut db, &doubling, &lit(32)), Ok(true));

    // Misuse 3: damaged `add` definitions must not match `is_add_def`.
    let damaged = [
        binary(rec(succ(v(0)), succ(v(0)), v(1))),           // base is `Succ y`
        binary(rec(v(0), succ(succ(v(0))), v(1))),           // step adds 2
        binary(rec(v(0), succ(v(0)), v(0))),                 // recurses on `y` instead of `x`
        binary(rec(v(1), succ(v(0)), v(0))),                 // flipped args
        KDecl::Def {
            univ_params: 1,
            ty: pi(nat(), pi(nat(), nat())),
            body: lam(nat(), lam(nat(), inline_add(v(1), v(0)))),
            reducible: true,
        },
    ];
    for (idx, d) in damaged.into_iter().enumerate() {
        let id = insert(&mut db, &d, GAS).unwrap().start;
        small.add(&d, GAS).unwrap();
        let f = if idx == 4 { Const(id, vec![L::zero()]).expr() } else { con(id) };
        let lhs = rec(v(0), f.clone().apps([lit(2), v(0)]), lit(3));
        let rhs = add(lit(6), v(0));
        let fast = db.agree(0, &ctx, &lhs, &rhs, &mut Fuel::new(GAS));
        let slow = small_eq(&small, 1, &lhs, &rhs);
        assert_eq!(fast, slow, "damaged add #{idx}");
        if idx < 4 {
            assert_eq!(fast, Ok(false), "damaged add #{idx} must not equal +6");
        }
    }
}

/// `Op::Mul` on `(n + x) * m` with unknown `x` and known `m` must collapse to
/// `n * m + x * m` (or `x * 0` for `m = 0`) in O(1) without unary peeling.
#[test]
fn mul_with_stuck_plus() {
    use k1::{Env, Fuel};
    let rec = |base: Expr, step: Expr, n: Expr| ElimNat(lam(nat(), nat()), base, lam(nat(), lam(nat(), step)), n).expr();
    let inline_add = |a: Expr, b: Expr| rec(b, succ(v(0)), a);
    let binary = |body: Expr| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), body)));
    let small_eq = |small: &Env, arity: usize, a: &Expr, b: &Expr| {
        let wrap = |mut e: Expr| { for _ in 0..arity { e = lam(nat(), e); } e };
        small.def_eq(0, &wrap(a.clone()), &wrap(b.clone()), GAS)
    };

    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    let mut small = Env::default();
    let mul_decl = binary(rec(lit(0), inline_add(v(2), v(0)), v(1)));
    let mul_id = insert(&mut db, &mul_decl, GAS).unwrap().start;
    small.add(&mul_decl, GAS).unwrap();
    assert!(db.shortcut(mul_id));
    let mul = |a: Expr, b: Expr| con(mul_id).apps([a, b]);

    let ctx = vec![nat()];
    let big_n: u64 = (1u64 << 63) - 1;
    // `(big_n + x) * m == (big_n * m) + (x * m)` for small and overflowing `m`.
    for m in [1u64, 2, 7] {
        let lhs = mul(inline_add(lit(big_n), v(0)), lit(m));
        let rhs_ok = inline_add(mul(lit(big_n), lit(m)), mul(v(0), lit(m)));
        let rhs_step = inline_add(lit(m), mul(inline_add(lit(big_n - 1), v(0)), lit(m)));
        let rhs_bad = succ(rhs_ok.clone());
        let before = db.unary_nat_steps;
        assert_eq!(db.agree(0, &ctx, &lhs, &rhs_ok, &mut Fuel::new(GAS)), Ok(true));
        assert_eq!(db.agree(0, &ctx, &lhs, &rhs_step, &mut Fuel::new(GAS)), Ok(true));
        assert_eq!(db.unary_nat_steps - before, 0);
        assert_eq!(db.agree(0, &ctx, &lhs, &rhs_bad, &mut Fuel::new(GAS)), Ok(false));
    }
    // `m = 0`: `(big_n + x) * 0 == x * 0`, NOT `0`.
    let lhs0 = mul(inline_add(lit(big_n), v(0)), lit(0));
    let before = db.unary_nat_steps;
    assert_eq!(db.agree(0, &ctx, &lhs0, &mul(v(0), lit(0)), &mut Fuel::new(GAS)), Ok(true));
    assert_eq!(db.unary_nat_steps - before, 0);
    assert_eq!(db.agree(0, &ctx, &lhs0, &lit(0), &mut Fuel::new(GAS)), Ok(false));

    // Differential check against `k1` on small `n` with unknown `x`, `y`, and `2 + y`.
    let ctx2 = vec![nat(), nat()];
    for n in 0..4u64 {
        let lhs = mul(inline_add(lit(n), v(1)), v(0));
        let mut unfolded = mul(v(1), v(0));
        for _ in 0..n { unfolded = inline_add(v(0), unfolded); }
        assert_eq!(db.agree(0, &ctx2, &lhs, &unfolded, &mut Fuel::new(GAS)), small_eq(&small, 2, &lhs, &unfolded));
        assert_eq!(db.agree(0, &ctx2, &lhs, &unfolded, &mut Fuel::new(GAS)), Ok(true));

        let y2 = inline_add(lit(2), v(0));
        let lhs2 = mul(inline_add(lit(n), v(1)), y2.clone());
        let mut unfolded2 = mul(v(1), y2.clone());
        for _ in 0..n { unfolded2 = inline_add(y2.clone(), unfolded2); }
        assert_eq!(db.agree(0, &ctx2, &lhs2, &unfolded2, &mut Fuel::new(GAS)), small_eq(&small, 2, &lhs2, &unfolded2));
        assert_eq!(db.agree(0, &ctx2, &lhs2, &unfolded2, &mut Fuel::new(GAS)), Ok(true));
    }
}

/// Fast `2^n` bit placement in `Op::Pow` must match `k1` and exact boundaries,
/// and return `Error::Overflow` past `MAX_WORDS`.
#[test]
fn powers_of_two() {
    use k1::{Env, Error, Fuel};
    let rec = |base: Expr, step: Expr, n: Expr| ElimNat(lam(nat(), nat()), base, lam(nat(), lam(nat(), step)), n).expr();
    let inline_add = |a: Expr, b: Expr| rec(b, succ(v(0)), a);
    let binary = |body: Expr| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), body)));

    let mut db = Arena::new(true);
    let mut small = Env::default();
    let mul_decl = binary(rec(lit(0), inline_add(v(2), v(0)), v(1)));
    let mul_id = insert(&mut db, &mul_decl, GAS).unwrap().start;
    small.add(&mul_decl, GAS).unwrap();
    let pow_decl = binary(rec(lit(1), con(mul_id).apps([v(0), v(3)]), v(0)));
    let pow_id = insert(&mut db, &pow_decl, GAS).unwrap().start;
    small.add(&pow_decl, GAS).unwrap();
    assert!(db.shortcut(pow_id));
    let pow = |a: Expr, n: Expr| con(pow_id).apps([a, n]);

    for n in 0..10u64 {
        let lhs = pow(lit(2), lit(n));
        let rhs = lit(1u64 << n);
        assert_eq!(same(&mut db, &lhs, &rhs), Ok(true));
        assert_eq!(small.def_eq(0, &lhs, &rhs, GAS), Ok(true));
    }
    // Word boundaries: 62, 63, 64, 65, 127, 128, 256, and bv_decide-scale 6833.
    assert_eq!(db.evaluate_nat(0, &[], &pow(lit(2), lit(63)), &mut Fuel::new(10_000)).unwrap(), lit(1u64 << 63));
    for n in [63u64, 64, 65, 127, 128, 255, 6832] {
        let prev = pow(lit(2), lit(n));
        let next = pow(lit(2), lit(n + 1));
        assert_eq!(same(&mut db, &next, &inline_add(prev.clone(), prev)), Ok(true), "2^{}", n + 1);
        assert_eq!(same(&mut db, &next, &succ(pow(lit(2), lit(n + 1)))), Ok(false));
    }
    // Past MAX_WORDS (64 * (1 << 14) = 1 << 20 bits) must return Overflow cleanly.
    let too_big = db.import(&pow(lit(2), lit(1u64 << 20))).unwrap();
    assert_eq!(db.whnf(0, too_big, GAS), Err(Error::Overflow));
}

