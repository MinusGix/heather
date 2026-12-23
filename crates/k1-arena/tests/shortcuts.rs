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
