#![forbid(unsafe_code)]
//! Zero-axiom, zero-funext, zero-UIP foundation for `decreases` -> `Acc` lowering.
//! Verifies K1-checked `Acc`, `nat_lt_wf`, a non-structural `halve` function via
//! `Acc`'s native nominal recursor (`Intro(x, inv) with (ih)`), and `k1::wire` replay.
use heather_elab_v2_arena::Module;
use heather_k1::wire;
use heather_syntax_v2::parse_file;

#[test]
fn acc_nat_wf_and_non_structural_halve() {
    let src = "
        inductive Le(a: Nat): Nat -> Sort(0) {
            ReflLe: Le(a, a),
            StepLe(b: Nat, h: Le(a, b)): Le(a, Succ(b))
        }

        fn Lt(a: Nat, b: Nat) -> Sort(0) { Le(Succ(a), b) }

        fn le_trans(a: Nat, b: Nat, c: Nat, h1: Le(a, b), h2: Le(b, c)) -> Le(a, c) {
            match h2 : |z: Nat, _: Le(b, z)| Le(a, z) {
                ReflLe => h1,
                StepLe(d, h3) with (ih) => StepLe(d, ih)
            }
        }

        fn lt_of_succ_le(a: Nat, b: Nat, h: Le(Succ(a), b)) -> Le(a, b) {
            le_trans(a, Succ(a), b, StepLe(a, ReflLe), h)
        }

        fn lt_pred_of_lt_succ(a: Nat, b: Nat, h: Le(Succ(a), Succ(b))) -> Le(a, b) {
            match h : |z: Nat, _: Le(Succ(a), z)|
                match z { Zero => Le(a, b), Succ(w) => Le(a, w) }
            {
                ReflLe => ReflLe,
                StepLe(d, h1) => lt_of_succ_le(a, d, h1)
            }
        }

        // Standard K1 accessibility inductive — zero new kernel rules.
        inductive Acc(A: Sort(0), R: A -> A -> Sort(0)): A -> Sort(0) {
            Intro(x: A, inv: (y: A) -> R(y, x) -> Acc(A, R, y)): Acc(A, R, x)
        }

        fn nat_wf_all(n: Nat) -> (y: Nat) -> Le(y, n) -> Acc(Nat, Lt, y) {
            match n {
                Zero => |y: Nat, hy: Le(y, Zero)| {
                    Intro(y, |z: Nat, hz: Lt(z, y)| {
                        let hlt: Le(Succ(z), Zero) = le_trans(Succ(z), y, Zero, hz, hy);
                        match hlt : |w: Nat, _: Le(Succ(z), w)|
                            match w { Zero => Acc(Nat, Lt, z), Succ(_) => Nat }
                        {
                            ReflLe => Zero,
                            StepLe(_, _) => Zero
                        }
                    })
                },
                Succ(k) with (ih) => |y: Nat, hy: Le(y, Succ(k))| {
                    Intro(y, |z: Nat, hz: Lt(z, y)| {
                        let hsk: Le(Succ(z), Succ(k)) = le_trans(Succ(z), y, Succ(k), hz, hy);
                        ih(z, lt_pred_of_lt_succ(z, k, hsk))
                    })
                }
            }
        }

        fn nat_lt_wf(n: Nat) -> Acc(Nat, Lt, n) {
            nat_wf_all(n, n, ReflLe)
        }

        // Non-structural recursion step: halve(n) calls halve(n - 2) when n = S (S k).
        fn halve_step(n: Nat, rec: (y: Nat) -> Lt(y, n) -> Nat) -> Nat {
            (match n : |z: Nat| ((y: Nat) -> Lt(y, z) -> Nat) -> Nat {
                Zero => |_| Zero,
                Succ(m) => |r: (y: Nat) -> Lt(y, Succ(m)) -> Nat|
                    (match m : |w: Nat| ((y: Nat) -> Lt(y, Succ(w)) -> Nat) -> Nat {
                        Zero => |_| Zero,
                        Succ(k) => |r2: (y: Nat) -> Lt(y, Succ(Succ(k))) -> Nat|
                            Succ(r2(k, StepLe(Succ(k), ReflLe)))
                    })(r)
            })(rec)
        }

        // K1's nominal Acc recursor hands `ih` directly as the recursive caller!
        fn halve_acc(n: Nat, h: Acc(Nat, Lt, n)) -> Nat {
            match h {
                Intro(x, inv) with (ih) => halve_step(x, ih)
            }
        }

        fn halve(n: Nat) -> Nat { halve_acc(n, nat_lt_wf(n)) }

        theorem halve_zero: halve(0) == 0 = Refl();
        theorem halve_one: halve(1) == 0 = Refl();
        theorem halve_two: halve(2) == 1 = Refl();
        theorem halve_four: halve(4) == 2 = Refl();
        theorem halve_five: halve(5) == 2 = Refl();
    ";
    let mut batch = vec![];
    let mut m = Module::default();
    let parsed = parse_file(src);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    m.extend_with(&parsed, |d| batch.push(d)).unwrap();
    let decls = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(decls.len(), 16);
    assert_eq!(
        wire::replay(&bytes, wire::Limits::default()).unwrap().len(),
        21 // 2 IndBlocks (Le, Acc) expand to 7 kernel entries on replay.
    );
}
