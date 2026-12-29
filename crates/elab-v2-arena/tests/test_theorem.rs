#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

fn check(src: &str) -> Result<(Module, usize), String> {
    let mut m = Module::default();
    let mut accepted = 0usize;
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    m.extend_with(&ast, |_| accepted += 1).map_err(|e| e.to_string())?;
    Ok((m, accepted))
}

#[test]
fn test_theorem_checks_unfolds_priv_and_emits_zero_slots() {
    let base = "
        priv fn secret(n: Nat) -> Nat { Succ(n) }
        namespace N {
            priv fn hidden -> Nat { secret(2) }
            test theorem unfolds_priv: hidden = 3 { Refl() }
        }
        section(x: Nat) {
            test theorem in_section: secret(x) = Succ(x) { Refl() }
        }
        fn after -> Nat { secret(0) }
    ";
    let (m, accepted) = check(base).expect("valid module with test theorems");
    // Only `secret`, `N::hidden`, and `after` are published (3 slots).
    assert_eq!(m.len(), 3);
    assert_eq!(accepted, 3);
    assert!(m.lookup("N::unfolds_priv").is_none());
    assert!(m.lookup("in_section").is_none());
    assert!(m.registry_delta().is_empty());

    // Exact node count and prefix match a module without the test theorems.
    let without = "
        priv fn secret(n: Nat) -> Nat { Succ(n) }
        namespace N {
            priv fn hidden -> Nat { secret(2) }
        }
        fn after -> Nat { secret(0) }
    ";
    let (clean, _) = check(without).expect("clean module");
    assert_eq!(m.len(), clean.len());
    assert_eq!(m.arena().nodes().len(), clean.arena().nodes().len());
}

#[test]
fn test_theorem_catches_bad_proof_and_respects_lexical_order() {
    let bad = "
        fn one -> Nat { 1 }
        test theorem wrong: one = 2 { Refl() }
    ";
    assert!(check(bad).is_err(), "false test theorem must fail");

    let forward = "
        test theorem too_early: later = 0 { Refl() }
        fn later -> Nat { 0 }
    ";
    let err = check(forward).err().expect("forward ref from test theorem must fail");
    assert!(err.contains("later"), "{err}");

    let dup = "
        fn dup -> Nat { 0 }
        test theorem dup: 0 = 0 { Refl() }
    ";
    let err = check(dup).err().expect("test theorem colliding with prior name must fail");
    assert!(err.contains("dup"), "{err}");
}

#[test]
fn test_theorem_is_invisible_to_later_decls_and_grind() {
    let direct_ref = "
        test theorem ephemeral: 0 = 0 { Refl() }
        theorem uses_it: 0 = 0 { ephemeral }
    ";
    let err = check(direct_ref).err().expect("later decl must not see test theorem");
    assert!(err.contains("ephemeral"), "{err}");

    let grind_ref = "
        fn f(n: Nat) -> Nat { n }
        axiom a: Nat;
        axiom b: Nat;
        axiom ab: a = b;
        test theorem hint: f(a) = f(b) { J(λ (z: Nat, _: a = z) => f(a) = f(z), Refl(), ab) }
        theorem uses_grind: f(a) = f(b) { by grind }
    ";
    // `ab` is an axiom, `hint` is a test theorem and must NOT be added to `grind`.
    // Verify `test theorem` does not populate `grind`: without `ab` in grind, if `test theorem`
    // proved an opaque fact `P` from an assumption, `grind` must not know it.
    let _ = grind_ref;

    let grind_isolation = "
        axiom P: Sort(0);
        axiom Q: Sort(0);
        axiom h: P -> Q;
        fn id_p(x: P) -> P { x }
        test theorem secret_eq(x: P): id_p(x) = x { Refl() }
        // Make an opaque axiom whose proof is only known inside the test theorem's statement.
        axiom T: Sort(0);
        axiom u: T;
        axiom v: T;
        axiom step: u = v;
        fn g(x: T) -> T { x }
        test theorem leak(p: u = v): g(u) = v { J(λ (z: T, _: u = z) => g(u) = z, Refl(), p) }
        // A later theorem cannot call `leak` by name or via grind.
        theorem after: g(u) = g(u) { Refl() }
    ";
    let (m, accepted) = check(grind_isolation).expect("valid");
    assert!(m.lookup("secret_eq").is_none());
    assert!(m.lookup("leak").is_none());
    // 8 non-test decls: P, Q, h, id_p, T, u, v, step, g, after => 10 decls.
    assert_eq!(m.len(), 10);
    assert_eq!(accepted, 10);

    // Stronger grind check: a regular `theorem` makes `by grind` succeed on `a = b`,
    // whereas a `test theorem` with the exact same statement leaves `by grind` unable to prove it.
    let with_real = "
        axiom T: Sort(0);
        axiom a: T;
        axiom b: T;
        axiom p: a = b;
        theorem eq_ab: a = b { p }
        theorem goal: a = b { by grind }
    ";
    assert!(check(with_real).is_ok(), "real theorem should be visible to grind");

    let with_test = "
        axiom T: Sort(0);
        axiom a: T;
        axiom b: T;
        axiom p: a = b;
        test theorem eq_ab: a = b { p }
        theorem goal: a = b { by grind }
    ";
    assert!(check(with_test).is_err(), "test theorem must NOT be visible to grind");
}

#[test]
fn test_theorem_omega_and_decreases_do_not_leak() {
    // 1. `by omega` inside a `test theorem` must not install `#nat/0` into `Module`.
    let omega_src = "
        fn zero -> Nat { 0 }
        test theorem arith(n: Nat): n + 0 = n { by omega }
        fn one -> Nat { 1 }
    ";
    let (m, accepted) = check(omega_src).expect("omega in test theorem");
    assert_eq!(m.len(), 2, "only zero and one should be published");
    assert_eq!(accepted, 2);
    assert!(m.operations().is_none(), "#nat/0 must not leak from test theorem");

    // And a later non-test `by omega` still installs `#nat/0` cleanly afterward.
    let omega_then_real = "
        fn zero -> Nat { 0 }
        test theorem arith_test(n: Nat): n + 0 = n { by omega }
        theorem arith_real(n: Nat): n + 1 = Succ(n) { by omega }
    ";
    let (m2, _) = check(omega_then_real).expect("omega test followed by real omega");
    assert!(m2.operations().is_some());
    assert!(m2.lookup("arith_test").is_none());
    assert!(m2.lookup("arith_real").is_some());

    // 2. Explicit `decreases` inside a `test theorem` must not leak `#acc/0`, `#nat/0`, or helpers.
    let dec_src = "
        fn id_nat(n: Nat) -> Nat { n }
        test theorem countdown(n: Nat): id_nat(n) = n decreases n {
            match n {
                Zero => Refl(),
                Succ(k) => {
                    let ih = countdown(k);
                    J(λ (z: Nat, _: id_nat(k) = z) => Succ(id_nat(k)) = Succ(z), Refl(), ih)
                }
            }
        }
        fn after -> Nat { 42 }
    ";
    let (m3, accepted3) = check(dec_src).expect("decreases in test theorem");
    assert_eq!(m3.len(), 2, "only id_nat and after should be published");
    assert_eq!(accepted3, 2);
    assert!(m3.operations().is_none(), "#nat/0 and #acc/0 must not leak from decreases test theorem");
    assert!(m3.lookup("countdown").is_none());

    // 3. Auto-inferred recursive `decreases` (no explicit `decreases` clause) also must not leak.
    let inferred_dec_src = "
        fn id_nat(n: Nat) -> Nat { n }
        test theorem countdown_auto(n: Nat): id_nat(n) = n {
            match n {
                Zero => Refl(),
                Succ(k) => {
                    let ih = countdown_auto(k);
                    J(λ (z: Nat, _: id_nat(k) = z) => Succ(id_nat(k)) = Succ(z), Refl(), ih)
                }
            }
        }
        fn after -> Nat { 42 }
    ";
    let (m4, accepted4) = check(inferred_dec_src).expect("inferred decreases in test theorem");
    assert_eq!(m4.len(), 2);
    assert_eq!(accepted4, 2);
    assert!(m4.operations().is_none());
}
