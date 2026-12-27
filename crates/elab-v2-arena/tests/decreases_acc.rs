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
            match h2 as λ (z: Nat, _: Le(b, z)) => Le(a, z) {
                ReflLe => h1,
                StepLe(d, h3) with (ih) => StepLe(d, ih)
            }
        }

        fn lt_of_succ_le(a: Nat, b: Nat, h: Le(Succ(a), b)) -> Le(a, b) {
            le_trans(a, Succ(a), b, StepLe(a, ReflLe), h)
        }

        fn lt_pred_of_lt_succ(a: Nat, b: Nat, h: Le(Succ(a), Succ(b))) -> Le(a, b) {
            match h as λ (z: Nat, _: Le(Succ(a), z)) =>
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
                Zero => λ (y: Nat, hy: Le(y, Zero)) => {
                    Intro(y, λ (z: Nat, hz: Lt(z, y)) => {
                        let hlt: Le(Succ(z), Zero) = le_trans(Succ(z), y, Zero, hz, hy);
                        match hlt as λ (w: Nat, _: Le(Succ(z), w)) =>
                            match w { Zero => Acc(Nat, Lt, z), Succ(_) => Nat }
                        {
                            ReflLe => Zero,
                            StepLe(_, _) => Zero
                        }
                    })
                },
                Succ(k) with (ih) => λ (y: Nat, hy: Le(y, Succ(k))) => {
                    Intro(y, λ (z: Nat, hz: Lt(z, y)) => {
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
            (match n as λ (z: Nat) => ((y: Nat) -> Lt(y, z) -> Nat) -> Nat {
                Zero => λ _ => Zero,
                Succ(m) => λ (r: (y: Nat) -> Lt(y, Succ(m)) -> Nat) =>
                    (match m as λ (w: Nat) => ((y: Nat) -> Lt(y, Succ(w)) -> Nat) -> Nat {
                        Zero => λ _ => Zero,
                        Succ(k) => λ (r2: (y: Nat) -> Lt(y, Succ(Succ(k))) -> Nat) =>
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

        theorem halve_zero: halve(0) == 0 { Refl() }
        theorem halve_one: halve(1) == 0 { Refl() }
        theorem halve_two: halve(2) == 1 { Refl() }
        theorem halve_four: halve(4) == 2 { Refl() }
        theorem halve_five: halve(5) == 2 { Refl() }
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

#[test]
fn decreases_halve_and_countdown_replay_via_acc() {
    let src = "
        fn halve(n: Nat) -> Nat decreases n {
            match n {
                0 => 0,
                1 => 0,
                Succ(Succ(k)) => Succ(halve(k))
            }
        }

        fn countdown(n: Nat) -> Nat decreases n {
            match n {
                Zero => 0,
                Succ(k) => countdown(k)
            }
        }

        theorem halve_zero: halve(0) == 0 { Refl() }
        theorem halve_one: halve(1) == 0 { Refl() }
        theorem halve_two: halve(2) == 1 { Refl() }
        theorem halve_four: halve(4) == 2 { Refl() }
        theorem halve_five: halve(5) == 2 { Refl() }
        theorem countdown_three: countdown(3) == 0 { Refl() }
    ";
    let mut batch = vec![];
    let mut m = Module::default();
    let parsed = parse_file(src);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    m.extend_with(&parsed, |d| batch.push(d)).unwrap();
    assert!(m.lookup("halve").is_some());
    assert!(m.lookup("countdown").is_some());
    // Prelude + both functions + all 6 theorems replay cleanly in standalone K1.
    let decls = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&decls).unwrap();
    let replayed = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(replayed.len(), m.len());
}

#[test]
fn decreases_multiparam_sum_measure_replays() {
    let src = "
        fn gap(a: Nat, b: Nat) -> Nat decreases a + b {
            match a {
                0 => match b {
                    0 => 0,
                    Succ(k) => gap(0, k)
                },
                Succ(k) => gap(k, b)
            }
        }

        theorem gap_two_three: gap(2, 3) == 0 { Refl() }
    ";
    let mut batch = vec![];
    let mut m = Module::default();
    let parsed = parse_file(src);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    m.extend_with(&parsed, |d| batch.push(d)).unwrap();
    let decls = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&decls).unwrap();
    let replayed = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(replayed.len(), m.len());
}

#[test]
fn decreases_rejects_non_decreasing_calls_atomically() {
    let src = "fn loop_bad(n: Nat) -> Nat decreases n { loop_bad(n) }";
    let parsed = parse_file(src);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let mut m = Module::default();
    let err = m.extend(&parsed).unwrap_err();
    assert!(err.message.contains("decreases proof failed"), "{}", err.message);
    assert_eq!(&src[err.span.start as usize..err.span.end as usize], "loop_bad(n)");
    assert!(m.lookup("loop_bad").is_none());
    assert!(m.lookup("loop_bad#step").is_none());
    assert!(m.is_empty());

    let src2 = "fn bad_step(n: Nat) -> Nat decreases n { match n { 0 => 0, Succ(k) => bad_step(Succ(k)) } }";
    let parsed2 = parse_file(src2);
    assert!(parsed2.errors.is_empty(), "{:?}", parsed2.errors);
    let mut m2 = Module::default();
    let err2 = m2.extend(&parsed2).unwrap_err();
    assert!(err2.message.contains("decreases proof failed"), "{}", err2.message);
    assert_eq!(&src2[err2.span.start as usize..err2.span.end as usize], "bad_step(Succ(k))");
    assert!(m2.lookup("bad_step").is_none());
    assert!(m2.lookup("bad_step#step").is_none());
    assert!(m2.is_empty());
}

#[test]
fn decreases_rejects_unsupported_forms() {
    // A type in place of a value.
    let src = "fn bad_m(n: Nat) -> Nat decreases Nat { n }";
    let parsed = parse_file(src);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let mut m = Module::default();
    let err = m.extend(&parsed).unwrap_err();
    assert_eq!(err.message, "this can't be what gets smaller: `Nat` is a type, and a value has to get smaller. Write the one that does at each call, as in `decreases n`");
    assert!(m.lookup("bad_m").is_none());
    assert!(m.is_empty());

    // An instance has no name to call.
    let src2 = "class C<A> { c: A -> Nat } inst fn bad_i(n: Nat) -> C<Nat> decreases n { C { c: λ x => n } }";
    let parsed2 = parse_file(src2);
    assert!(parsed2.errors.is_empty(), "{:?}", parsed2.errors);
    let err2 = Module::default().extend(&parsed2).unwrap_err();
    assert!(err2.message.contains("instance decreases is not supported"), "{}", err2.message);
}

/// A theorem is one opaque declaration, without a step or an equation.
#[test]
fn a_theorem_can_have_a_measure() {
    let parsed = parse_file("theorem t(n: Nat): n == n decreases n { match n { 0 => Refl(), Succ(k) => { have h := t(k); Refl() } } }");
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let mut m = Module::default();
    m.extend(&parsed).unwrap();
    assert_eq!(m.lookup("t"), Some(m.len() as u32 - 1));
    for name in ["t_eq", "t#step", "t#agrees"] { assert!(m.lookup(name).is_none(), "{name}"); }
}

#[test]
fn decreases_rollback_preserves_prior_omega_and_module_state() {
    let mut batch = vec![];
    let mut m = Module::default();

    let first = parse_file("theorem t1: 1 + 2 == 3 { by omega() }");
    assert!(first.errors.is_empty());
    m.extend_with(&first, |d| batch.push(d)).unwrap();
    let count_after_t1 = m.len();

    let bad = parse_file("fn loop_bad(n: Nat) -> Nat decreases n { loop_bad(n) }");
    assert!(bad.errors.is_empty());
    assert!(m.extend_with(&bad, |d| batch.push(d)).is_err());
    assert_eq!(m.len(), count_after_t1);
    assert!(m.lookup("loop_bad").is_none());

    let ok = parse_file("
        fn countdown(n: Nat) -> Nat decreases n {
            match n {
                0 => 0,
                Succ(k) => countdown(k)
            }
        }
        theorem c2: countdown(2) == 0 { Refl() }
        theorem t2: 2 + 2 == 4 { by omega() }
    ");
    assert!(ok.errors.is_empty());
    m.extend_with(&ok, |d| batch.push(d)).unwrap();
    assert!(m.lookup("countdown").is_some());

    let bad2 = parse_file("fn bad2(n: Nat) -> Nat decreases n { bad2(n) }");
    assert!(bad2.errors.is_empty());
    let count_before_bad2 = m.len();
    assert!(m.extend_with(&bad2, |d| batch.push(d)).is_err());
    assert_eq!(m.len(), count_before_bad2);
    assert!(m.lookup("bad2").is_none());

    let t3 = parse_file("theorem t3: countdown(1) == 0 { Refl() }");
    assert!(t3.errors.is_empty());
    m.extend_with(&t3, |d| batch.push(d)).unwrap();

    let decls = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
}

#[test]
fn unfolding_is_usable_on_open_arguments_without_axioms() {
    let ast = parse_file("
        inductive Bool { False, True }
        inductive Chain { End, Link(rest: Chain) }
        fn build(n: Nat, b: Bool) -> Chain decreases n {
            match n {
                Zero => End,
                Succ(k) => if b { Link(build(k,b)) } else { End }
            }
        }
        theorem open_step(k: Nat): build(Succ(k),True) == Link(build(k,True)) { build_eq(Succ(k),True) }
    ");
    assert!(ast.errors.is_empty(), "{:?}",ast.errors);
    let mut m = Module::default();
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    // `build#agrees` comes between.
    assert_eq!(m.lookup("build_eq"),m.lookup("build").map(|i| i+2));
    let decls = m.reference_batch(0,&batch).unwrap();
    assert!(!decls.iter().any(|d| matches!(d,heather_k1::Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(wire::replay(&bytes,wire::Limits::default()).unwrap().len(),m.len());
}

#[test]
fn an_equation_collision_is_atomic() {
    let mut m = Module::default();
    m.extend(&parse_file("fn keep_eq -> Nat { 0 }")).unwrap();
    let before = m.len();
    let mut batch = vec![];
    let dup = parse_file("fn keep(n: Nat) -> Nat decreases n { n }");
    let err = m.extend_with(&dup,|d| batch.push(d)).unwrap_err();
    assert!(err.message.contains("comes with the equation `keep_eq`"),"{err:?}");
    assert!(batch.is_empty());
    assert_eq!(m.len(),before);
    assert!(m.lookup("keep#step").is_none());
}

#[test]
fn equation_failure_does_not_publish_the_step_or_prelude() {
    // The two results are functions. The recursive argument depends on
    // the lambda binder, so pointwise congruence cannot lift through it.
    let ast = parse_file("
        fn higher(n: Nat, a: Nat) -> Nat -> Nat decreases n {
            match n {
                Zero => λ (x: Nat) => a,
                Succ(k) => λ (x: Nat) => higher(k,x)(a)
            }
        }
    ");
    assert!(ast.errors.is_empty(), "{:?}",ast.errors);
    let mut m = Module::default();
    let mut batch = vec![];
    let err = m.extend_with(&ast, |d| batch.push(d)).unwrap_err();
    assert!(err.message.contains("cannot prove higher_eq"),"{err:?}");
    assert!(batch.is_empty() && m.is_empty());
    assert!(m.lookup("higher#step").is_none());
    m.extend(&parse_file("fn higher(n: Nat) -> Nat decreases n { n }")).unwrap();
    assert!(m.lookup("higher_eq").is_some());
}

#[test]
fn a_parameter_hides_the_recursive_name() {
    let ast = parse_file("
        fn f(f: Nat, n: Nat) -> Nat decreases n { f }
        theorem parameter: f(7, 0) == 7 { Refl() }
    ");
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    Module::default().extend(&ast).unwrap();
}

/// The kernel computes such a call, however short it is. The proof that it ends
/// is closed to everyone else.
#[test]
fn a_type_can_depend_on_a_closed_call() {
    let start = "fn halve(n: Nat) -> Nat decreases n {
            match n { Zero => 0, Succ(m) => match m { Zero => 0, Succ(k) => Succ(halve(k)) } }
        }
        fn Small(n: Nat) -> Sort { match n { Zero => Unit, Succ(_) => Empty } }";
    let check = |theorem: &str| Module::default().extend_with(&parse_file(&format!("{start}\n{theorem}")), drop);
    check("theorem one: Small(halve(1)) { Triv } theorem two(h: Small(halve(2))): Empty { h }").unwrap();
    let e = check("theorem two: Small(halve(2)) { Triv }").unwrap_err();
    assert!(e.message.contains("type mismatch"), "{e:?}");
}
