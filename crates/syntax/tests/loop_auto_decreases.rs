//! Parse-level facts of a `while` with no `decreases` whose measure the
//! parser infers (issues/loop-auto-decreases-and-monotonicity.md,
//! crates/syntax/src/loop_measure.rs): which loops become measured loops and
//! which stay their carrier's, what a nested loop is given to keep, and the
//! refusal a whole file's parse owns. What the loops mean is probed in
//! Heather, `lib/_tests/std/core/loop_auto_decreases_tests.hthr`.
use heather_syntax::parse_file;

fn parsed(src: &str) -> String { format!("{:?}", parse_file(src).unwrap_or_else(|e| panic!("{src}: {}", e.msg))) }

#[test]
fn a_standard_while_is_a_measured_loop() {
    for src in [
        "fn f(n: Nat) -> Nat { let mut i = 0; while i < n { i := i + 1 } i }",
        "fn f(n: Nat) -> Nat { let mut k = n; while 0 < k { k := k - 1 } k }",
        "fn f(a, b: Nat) -> Nat { let mut lo = a; let mut hi = b; while lo < hi { if c { lo := lo + 1 } else { hi := hi - 1 } } lo }",
        // A conjunct of the test, and a `break` beside the step.
        "fn f(n: Nat) -> Nat { let mut i = 0; while i < n && p(i) { i := i + 1 } i }",
        "fn f(n: Nat) -> Nat { let mut i = 0; while i < n { if p(i) { break } i := i + 1 } i }",
    ] {
        let out = parsed(src);
        assert!(out.contains("\\0auto_measure") && out.contains("\\0loop"), "{src}: {out}");
        assert!(!out.contains("Iterate::then"), "{src} stays a carrier loop: {out}");
    }
}

#[test]
fn a_loop_with_no_standard_measure_stays_its_carriers() {
    for src in [
        // `<=` is not read (a carrier's counting loops are written so).
        "fn f(k: Nat) -> P { let mut n = 0; while n + 1 <= k { n := n + 1 } r(n) }",
        // A bind in the body: the loop runs in the carrier.
        "fn f(k: Nat, t: T) -> P { let mut i = 0; while i < k { let x <- t; i := i + x + 1 } r(i) }",
        // The step does not always rise.
        "fn f(k: Nat) -> P { let mut i = 0; while i < k { if c { i := i + 1 } } r(i) }",
    ] {
        let out = parsed(src);
        assert!(out.contains("Iterate::then") && !out.contains("\\0auto_measure"), "{src}: {out}");
    }
}

#[test]
fn a_nested_loop_keeps_what_the_outer_one_reads() {
    // The inner loop is given `__startN <= i` and `i <= n` over a snapshot
    // taken before it, and the outer pass is lowered into the branch's arms.
    let src = "fn f(n: Nat) -> Nat { let mut i = 0; while i < n { if p(i) { i := i + 1 } \
               else { i := i + 1; while i < n { if p(i) { break } i := i + 1 } } } i }";
    let out = parsed(src);
    assert!(out.contains("__start"), "no snapshot: {out}");
    assert!(out.matches("\\0next").count() >= 2, "the pass is not spread into the arms: {out}");
    // A written measure is read the same way.
    let src = "fn f(n: Nat) -> Nat { let mut i = 0; while i < n decreases n - i { i := i + 1; \
               while i < n decreases n - i { i := i + 1 } } i }";
    assert!(parsed(src).contains("__start"));
    // A nested loop that does not move what the measure reads is left alone.
    let src = "fn f(n: Nat) -> Nat { let mut i = 0; let mut j = 0; while i < n { i := i + 1; \
               while j < n { j := j + 1 } } i }";
    assert!(!parsed(src).contains("__start"));
}

#[test]
fn an_exit_from_a_loop_with_no_measure_says_what_was_not_inferred() {
    let error = parse_file("fn f(n: Nat) -> Nat { let mut i = 0; let mut k = 0; while i < n { if c { break } k := k + 1 } k }")
        .unwrap_err();
    assert!(error.msg.contains("no measure was inferred") && error.msg.contains("neither side of its `<`"), "{}", error.msg);
}
