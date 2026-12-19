use heather_elab_v2::{Module, elaborate};
use heather_k1::wire;
use heather_syntax_v2::parse_file;

#[test]
fn rewriting_a_function_preserves_the_local_argument() {
    let src = "
        axiom f: Nat -> Nat;
        axiom g: Nat -> Nat;
        theorem pointwise(p: f == g, x: Nat): f(x) == g(x) = by { simp(p) };
    ";
    let mut decls = vec![];
    Module::default()
        .extend_with(&parse_file(src), |d| decls.push(d))
        .unwrap();
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(
        wire::replay(&bytes, wire::Limits::default()).unwrap().len(),
        3
    );
}

#[test]
fn failures_locate_the_call_or_rule_and_preserve_the_prefix() {
    let mut m =
        elaborate("axiom a: Nat; axiom b: Nat; axiom ab: a == b; axiom ba: b == a;").unwrap();
    for (call, span, reason) in [
        ("by { simp() }", "by { simp() }", "could not prove"),
        ("by { simp(a) }", "a", "equality rewrite rule"),
        ("by { simp(ab, ba) }", "by { simp(ab, ba) }", "budget"),
        ("by { simp(nope) }", "nope", "unknown"),
    ] {
        let src = format!("theorem result: a == b = {call};");
        let e = m.extend(&parse_file(&src)).unwrap_err();
        assert_eq!(&src.as_str()[e.span], span, "{e:?}");
        assert!(e.message.contains(reason), "{e:?}");
        assert_eq!(e.is_resource_error(), reason == "budget");
        assert!(m.lookup("result").is_none());
    }
    m.extend(&parse_file("theorem result: a == b = by { simp(ab) };"))
        .unwrap();
}

#[test]
fn producer_errors_point_to_the_failing_argument_or_goal() {
    let mut m = elaborate(
        "
        inductive Bool { False, True }
        axiom lower: Nat -> Nat -> Sort;
        axiom previous: Pi(|d: Nat| lower(Succ(d), d));
        axiom weaken: Pi(|d: Nat, j: Nat| lower(d, j) -> lower(Succ(d), j));
        fn Below(d: Nat, r: Nat -> Nat, s: Nat -> Nat) -> Sort {
            Pi(|j: Nat| lower(d, j) -> s(j) == r(j))
        }
    ",
    )
    .unwrap();
    for (goal, call, blame, reason) in [
        ("a == b", "finite_cases(a, b)", "", "a = False, b = True"),
        ("a == a", "finite_cases(a, a)", "a", "duplicate"),
        ("d == d", "finite_cases(d)", "d", "two-constructor"),
        ("a == a", "finite_cases(True)", "True", "local variable"),
        (
            "a == a",
            "expose(previous)",
            "previous",
            "reducible definition",
        ),
        ("a == b", "expose(Below)", "", "could not prove"),
        ("b == a", "rewrite_exact(eq)", "eq", "no match"),
        ("a == a", "rewrite_exact(eq)", "", "endpoint mismatch"),
        (
            "Below(d, r, t)",
            "frame(previous, weaken, p, gap)",
            "gap",
            "destination gap",
        ),
        (
            "Below(d, r, t)",
            "frame(previous, weaken, p, wrong)",
            "wrong",
            "endpoint mismatch",
        ),
    ] {
        let block = format!("by {{ {call} }}");
        let src = format!(
            "theorem bad(a: Bool, b: Bool, eq: a == b, d: Nat,
            r: Nat -> Nat, s: Nat -> Nat, t: Nat -> Nat,
            p: Below(d, r, s), gap: Below(Succ(Succ(d)), s, t),
            wrong: Below(Succ(d), r, t)): {goal} = {block};"
        );
        let e = m.extend(&parse_file(&src)).unwrap_err();
        let expected = if blame.is_empty() { &block } else { blame };
        assert_eq!(&src.as_str()[e.span], expected, "{call} {e:?}");
        assert!(e.message.contains(reason), "{call} {e:?}");
        assert!(m.lookup("bad").is_none());
    }
}
