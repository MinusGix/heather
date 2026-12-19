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

#[test]
fn calculations_and_sparse_congruence() {
    let mut m = elaborate("
        axiom f: Nat -> Nat -> Nat -> Nat;
        theorem calc(x: Nat, y: Nat, z: Nat, p: x == y, q: y == z): x == z =
            by { chain_eq(x, (y, p), (z, q)) };
        theorem empty(x: Nat): x == x = by { chain_eq(x) };
        theorem deep(x: Nat, y: Nat, z: Nat, p: x == y, q: y == z):
            f(x, 0, y) == f(y, 0, z) = by { congr_args(f, p, q) };
    ").unwrap();
    for (goal, call, blame, reason) in [
        ("x == z", "chain_eq(x, (y, p), (z, p))", "(z, p)", "step 2 expected y, got x"),
        ("x == z", "chain_eq(x, (z, p))", "(z, p)", "expected z, got y"),
        ("x == z", "chain_eq(x, (y, p))", "(y, p)", "after step 1"),
        ("x == z", "chain_eq(y, (z, q))", "y", "start expected x"),
        ("x == z", "chain_eq(x, (y, x))", "(y, x)", "step 1 expected equality"),
        ("x == z", "chain_eq(x, p)", "p", "expected (next, proof)"),
        ("f(x, 0, y) == f(y, 0, z)", "congr_args(f, p, p)", "p", "argument 3 expected y"),
        ("f(x, 0, y) == f(y, 0, z)", "congr_args(x, p, q)", "x", "matching heads"),
        ("f(x, 0, y) == f(y, 0, z)", "congr_args(f, p, q, x)", "x", "expected 2"),
    ] {
        let src = format!("theorem bad(x: Nat, y: Nat, z: Nat, p: x == y, q: y == z):
            {goal} = by {{ {call} }};");
        let e = m.extend(&parse_file(&src)).unwrap_err();
        assert_eq!(e.span.start as usize, src.rfind(blame).unwrap(), "{e:?}");
        assert_eq!(&src.as_str()[e.span], blame);
        assert!(e.message.contains(reason), "{call} {e:?}");
    }
}

#[test]
fn failed_rewrites_show_residual_endpoints() {
    let mut m = elaborate("
        axiom f: Nat -> Nat;
        axiom g: Nat -> Nat;
        axiom h: Nat -> Nat;
        axiom rule(x: Nat): f(x) == g(x);
        fn wrap(x: Nat) -> Nat { f(x) }
    ").unwrap();
    for (lhs,call) in [("f(x)", "simp(rule)"), ("wrap(x)", "expose(wrap, rule)")] {
        let block = format!("by {{ {call} }}");
        let src = format!("theorem bad(x: Nat): {lhs} == h(x) = {block};");
        let e = m.extend(&parse_file(&src)).unwrap_err();
        assert_eq!(&src.as_str()[e.span], block);
        assert!(e.message.contains("g(x) == h(x)"), "{e:?}");
    }
}

#[test]
fn polynomial_goals_and_operations() {
    let mut m = elaborate("
        axiom add: Nat -> Nat -> Nat;
        axiom mul: Nat -> Nat -> Nat;
        axiom az(x: Nat): add(x, 0) == x;
        axiom za(x: Nat): add(0, x) == x;
        axiom next(x: Nat, y: Nat): add(x, Succ(y)) == Succ(add(x, y));
        axiom aa(x: Nat, y: Nat, z: Nat): add(add(x, y), z) == add(x, add(y, z));
        axiom ac(x: Nat, y: Nat): add(x, y) == add(y, x);
        axiom mz(x: Nat): mul(x, 0) == 0;
        axiom ms(x: Nat, y: Nat): mul(x, Succ(y)) == add(mul(x, y), x);
        axiom ma(x: Nat, y: Nat, z: Nat): mul(mul(x, y), z) == mul(x, mul(y, z));
        axiom mc(x: Nat, y: Nat): mul(x, y) == mul(y, x);
        axiom dist(x: Nat, y: Nat, z: Nat): mul(x, add(y, z)) == add(mul(x, y), mul(x, z));
    ").unwrap();
    let block = "by { nat_ring(add, mul, az, za, next, aa, ac, mz, ms, ma, mc, dist) }";
    let src = format!("theorem twice(x: Nat): mul(2, x) == add(x, x) = {block};");
    m.extend(&parse_file(&src)).unwrap();
    for (call, blame, reason) in [
        (block.to_owned(), block, "mul(2, x) == x"),
        (block.replace("add, mul", "add, add"), "add", "distinct"),
        (block.replace("az,", "za,"), "za", "nat_ring law 1"),
        (block.replace("add,", "x,"), "x", "operation name"),
        (block.replace(", dist", ""), "by { nat_ring(add, mul, az, za, next, aa, ac, mz, ms, ma, mc) }", "ten laws"),
    ] {
        let src = format!("theorem bad(x: Nat): mul(2, x) == x = {call};");
        let e = m.extend(&parse_file(&src)).unwrap_err();
        assert_eq!(&src.as_str()[e.span], blame, "{e:?}");
        assert!(e.message.contains(reason), "{e:?}");
    }
}
