#![forbid(unsafe_code)]
// Regression cases ported from elab-v2. Replay the arena output independently.
use heather_elab_v2_arena::{Checked, Error, Module};
use heather_k1::wire;
use heather_syntax_v2::parse_file;

fn elaborate(src: &str) -> Result<Module, Error> {
    let mut module = Module::default();
    module.extend(&parse_file(src))?;
    Ok(module)
}

fn terms(module: &Module, checked: Vec<Checked>) -> Vec<heather_k1::Decl> {
    checked.into_iter().map(|d| match d {
        Checked::Term(d) => module.reference(d),
        _ => panic!("expected term declaration"),
    }).collect()
}

#[test]
fn rewriting_a_function_preserves_the_local_argument() {
    let src = "
        axiom f: Nat -> Nat;
        axiom g: Nat -> Nat;
        theorem pointwise(p: f == g, x: Nat): f(x) == g(x) = by { simp(p) };
    ";
    let mut decls = vec![];
    let mut m = Module::default();
    m.extend_with(&parse_file(src), |d| decls.push(d))
        .unwrap();
    let bytes = wire::encode(&terms(&m,decls)).unwrap();
    assert_eq!(
        wire::replay(&bytes, wire::Limits::default()).unwrap().len(),
        3
    );
}

#[test]
fn expression_position_tactics_and_calc() {
    let src = "
        axiom f: Nat -> Nat;
        axiom g: Nat -> Nat;
        theorem inline_simp(p: f == g, x: Nat): f(x) == g(x) = simp(p);
        theorem inline_omega(n: Nat): n < n + 1 = omega();
        axiom use_lt: (a: Nat) -> (b: Nat) -> a < b -> a <= b;
        theorem inline_arg(n: Nat): n <= n + 1 = use_lt(n, n + 1, omega());
        theorem inline_let(n: Nat): n < n + 1 = { let h: n < n + 1 = omega(); h };
        theorem shadow_local(omega: Nat -> Nat, x: Nat): Nat = omega(x);
        theorem expr_calc(a, b, c: Nat, p: a == b, q: b < c): a < c := calc {
            a = b := p,
            < c := q,
        };
        theorem by_calc_sugar(a, b, c: Nat, p: a <= b, q: b <= c): a <= c = by calc {
            a <= b := p,
            <= c := q,
        };
    ";
    let mut decls = vec![];
    let mut m = Module::default();
    m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
    let bytes = wire::encode(&terms(&m, decls)).unwrap();
    assert!(wire::replay(&bytes, wire::Limits::default()).unwrap().len() >= 10);

    let err = m.extend(&parse_file("theorem missing_goal: Nat = { let h = omega(); 0 };")).unwrap_err();
    assert!(err.message.contains("requires an expected type"), "{err:?}");

    let err = m.extend(&parse_file("theorem bad_inline(n: Nat): n + 1 < n = omega();")).unwrap_err();
    assert!(m.lookup("bad_inline").is_none(), "{err:?}");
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

fn rejected_argument(m: &mut Module, src: &str, argument: &str) {
    let before = m.len();
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let e = m.extend_with(&ast, |_| panic!("published invalid proof")).unwrap_err();
    assert_eq!(&src[e.span], argument, "{e:?}");
    assert_eq!(e.message, "tactic kernel: Mismatch");
    assert!(!e.is_resource_error());
    assert_eq!(m.len(), before);
    assert_eq!(m.lookup("rejected"), None);
}

#[test]
fn polynomial_goals_and_operations() {
    let mut m = elaborate("
        axiom add: Nat -> Nat -> Nat;
        axiom mul: Nat -> Nat -> Nat;
        axiom fake(p: 0 == 1): Pi(|x: Nat| add(x, 0) == x);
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
    let invalid = block.replace("az,", "fake(Refl()),");
    rejected_argument(&mut m, &format!("theorem rejected(x: Nat): x == x = {invalid};"), "fake(Refl())");
    m.extend(&parse_file(&format!("theorem rejected(x: Nat): x == x = {block};"))).unwrap();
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

#[test]
fn omega_installs_once_and_replays_with_the_prefix() {
    let mut m = Module::default();
    let mut decls = vec![];
    for src in [
        "axiom a: Nat; theorem prior: a == a = Refl();",
        "theorem concrete: 2 + 3 <= 6 = by omega;",
        "theorem strict(x, y: Nat, h: x <= y): x < y + 1 = by { omega };
         theorem unequal(x, y: Nat, h: x < y): x != y = by omega;
         theorem equal(x, y: Nat, h: x <= y, k: y <= x): x == y = by omega;
         theorem twice(x: Nat): 2 * x == x + x = by omega;
         theorem clash(x, y: Nat, h: x != y, k: x == y): Empty = by omega;",
    ] {
        m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
        assert_eq!(m.len(), decls.len());
    }
    assert_eq!(m.lookup("prior"), Some(1));
    // Compare the recorded library with the public installer at the same offset.
    let decls = terms(&m,decls);
    let replay = wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap();
    let mut installed = heather_k1::Env::default();
    for d in &decls[..2] { installed.add(d, 10_000_000).unwrap(); }
    heather_k1_omega::NatArithLemmas::install(&mut installed).unwrap();
    assert_eq!(m.lookup("concrete"), Some(installed.len() as u32));
    for i in 2..installed.len() as u32 {
        let original = installed.decl(i).unwrap();
        let recorded = replay.decl(i).unwrap();
        assert_eq!(original.ty, recorded.ty);
        match (&original.kind, &recorded.kind) {
            (heather_k1::Kind::Opaque, heather_k1::Kind::Opaque) => {}
            (heather_k1::Kind::Def(a), heather_k1::Kind::Def(b)) => assert_eq!(a, b),
            _ => panic!("unexpected arithmetic declaration {i}"),
        }
    }
    assert_eq!(m.lookup("clash").unwrap(), m.lookup("concrete").unwrap()+5);
    assert_eq!(wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap().len(), m.len());
}

#[test]
fn omega_failures_are_atomic_and_located() {
    let mut m = elaborate("axiom prefix: Nat;").unwrap();
    for (goal, reason) in [
        ("x < x", "counterexample"),
        ("Unit", "unsupported"),
        ("x * x == 2", "nonlinear"),
        ("1 == 2", "counterexample"),
        ("0 <= 18446744073709551615", "fuel"),
        ("18446744073709551615 * 18446744073709551615 == 0", "overflow"),
    ] {
        let src = format!("theorem bad(x: Nat): {goal} = by {{ omega }};");
        let e = m.extend_with(&parse_file(&src), |_| panic!("published failed proof")).unwrap_err();
        assert_eq!(&src.as_str()[e.span], "by { omega }", "{e:?}");
        assert!(e.message.contains(reason), "{e:?}");
        assert_eq!(e.is_resource_error(), matches!(reason,"fuel"|"overflow"));
        assert_eq!(m.len(), 1);
        assert_eq!(m.lookup("bad"), None);
    }
    m.extend(&parse_file("theorem bad(x: Nat): x < Succ(x) = by omega;")).unwrap();
}

#[test]
fn rw_selects_direction_and_occurrence_and_reports_residuals() {
    let mut m = elaborate("
        axiom f: Nat -> Nat -> Nat;
        axiom left: Pi(|x: Nat| f(x, 0) == x);
        theorem pattern(x: Nat): f(x, 0) == x = by rw(left);
        theorem back(x, y: Nat, p: x == y): y == x = by { rw(-p) };
        theorem many(x, y, z: Nat, p: x == y, q: z == y): x == z = by rw(p, -q);
        theorem second(x, y: Nat, p: x == y): f(x,x) == f(x,y) = by rw((p, 1));
        theorem reverse(x, y: Nat, p: x == y): f(y,y) == f(y,x) = by rw((-p, 1));
    ").unwrap();
    let src = "theorem bad(x, y: Nat, p: x == y): x == y = by { rw(p, (-p, 2)) };";
    let e = m.extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span], "(-p, 2)", "{e:?}");
    assert_eq!(e.message, "rw rewrite step 2 left residual y == y (occurrence 2)");
}

#[test]
fn by_unfold_and_extensionality() {
    elaborate("
        fn inc(x: Nat) -> Nat { Succ(x) }
        theorem expand(x: Nat): inc(x) == Succ(x) = by { unfold_eq(inc) };
        theorem eta(f: Nat -> Nat): f == (|x: Nat| f(x)) = by { ext_pi };
        theorem pair(x, y, z: Nat, h: y == z): (x,y) == (x,z) = by { ext_sigma(Refl(x), h) };
    ").unwrap();
}

#[test]
fn omega_after_nominal_blocks_and_opaque_proofs() {
    let mut m = elaborate("
        inductive Vec(A: Sort): Nat -> Sort {
            nil: Vec(A,0), cons(n: Nat, x: A, xs: Vec(A,n)): Vec(A,Succ(n))
        }
        coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
        fn id(x: Nat) -> Nat { x }
        theorem prior: id(0) == 0 = Refl();
    ").unwrap();
    let before = m.len();
    let src = "theorem bad(x: Nat, h: 2 * x == 4): Empty = by omega;";
    let e = m.extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span], "by omega", "{e:?}");
    assert_eq!(m.len(), before);
    m.extend(&parse_file("
        theorem parity(x: Nat, h: 2 * x == 1): Empty = by omega;
        theorem ok(xs: Stream(Nat), x: Nat, h: Lt(x,3)): Le(Add(x,1),3) = by omega;
    ")).unwrap();
    assert!(m.lookup("prior").is_some());
}

#[test]
fn tactics_preserve_flexible_header_universes() {
    for proof in [
        "have h: 0 = 0 := by simp;",
        "have h: x = x := by simp;",
        "have h: A = A := by simp;",
        "have h: 0 = 0 := by omega;",
        "have h: x = y := by rw(p);",
    ] {
        let src = format!("
            fn fixed<A>(x: A, y: A, p: x = y) -> Sort {{ {proof} A }}
            fn poly<A>(x: A, y: A, p: x = y) -> A {{ {proof} x }}
            fn mixed<B, A>(x: A, y: A, p: x = y) -> Sort {{ {proof} B }}
        ");
        let mut module = Module::default();
        let mut decls = vec![];
        module.extend_with(&parse_file(&src), |d| decls.push(d))
            .unwrap_or_else(|e| panic!("{proof} {e:?}"));
        let decls = terms(&module,decls);
        let env = wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap();
        for (name, levels) in [("fixed", 0), ("poly", 1), ("mixed", 1)] {
            let decl = env.decl(module.lookup(name).unwrap()).unwrap();
            assert_eq!(decl.univ_params, levels, "{name} {proof}");
        }
    }
}

#[test]
fn omega_match_equality_branches() {
    elaborate("
        theorem branches(x: Nat): x == x =
            match x { Zero => by omega, Succ(k) => by omega };
    ").unwrap();
}

#[test]
fn omega_match_arithmetic_branches() {
    elaborate("
        theorem strict(x: Nat): Lt(x, Add(x, 1)) =
            match x { Zero => by omega, Succ(k) => by omega };
        theorem bound(x: Nat): Le(Mul(2, x), x + x) =
            match x { Zero => by omega, Succ(k) => by omega };
        theorem twice(x: Nat): 2 * x = Add(x, x) :=
            match x { Zero => by omega, Succ(k) => by omega };
    ").unwrap();
}

#[test]
fn omega_drops_obsolete_sort_dependency() {
    elaborate("
        fn demo -> Nat {
            let N: Sort := Nat;
            let x: N := 0;
            have h: x == x := by omega;
            x
        }
    ").unwrap();
}

#[test]
fn omega_reads_other_terms_as_unknown_numbers() {
    let size = "axiom size: Sort -> Nat; axiom count: Nat -> Nat;";
    elaborate(&format!("{size}
        theorem unused(N: Sort, h: size(N) == 0): 0 == 0 = by omega;
        theorem used(N: Sort, h: size(N) < 3): size(N) <= 5 = by omega;
        theorem reduced(n: Nat, h: count(n) < 3): count(0 + n) + 1 < 5 = by omega;
    ")).unwrap();
    // Different terms are different numbers.
    let src = format!("{size} theorem bad(m, n: Nat, h: count(m) < 3): count(n) < 3 = by omega;");
    let e = Module::default().extend(&parse_file(&src)).unwrap_err();
    assert_eq!(&src.as_str()[e.span], "by omega");
    assert!(e.message.contains("counterexample to") && e.message.contains("count(n) = 3"), "{e:?}");
}

#[test]
fn omega_reduces_match_on_computed_arithmetic() {
    elaborate("
        fn Pick(n: Nat) -> Sort {
            match n { Zero => Empty, Succ(k) => k == 0 }
        }
        theorem nested: Pick(Add(Add(0, 0), 1)) = by omega;
        theorem computed: Pick(Add(1, 0)) = by omega;
    ").unwrap();
}

#[test]
fn omega_reuses_completed_add_probes() {
    let t = format!("{}1{}", "Add(0, ".repeat(65), ")".repeat(65));
    elaborate(&format!("
        fn Pick(n: Nat) -> Sort {{ match n {{ Zero => Empty, Succ(k) => k == 0 }} }}
        theorem computed: Pick({t}) = by omega;
    ")).unwrap();
}

#[test]
fn omega_let_have_reducible_aliases() {
    elaborate("
        fn Number() -> Sort { Nat }
        theorem same(x: Number()): x == x = by omega;
        fn Alias(P: Sort) -> Sort { P }
        fn step(x, y: Number(), h: Alias(Le(x, y))) -> Lt(x, Succ(y)) {
            let p: Alias(Le(x, y)) := by omega;
            have q: Lt(x, Succ(y)) := by omega;
            q
        }
    ").unwrap();
}

#[test]
fn unfold_eq_reports_residual_at_tactic() {
    let src = "fn inc(x: Nat) -> Nat { Succ(x) }
        theorem bad(x: Nat): inc(x) == x = by unfold_eq(inc);";
    let e = Module::default().extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span], "by unfold_eq(inc)");
    assert_eq!(e.message, "unfold_eq endpoint mismatch, expected Succ(x), got x");
}

#[test]
fn calculation_chains_replay_in_both_installation_orders() {
    let chains = r#"
        theorem mixed(a,b,c,d: Nat, p: a == b, q: b <= c, r: c < d): a < d =
            by { calc(a, (Eq, b, p), (Le, c, q), (Lt, d, r)) };
        theorem generic<A>(x,y,z: A, p: x == y, q: y == z): x == z =
            by { calc(x, (Eq, y, p), (Eq, z, q)) };
        theorem weighted(a,b,c,d: Nat, p: a <= b, q: c < d):
            2 * a + 3 * c < 2 * b + 3 * d = by { linarith_chain((2,p), (3,q)) };
        theorem cycle(x,y: Nat, p: x < y, q: y <= x): Empty =
            by { linarith_chain((2,p), (2,q)) };
    "#;
    let omega = "theorem arithmetic(x: Nat): x < Succ(x) = by omega;";
    for files in [[chains,omega],[omega,chains]] {
        let mut m = Module::default();
        let mut decls = vec![];
        for src in files {
            m.extend_with(&parse_file(src), |d|decls.push(d))
                .unwrap_or_else(|e|panic!("{e:?} at {}", &src[e.span]));
        }
        let decls = terms(&m,decls);
        assert!(!decls.iter().any(|d|matches!(d,heather_k1::Decl::Axiom { .. })));
        let bytes = wire::encode(&decls).unwrap();
        assert_eq!(wire::replay(&bytes,wire::Limits::default()).unwrap().len(),m.len());
    }
}

#[test]
fn calculation_errors_are_atomic_and_step_indexed() {
    let mut m = elaborate("fn keep -> Nat { 1 }").unwrap();
    let before = m.len();
    for (call,span,msg) in [
        ("calc(x, (Eq,y,p), (Eq,y,p))","(Eq,y,p)","calc step 2 expected y, got x"),
        ("calc(x, (Eq,y,p), (Eq,x,q))","(Eq,x,q)","calc step 2 endpoint mismatch, expected x, got z"),
        ("calc(x, (Le,y,p))","(Le,y,p)","calc step 1 endpoint mismatch, expected x <= y, got x == y"),
        ("calc(x, (Eq,y,p))","(Eq,y,p)","calc step 1 endpoint mismatch, expected x == z, got x == y"),
        ("linarith_chain((1,p), (0, 7))","(0, 7)","linarith_chain step 2 expected Nat equality or order"),
        ("linarith_chain((1,p), (2, 7))","(2, 7)","linarith_chain step 2 expected Nat equality or order"),
        ("linarith_chain((1,p), (0,h))","(0,h)","linarith_chain step 2 endpoint mismatch, expected Nat, got A"),
    ] {
        let src = format!("theorem bad(A: Sort, x,y,z: Nat, p: x == y, q: y == z, a: A, h: a == a):
            x == z = by {{ {call} }};");
        let e = m.extend_with(&parse_file(&src), |_|panic!("published failed proof")).unwrap_err();
        assert_eq!(e.span.start as usize,src.rfind(span).unwrap(),"{e:?}");
        assert_eq!(&src.as_str()[e.span],span);
        assert_eq!(e.message,msg);
        assert_eq!(m.len(),before);
        assert!(m.lookup("bad").is_none());
    }
    m.extend(&parse_file("theorem bad(x: Nat): x == x = by { calc(x) };")).unwrap();
}

#[test]
fn calculation_publishes_exact_order_block_after_prefix() {
    let mut m = elaborate("axiom keep: Nat;").unwrap();
    let mut expected = heather_k1::Env::default();
    expected.add(&heather_k1::Decl::Axiom { univ_params:0, ty:heather_k1::Node::Nat.expr() },10_000).unwrap();
    let mut published = vec![];
    m.extend_with(&parse_file("theorem same: keep == keep = by calc(keep);"),
        |d|published.push(d)).unwrap();
    let (_,block) = heather_k1_tactics::NatOrder::install_with_decls(&mut expected).unwrap();
    let published = terms(&m,published);
    assert_eq!(published.len(),block.len()+1);
    // Arena export preserves terms but may change Arc sharing across roots.
    assert_eq!(&published[..block.len()], block.as_slice());
}

#[test]
fn ring_and_omega_share_one_arithmetic() {
    // In one proof, and in a proof that uses a lemma of the other, in either
    // order of installation.
    let ring = "theorem double(a, b: Nat): (a + b) * 2 = 2 * a + 2 * b { by ring }";
    let omega = "theorem grow(a, b: Nat, h: a <= b): 2 * a <= b + b { by omega }";
    let clients = "
        theorem no_tactic(a, b: Nat): (a + b) * 2 = 2 * a + 2 * b { double(a, b) }
        theorem other_tactic(a, b: Nat, h: a <= b): 2 * a <= b + b {
            have same: a * b = b * a := by ring;
            grow(a, b, h)
        }
        theorem both(a, b: Nat, h: a <= b): a * 3 <= b + b * 2 {
            have same: a * 3 = a + 2 * a := by ring;
            by omega
        }";
    for files in [[ring, omega, clients], [omega, ring, clients]] {
        let mut m = Module::default();
        let mut decls = vec![];
        for src in files {
            m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap_or_else(|e| panic!("{e:?} at {}", &src[e.span]));
        }
        let decls = terms(&m, decls);
        assert!(!decls.iter().any(|d| matches!(d, heather_k1::Decl::Axiom { .. })));
        let bytes = wire::encode(&decls).unwrap();
        assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
    }
}

#[test]
fn rewrite_continuations_replay() {
    let src = r#"
        theorem weak(x,y: Nat, p: x == y, h: x <= y): x <= x = by { rw_then((p, 1), h) };
        theorem strict(x,y: Nat, p: x == y, h: x < y): y < y = by rewrite(-p, h);
        theorem path(x,y,z,w: Nat, p: x == y, q: z == y, h: z == w):
            x == w = by { rw_then(p, -q, h) };
        theorem pred(P: Nat -> Sort, x,y,z: Nat, p: x == y, q: z == y, h: P(z)):
            P(x) = by { rewrite(p, -q, h) };
        theorem stmt(P: Nat -> Sort, x,y: Nat, p: x == y, h: P(y)):
            P(x) = by { rewrite p; h };
    "#;
    for prefix in ["","theorem warm: 0 <= 1 = by omega;"] {
        let mut m = Module::default();
        let mut decls = vec![];
        m.extend_with(&parse_file(prefix),|d|decls.push(d)).unwrap();
        m.extend_with(&parse_file(src),|d|decls.push(d))
            .unwrap_or_else(|e|panic!("{e:?} at {}",&src[e.span]));
        let bytes = wire::encode(&terms(&m,decls)).unwrap();
        assert_eq!(wire::replay(&bytes,wire::Limits::default()).unwrap().len(),m.len());
    }
}

#[test]
fn rewrite_errors_locate_steps_and_body_without_publication() {
    let mut m = Module::default();
    for (call,span,msg) in [
        ("rw_then(p, (-p, 3), h)","(-p, 3)","rewrite step 2"),
        ("rewrite(p, 7, h)","7","expected equality"),
        ("rw_then(p, p)","p","endpoint mismatch"),
        ("rewrite(p, missing)","missing","unknown name"),
    ] {
        let src = format!("theorem bad(x,y: Nat, p: x == y, h: y < y): x < y = by {{ {call} }};");
        let e = m.extend_with(&parse_file(&src),|_|panic!("published failed rewrite")).unwrap_err();
        assert_eq!(&src.as_str()[e.span],span,"{e:?}");
        assert_eq!(e.span.start as usize,src.rfind(span).unwrap());
        assert!(e.message.contains(msg),"{e:?}");
        assert_eq!(m.len(),0);
        assert!(m.lookup("bad").is_none());
    }
    m.extend(&parse_file("theorem bad(x,y: Nat, p: x == y, h: y < y): x < y = by rw_then(p,h);")).unwrap();
}

#[test]
fn incompatible_order_heads_are_diagnosed() {
    let mut m = Module::default();
    for prefix in ["","theorem sealed(x: Nat): x < Succ(x) = by omega;",
                   "theorem comp(x: Nat): x == x = by calc(x);"] {
        m.extend(&parse_file(prefix)).unwrap();
        let before = m.len();
        for rel in ["<","<="] {
            let src = format!("theorem bad(x: Nat): x {rel} Succ(x) {{
                have same: x == x := by calc(x);
                by omega
            }}");
            let e = m.extend_with(&parse_file(&src),|_|panic!("published mixed proof")).unwrap_err();
            assert_eq!(&src.as_str()[e.span],"by omega","{e:?}");
            assert!(e.message.contains("computational") && e.message.contains("sealed"),"{e:?}");
            assert_eq!(m.len(),before);
        }
    }
    m.extend(&parse_file("theorem independent(x,y: Nat, h: x < y): x == x {
        have same: x == x := by calc(x);
        by omega
    }")).unwrap();
    let src = "theorem bad(x,y: Nat, h: x <= y, k: y <= x): x == y {
        have same: x == x := by calc(x);
        by omega
    }";
    let e = m.extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span],"by omega","{e:?}");
    assert!(e.message.contains("incompatible Nat order"),"{e:?}");
    let src = "theorem bad(x: Nat): x < Succ(x) = by calc(x, (Lt, Succ(x), sealed(x)));";
    let e = m.extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span],"(Lt, Succ(x), sealed(x))","{e:?}");
    assert!(e.message.contains("incompatible Nat order"),"{e:?}");
}

#[test]
fn late_kernel_failure_discards_the_entire_installation() {
    let mut m = elaborate("axiom prefix: Nat;").unwrap();
    let nodes = m.arena().nodes().to_vec();
    for proof in ["by omega", "by calc(x)"] {
        let src = format!("theorem retry(x: Nat): 0 == 1 {{
            have valid: x == x := {proof};
            Refl()
        }}");
        let e = m.extend_with(&parse_file(&src), |_| panic!("published failed batch")).unwrap_err();
        assert_eq!(e.message, "K1 rejected declaration");
        assert_eq!(m.arena().nodes(), nodes);
        assert_eq!(m.len(), 1);
        assert_eq!(m.lookup("retry"), None);
        assert!(m.arena().decl_type(1).is_err());
    }
    m.extend(&parse_file("theorem retry(x: Nat): x == x = by omega;")).unwrap();
    assert_eq!(m.lookup("retry"), Some(60));
}

#[test]
fn ordinary_rewrite_does_not_bootstrap_order() {
    let m = elaborate("theorem eq(x,y: Nat, p: x == y): x == y = by rewrite(p,Refl(y));").unwrap();
    assert_eq!(m.len(), 1);
}

#[test]
fn failed_second_installation_preserves_sealed_laws() {
    let mut m = elaborate("theorem sealed(x: Nat): x <= x = by omega;").unwrap();
    let before = m.len();
    m.extend_with(&parse_file("theorem bad(x: Nat): x == 0 = by calc(x);"),
        |_| panic!("published failed calculation")).unwrap_err();
    m.extend(&parse_file("theorem next(x: Nat): x <= Succ(x) = by omega;")).unwrap();
    assert_eq!(m.len(), before + 1);
}

#[test]
fn wire_batch_preserves_nominals_and_shared_universe_roots() {
    let mut m = Module::with_interning(true);
    let mut checked = vec![];
    let src = "
        inductive Tree<A> { Leaf(a: A), Fork(l: Tree<A>, r: Tree<A>) }
        coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
        axiom a: Nat;
        axiom b.[u]: Nat;
        theorem ok(x: Nat): x + 1 == Succ(x) = by omega;
    ";
    m.extend_with(&parse_file(src), |d| checked.push(d)).unwrap();
    let decls = m.reference_batch(0,&checked).unwrap();
    let env = wire::replay(&wire::encode(&decls).unwrap(), wire::Limits::default()).unwrap();
    assert_eq!(env.len(),m.len());
    assert_eq!(env.decl(m.lookup("a").unwrap()).unwrap().univ_params,0);
    assert_eq!(env.decl(m.lookup("b").unwrap()).unwrap().univ_params,1);
}

#[test]
fn local_rules_preservation_and_enumerations() {
    let mut m = elaborate("
        inductive Bool { False, True }
        fn flip(b: Bool) -> Bool { match b { False => True, True => False } }
        theorem involution(b: Bool): flip(flip(b)) == b = by finite_cases(b);
        fn bump(x: Nat) -> Nat { Succ(x) }
        theorem opened(x: Nat): bump(x) == Succ(x) = by expose(bump);
        theorem exact(x,y: Nat, p: x == y): Succ(x) == Succ(y) = by rewrite_exact(p);
        axiom lower: Nat -> Nat -> Sort;
        axiom previous: Pi(|d: Nat| lower(Succ(d), d));
        axiom weaken: Pi(|d: Nat, j: Nat| lower(d, j) -> lower(Succ(d), j));
        fn Below(d: Nat, r: Nat -> Nat, s: Nat -> Nat) -> Sort {
            Pi(|j: Nat| lower(d, j) -> s(j) == r(j))
        }
        axiom bad(p: 0 == 1): Pi(|d: Nat| lower(Succ(d), d));
    ").unwrap();
    rejected_argument(&mut m, "
        theorem rejected(d: Nat, r,s,t: Nat -> Nat, p: Below(d,r,s), q: Below(Succ(d),s,t)):
            Below(d,r,t) = by frame(bad(Refl()), weaken, p, q);
    ", "bad(Refl())");
    m.extend(&parse_file("
        theorem composed(d: Nat, r,s,t: Nat -> Nat, p: Below(d,r,s), q: Below(Succ(d),s,t)):
            Below(d,r,t) = by frame(previous, weaken, p, q);
    ")).unwrap();
}

#[test]
fn kernel_rejects_wrong_endpoints_and_unused_proofs_before_publication() {
    let mut m = elaborate("theorem same(n: Nat): n == n = Refl();").unwrap();
    for body in [
        "same(n)",
        "{ let bound: n + 0 == n := by omega; let bad: n == Succ(n) := Refl(); same(n) }",
    ] {
        let rhs = if body.starts_with('{') { "n" } else { "Succ(n)" };
        let src = format!("theorem rejected(n: Nat): n == {rhs} = {body};");
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        let e = m.extend_with(&ast, |_| panic!("published invalid proof")).unwrap_err();
        assert_eq!(e.message, "K1 rejected declaration");
        assert_eq!(m.len(), 1);
        assert_eq!(m.lookup("rejected"), None);
    }
}

#[test]
fn rewrite_substitutes_local_proofs_under_binders() {
    let ast = parse_file("
        theorem transport(x, y, z: Nat, p: x == y, q: y == z): x + 0 == z {
            let h: x + 0 == x := by omega;
            by rewrite(h, p, q)
        }
    ");
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut module = Module::default();
    let mut batch = vec![];
    module.extend_with(&ast, |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&module.reference_batch(0, &batch).unwrap()).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), module.len());
}

#[test]
fn omega_replays_short_laws_and_falls_back_on_endpoint_mismatch() {
    let ast = parse_file("
        theorem right(x: Nat): x + 0 == x = by omega;
        theorem step(x, y: Nat): x + Succ(y) == Succ(x + y) = by omega;
        theorem lift(x, y: Nat, p: x == y): Succ(x) == Succ(y) = by omega;
        theorem other(x, y: Nat, p: x == y): x + 0 == y = by omega;
        theorem diagonal(x: Nat): x <= x = by omega;
    ");
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut m = Module::default();
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&m.reference_batch(0, &batch).unwrap()).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
}

#[test]
fn rewrite_checks_inline_rule_dropped_by_conversion() {
    let mut m = elaborate("
        fn ident(x: Nat) -> Nat { x }
        axiom good: Pi(|x: Nat| ident(x) == x);
        axiom law: Pi(|n: Nat| n == Succ(n) -> Pi(|x: Nat| ident(x) == x));
        theorem same(x: Nat): x == x = Refl();
    ").unwrap();
    let before = m.len();
    let src = "
        theorem retry(n: Nat): Pi(|x: Nat| ident(x) == x) {
            let z: Nat := n;
            by rewrite(law(z, Refl()), same)
        }
    ";
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let error = m.extend_with(&ast, |_| panic!("published invalid rule")).unwrap_err();
    assert_eq!(error.message, "tactic kernel: Mismatch");
    assert_eq!(&src[error.span], "law(z, Refl())");
    assert_eq!(m.len(), before);
    assert_eq!(m.lookup("retry"), None);
    m.extend(&parse_file(&src.replace("law(z, Refl())", "good"))).unwrap();
}

#[test]
fn defer_reports_goal_context_and_span_without_publication() {
    let mut m = elaborate("
        axiom P: Nat -> Sort;
        axiom Q: Nat -> Sort;
    ").unwrap();
    let before = m.len();

    let src = "theorem open_hole(n: Nat, h: P(n)): Q(n) = defer();";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "defer()", "{e:?}");
    assert!(e.message.contains("deferred goal: Q(n)"), "{e:?}");
    assert!(e.message.contains("n: Nat"), "{e:?}");
    assert!(e.message.contains("h: P(n)"), "{e:?}");
    assert_eq!(m.len(), before);
    assert_eq!(m.lookup("open_hole"), None);

    // Works inside a block and surfaces visible let bindings too.
    let src = "theorem in_block(x: Nat, p: P(x)): Q(x) { let y: Nat = x; defer() }";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "defer()", "{e:?}");
    assert!(e.message.contains("deferred goal: Q(x)"), "{e:?}");
    assert!(e.message.contains("x: Nat"), "{e:?}");
    assert!(e.message.contains("p: P(x)"), "{e:?}");
    assert!(e.message.contains("y: Nat"), "{e:?}");
    assert_eq!(m.len(), before);

    // Rejects `by { defer() }` at the `defer()` span.
    let src = "theorem via_by(n: Nat): P(n) = by { defer() };";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "defer()", "{e:?}");
    assert!(e.message.contains("deferred goal: P(n)"), "{e:?}");
    assert_eq!(m.len(), before);

    // Rejects arguments strictly.
    let src = "theorem with_arg(n: Nat): P(n) = defer(n);";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "n", "{e:?}");
    assert!(e.message.contains("takes no arguments"), "{e:?}");
    assert_eq!(m.len(), before);

    // Empty context.
    let src = "theorem empty_ctx: 0 == 0 = defer();";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "defer()", "{e:?}");
    assert!(e.message.contains("deferred goal: 0 == 0"), "{e:?}");
    assert!(e.message.contains("context: (empty)"), "{e:?}");
    assert_eq!(m.len(), before);
}

#[test]
fn apply_closes_goals_and_unifies_partial_applications() {
    let src = "
        axiom P: Nat -> Sort;
        axiom Q: Nat -> Sort;
        axiom R: Nat -> Nat -> Sort;
        axiom direct: (n: Nat) -> P(n);
        axiom eq_sym.[u](implicit A: Sort(u), implicit x: A, implicit y: A, p: x == y): y == x;
        axiom mk_r: (a: Nat) -> (b: Nat) -> P(a) -> R(a, b);
        axiom dep_r: (k: Nat) -> (a: Nat) -> (b: Nat) -> R(a, b);
        axiom dep_r_imp.[u](implicit A: Sort(u), k: Nat, x: A, y: A): x == y -> R(k, k);
        axiom id_nat: Nat -> Nat;

        theorem close_exact(n: Nat): P(n) = apply(direct, n);
        theorem close_unify(n: Nat): P(n) = apply(direct);
        theorem close_implicit(x, y: Nat, p: x == y): y == x = apply(eq_sym, p);
        theorem close_partial(a, b: Nat): R(a, b) = apply(dep_r, 0);
        theorem close_partial_implicit(k: Nat, x, y: Nat, p: x == y): R(k, k) = apply(dep_r_imp, k, x, y, p);
        theorem close_partial_implicit_unify(k: Nat): R(k, k) = apply(dep_r_imp, k, 0, 0, Refl());
        theorem close_partial_arg(a, b: Nat, pa: P(a)): R(a, b) = apply(mk_r, a, b, pa);
        theorem close_pi_goal: Nat -> Nat = apply(id_nat);
        theorem close_from_local(f: (x: Nat) -> P(x) -> Q(x), n: Nat, pn: P(n)): Q(n) = apply(f, n, pn);
    ";
    let mut decls = vec![];
    let mut m = Module::default();
    m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
    let bytes = wire::encode(&terms(&m, decls)).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
    // Ensure apply did not bootstrap arithmetic declarations (9 axioms + 9 theorems).
    assert_eq!(m.len(), 18);
}

#[test]
fn apply_unsolved_premises_fail_closed_with_subgoals() {
    let mut m = elaborate("
        axiom P: Nat -> Sort;
        axiom Q: Nat -> Sort;
        axiom R: Nat -> Nat -> Sort;
        axiom use_p: (x: Nat) -> P(x) -> Q(x);
        axiom need_two: (a: Nat) -> (b: Nat) -> P(a) -> Q(b) -> R(a, b);
        axiom eq_sym.[u](implicit A: Sort(u), implicit x: A, implicit y: A, p: x == y): y == x;
    ").unwrap();
    let before = m.len();

    let src = "theorem missing_one(n: Nat): Q(n) = apply(use_p);";
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(use_p)", "{e:?}");
    assert!(e.message.contains("unsolved subgoal"), "{e:?}");
    assert!(e.message.contains("P(n)"), "{e:?}");
    assert!(e.message.contains("n: Nat"), "{e:?}");
    assert_eq!(m.len(), before);
    assert_eq!(m.lookup("missing_one"), None);

    let src = "theorem missing_two(a, b: Nat): R(a, b) = apply(need_two, a);";
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(need_two, a)", "{e:?}");
    assert!(e.message.contains("2 unsolved subgoals"), "{e:?}");
    assert!(e.message.contains("P(a)"), "{e:?}");
    assert!(e.message.contains("Q(b)"), "{e:?}");
    assert_eq!(m.len(), before);

    let src = "theorem missing_sym(x, y: Nat): y == x = apply(eq_sym);";
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(eq_sym)", "{e:?}");
    assert!(e.message.contains("unsolved subgoal"), "{e:?}");
    assert!(e.message.contains("x == y"), "{e:?}");
    assert_eq!(m.len(), before);

    // Partial application: `b` is unified from goal `R(a, b)`, leaving only `P(a)`.
    let src = "theorem missing_after_unify(a, b: Nat): R(a, b) = apply(mk_r_one, a);";
    m.extend(&parse_file("axiom mk_r_one: (a: Nat) -> (b: Nat) -> P(a) -> R(a, b);")).unwrap();
    let before = m.len();
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(mk_r_one, a)", "{e:?}");
    assert!(e.message.contains("unsolved subgoal:\n  P(a)"), "{e:?}");
    assert!(!e.message.contains("2 unsolved"), "{e:?}");
    assert_eq!(m.len(), before);
}

#[test]
fn shadow_defer_and_apply() {
    let src = "
        theorem local_defer(defer: Nat -> Nat, x: Nat): Nat = defer(x);
        theorem local_apply(apply: Nat -> Nat, x: Nat): Nat = apply(x);
    ";
    let mut m = elaborate(src).unwrap();
    let e = m.extend(&parse_file("theorem bad_infer_defer: Nat = { let h = defer(); 0 };")).unwrap_err();
    assert!(e.message.contains("requires an expected type"), "{e:?}");
    let e = m.extend(&parse_file("axiom f: Nat -> Nat; theorem bad_infer_apply: Nat = { let h = apply(f); 0 };")).unwrap_err();
    assert!(e.message.contains("requires an expected type"), "{e:?}");

    // Global definitions named `defer` and `apply` also win over tactic fallback.
    let global_src = "
        fn defer(x: Nat) -> Nat { x }
        fn apply(x: Nat) -> Nat { x }
        theorem call_global_defer: Nat = defer(0);
        theorem call_global_apply: Nat = apply(0);
    ";
    m.extend(&parse_file(global_src)).unwrap();
}

#[test]
fn apply_composes_with_inline_omega() {
    let src = "
        theorem seed(n: Nat): n < n + 1 = omega();
        axiom use_lt: (a: Nat) -> (b: Nat) -> a < b -> a <= b;
        theorem bound(n: Nat): n <= n + 1 = apply(use_lt, n, n + 1, omega());
    ";
    let mut decls = vec![];
    let mut m = Module::default();
    m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
    let bytes = wire::encode(&terms(&m, decls)).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
}
