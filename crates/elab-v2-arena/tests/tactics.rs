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

/// What `calc` finds in the library: `std::core::relation::laws` and
/// `std::num::nat`.
const JOINS: &str = "
    class Trans<A>(R: A → A → Sort, S: A → A → Sort, T: A → A → Sort) {
        rel_chain: (x, y, z: A) → R(x, y) → S(y, z) → T(x, z),
    }
    class Symmetric<A>(R: A → A → Sort) { rel_sym: (x, y: A) → R(x, y) → R(y, x) }
    theorem le_le(a, b, c: Nat, p: a <= b, q: b <= c): a <= c { by omega }
    theorem le_lt(a, b, c: Nat, p: a <= b, q: b < c): a < c { by omega }
    theorem lt_le(a, b, c: Nat, p: a < b, q: b <= c): a < c { by omega }
    theorem lt_lt(a, b, c: Nat, p: a < b, q: b < c): a < c { by omega }
    fn Le(a, b: Nat) → Sort { a <= b }
    fn Lt(a, b: Nat) → Sort { a < b }
    inst fn nat_le_le() → Trans<Nat>(Le, Le, Le) { Trans::mk(le_le) }
    inst fn nat_le_lt() → Trans<Nat>(Le, Lt, Lt) { Trans::mk(le_lt) }
    inst fn nat_lt_le() → Trans<Nat>(Lt, Le, Lt) { Trans::mk(lt_le) }
    inst fn nat_lt_lt() → Trans<Nat>(Lt, Lt, Lt) { Trans::mk(lt_lt) }
";

/// `x = x`, with the order that `linarith` works on.
const ORDERED: &str = "{ have low: x <= x := by linarith; Refl() }";

#[test]
fn rewriting_a_function_preserves_the_local_argument() {
    let src = "
        axiom f: Nat -> Nat;
        axiom g: Nat -> Nat;
        theorem pointwise(p: f == g, x: Nat): f(x) == g(x) { by { simp(p) } }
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
        theorem inline_simp(p: f == g, x: Nat): f(x) == g(x) { simp(p) }
        theorem inline_omega(n: Nat): n < n + 1 { omega() }
        axiom use_lt: (a: Nat) -> (b: Nat) -> a < b -> a <= b;
        theorem inline_arg(n: Nat): n <= n + 1 { use_lt(n, n + 1, omega()) }
        theorem inline_let(n: Nat): n < n + 1 { { let h: n < n + 1 = omega(); h } }
        theorem shadow_local(omega: Nat -> Nat, x: Nat): Nat { omega(x) }
        theorem expr_calc(a, b, c: Nat, p: a == b, q: b == c): a == c { calc {
            a = b := p,
            = c := q,
        } }
        theorem by_calc_sugar(a, b, c: Nat, p: a == b, q: b == c): a == c { by calc {
            a = b := p,
            = c := by rw(q),
        } }
    ";
    let mut decls = vec![];
    let mut m = Module::default();
    m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
    let bytes = wire::encode(&terms(&m, decls)).unwrap();
    assert!(wire::replay(&bytes, wire::Limits::default()).unwrap().len() >= 10);

    let err = m.extend(&parse_file("theorem missing_goal: Nat { { let h = omega(); 0 } }")).unwrap_err();
    assert!(err.message.contains("requires an expected type"), "{err:?}");

    let err = m.extend(&parse_file("theorem bad_inline(n: Nat): n + 1 < n { omega() }")).unwrap_err();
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
        let src = format!("theorem result: a == b {{ {call} }}");
        let e = m.extend(&parse_file(&src)).unwrap_err();
        assert_eq!(&src.as_str()[e.span], span, "{e:?}");
        assert!(e.message.contains(reason), "{e:?}");
        assert_eq!(e.is_resource_error(), reason == "budget");
        assert!(m.lookup("result").is_none());
    }
    m.extend(&parse_file("theorem result: a == b { by { simp(ab) } }"))
        .unwrap();
}

#[test]
fn producer_errors_point_to_the_failing_argument_or_goal() {
    let mut m = elaborate(
        "
        inductive Bool { False, True }
        axiom lower: Nat -> Nat -> Sort;
        axiom previous: Pi(λ (d: Nat) => lower(Succ(d), d));
        axiom weaken: Pi(λ (d: Nat, j: Nat) => lower(d, j) -> lower(Succ(d), j));
        fn Below(d: Nat, r: Nat -> Nat, s: Nat -> Nat) -> Sort {
            Pi(λ (j: Nat) => lower(d, j) -> s(j) == r(j))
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
            wrong: Below(Succ(d), r, t)): {goal} {{ {block} }}"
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
        theorem chain(x: Nat, y: Nat, z: Nat, p: x == y, q: y == z): x == z { by { chain_eq(x, (y, p), (z, q)) } }
        theorem empty(x: Nat): x == x { by { chain_eq(x) } }
        theorem deep(x: Nat, y: Nat, z: Nat, p: x == y, q: y == z):
            f(x, 0, y) == f(y, 0, z) { by { congr_args(f, p, q) } }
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
            {goal} {{ by {{ {call} }} }}");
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
        let src = format!("theorem bad(x: Nat): {lhs} == h(x) {{ {block} }}");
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
        axiom fake(p: 0 == 1): Pi(λ (x: Nat) => add(x, 0) == x);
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
    rejected_argument(&mut m, &format!("theorem rejected(x: Nat): x == x {{ {invalid} }}"), "fake(Refl())");
    m.extend(&parse_file(&format!("theorem rejected(x: Nat): x == x {{ {block} }}"))).unwrap();
    let src = format!("theorem twice(x: Nat): mul(2, x) == add(x, x) {{ {block} }}");
    m.extend(&parse_file(&src)).unwrap();
    for (call, blame, reason) in [
        (block.to_owned(), block, "mul(2, x) == x"),
        (block.replace("add, mul", "add, add"), "add", "distinct"),
        (block.replace("az,", "za,"), "za", "nat_ring law 1"),
        (block.replace("add,", "x,"), "x", "operation name"),
        (block.replace(", dist", ""), "by { nat_ring(add, mul, az, za, next, aa, ac, mz, ms, ma, mc) }", "ten laws"),
    ] {
        let src = format!("theorem bad(x: Nat): mul(2, x) == x {{ {call} }}");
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
        "axiom a: Nat; theorem prior: a == a { Refl() }",
        "theorem concrete: 2 + 3 <= 6 { by omega }",
        "theorem strict(x, y: Nat, h: x <= y): x < y + 1 { by { omega } }
         theorem unequal(x, y: Nat, h: x < y): x != y { by omega }
         theorem equal(x, y: Nat, h: x <= y, k: y <= x): x == y { by omega }
         theorem twice(x: Nat): 2 * x == x + x { by omega }
         theorem clash(x, y: Nat, h: x != y, k: x == y): Empty { by omega }",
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
    heather_k1_nat::NatPrelude::install(&mut installed).unwrap();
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
        ("18446744073709551615 * 18446744073709551615 == 0", "It can't work out 18446744073709551615 * 18446744073709551615"),
    ] {
        let src = format!("theorem bad(x: Nat): {goal} {{ by {{ omega }} }}");
        let e = m.extend_with(&parse_file(&src), |_| panic!("published failed proof")).unwrap_err();
        assert_eq!(&src.as_str()[e.span], "by { omega }", "{e:?}");
        assert!(e.message.contains(reason), "{e:?}");
        assert!(!e.is_resource_error());
        assert_eq!(m.len(), 1);
        assert_eq!(m.lookup("bad"), None);
    }
    m.extend(&parse_file("theorem bad(x: Nat): x < Succ(x) { by omega }")).unwrap();
}

#[test]
fn rw_selects_direction_and_occurrence_and_reports_residuals() {
    let mut m = elaborate("
        axiom f: Nat -> Nat -> Nat;
        axiom left: Pi(λ (x: Nat) => f(x, 0) == x);
        theorem pattern(x: Nat): f(x, 0) == x { by rw(left) }
        theorem back(x, y: Nat, p: x == y): y == x { by { rw(-p) } }
        theorem many(x, y, z: Nat, p: x == y, q: z == y): x == z { by rw(p, -q) }
        theorem second(x, y: Nat, p: x == y): f(x,x) == f(x,y) { by rw((p, 1)) }
        theorem reverse(x, y: Nat, p: x == y): f(y,y) == f(y,x) { by rw((-p, 1)) }
    ").unwrap();
    let src = "theorem bad(x, y: Nat, p: x == y): x == y { by { rw(p, (-p, 2)) } }";
    let e = m.extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span], "(-p, 2)", "{e:?}");
    assert_eq!(e.message, "rw rewrite step 2 left residual y == y (occurrence 2)");
}

/// `x + y` and the function that an instance names for it, on either side.
#[test]
fn rw_reads_an_operation_as_the_function_an_instance_names() {
    elaborate("
        class Add<A> { add as +: A -> A -> A }
        class Magma<A> extends Add<A> { law: (x, y: A) -> x + y == y + x }
        axiom f: Nat -> Nat -> Nat;
        axiom f_comm(x, y: Nat): f(x, y) == f(y, x);
        axiom twice(x: Nat): f(x, x) == x;
        inst fn natMagma -> Magma<Nat> { Magma::mk(Add::mk(f), f_comm) }
        theorem swap<K: Magma>(x, y: K): x + y == y + x { K.law(x, y) }
        theorem in_general<K: Magma>(g: K -> K, x, y: K): g(x + y) == g(y + x) { by rw(swap(x, y)) }
        theorem rule_has_the_symbol(g: Nat -> Nat, x, y: Nat): g(f(x, y)) == g(f(y, x)) { by rw(swap(x, y)) }
        theorem goal_has_the_symbol(g: Nat -> Nat, x: Nat): g(natMagma.add(x, x)) == g(x) { by rw(twice(x)) }
        theorem both_have_it(g: Nat -> Nat, x, y: Nat): g(natMagma.add(x, y)) == g(natMagma.add(y, x)) { by rw(swap(x, y)) }
    ").unwrap();
}

#[test]
fn by_unfold_and_extensionality() {
    elaborate("
        fn inc(x: Nat) -> Nat { Succ(x) }
        theorem expand(x: Nat): inc(x) == Succ(x) { by { unfold_eq(inc) } }
        theorem eta(f: Nat -> Nat): f == (λ (x: Nat) => f(x)) { by { ext_pi } }
        theorem pair(x, y, z: Nat, h: y == z): (x,y) == (x,z) { by { ext_sigma(Refl(x), h) } }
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
        theorem prior: id(0) == 0 { Refl() }
    ").unwrap();
    let before = m.len();
    let src = "theorem bad(x: Nat, h: 2 * x == 4): Empty { by omega }";
    let e = m.extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span], "by omega", "{e:?}");
    assert_eq!(m.len(), before);
    m.extend(&parse_file("
        theorem parity(x: Nat, h: 2 * x == 1): Empty { by omega }
        theorem ok(xs: Stream(Nat), x: Nat, h: Lt(x,3)): Le(Add(x,1),3) { by omega }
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
        theorem branches(x: Nat): x == x { match x { Zero => by omega, Succ(k) => by omega } }
    ").unwrap();
}

#[test]
fn omega_match_arithmetic_branches() {
    elaborate("
        theorem strict(x: Nat): Lt(x, Add(x, 1)) { match x { Zero => by omega, Succ(k) => by omega } }
        theorem bound(x: Nat): Le(Mul(2, x), x + x) { match x { Zero => by omega, Succ(k) => by omega } }
        theorem twice(x: Nat): 2 * x = Add(x, x) {
            match x { Zero => by omega, Succ(k) => by omega }
        }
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
        theorem unused(N: Sort, h: size(N) == 0): 0 == 0 {{ by omega }}
        theorem used(N: Sort, h: size(N) < 3): size(N) <= 5 {{ by omega }}
        theorem reduced(n: Nat, h: count(n) < 3): count(0 + n) + 1 < 5 {{ by omega }}
    ")).unwrap();
    // Different terms are different numbers.
    let src = format!("{size} theorem bad(m, n: Nat, h: count(m) < 3): count(n) < 3 {{ by omega }}");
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
        theorem nested: Pick(Add(Add(0, 0), 1)) { by omega }
        theorem computed: Pick(Add(1, 0)) { by omega }
    ").unwrap();
}

#[test]
fn omega_reuses_completed_add_probes() {
    let t = format!("{}1{}", "Add(0, ".repeat(65), ")".repeat(65));
    elaborate(&format!("
        fn Pick(n: Nat) -> Sort {{ match n {{ Zero => Empty, Succ(k) => k == 0 }} }}
        theorem computed: Pick({t}) {{ by omega }}
    ")).unwrap();
}

#[test]
fn omega_let_have_reducible_aliases() {
    elaborate("
        fn Number() -> Sort { Nat }
        theorem same(x: Number()): x == x { by omega }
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
        theorem bad(x: Nat): inc(x) == x { by unfold_eq(inc) }";
    let e = Module::default().extend(&parse_file(src)).unwrap_err();
    assert_eq!(&src[e.span], "by unfold_eq(inc)");
    assert_eq!(e.message, "unfold_eq endpoint mismatch, expected Succ(x), got x");
}

#[test]
fn weighted_linarith_and_omega_share_one_nat_prelude() {
    let chains = r#"
        theorem weighted(a,b,c,d: Nat, p: a <= b, q: c < d):
            2 * a + 3 * c < 2 * b + 3 * d { by { linarith((2,p), (3,q)) } }
        theorem cycle(x,y: Nat, p: x < y, q: y <= x): Empty { by { linarith((2,p), (2,q)) } }
    "#;
    let omega = "theorem arithmetic(x: Nat): x < Succ(x) { by omega }";
    for files in [[chains,omega],[omega,chains]] {
        let mut m = Module::default();
        let mut decls = vec![];
        for src in files {
            m.extend_with(&parse_file(src), |d|decls.push(d))
                .unwrap_or_else(|e|panic!("{e:?} at {}", &src[e.span]));
        }
        let decls = terms(&m,decls);
        assert_eq!(decls.len(), heather_k1_nat::BLOCK_LEN + 3);
        assert!(!decls.iter().any(|d|matches!(d,heather_k1::Decl::Axiom { .. })));
        let bytes = wire::encode(&decls).unwrap();
        assert_eq!(wire::replay(&bytes,wire::Limits::default()).unwrap().len(),m.len());
    }
}

#[test]
fn linarith_argument_errors_are_atomic_and_located() {
    let mut m = elaborate("fn keep -> Nat { 1 }").unwrap();
    let before = m.len();
    for (call,span,msg) in [
        ("linarith((1,p), (0, 7))","(0, 7)","linarith expected Nat equality or order proof"),
        ("linarith((1,p), (2, 7))","(2, 7)","linarith expected Nat equality or order proof"),
        ("linarith((p, 1))","p","expected Nat weight"),
        ("linarith((1, p, q))","(1, p, q)","expected (weight, proof)"),
    ] {
        let src = format!("theorem bad(A: Sort, x,y,z: Nat, p: x == y, q: y == z, a: A, h: a == a):
            x == z {{ by {{ {call} }} }}");
        let e = m.extend_with(&parse_file(&src), |_|panic!("published failed proof")).unwrap_err();
        assert_eq!(e.span.start as usize,src.rfind(span).unwrap(),"{e:?}");
        assert_eq!(&src.as_str()[e.span],span);
        assert_eq!(e.message,msg);
        assert_eq!(m.len(),before);
        assert!(m.lookup("bad").is_none());
    }
    // Retired `linarith_chain` is no longer a built-in tactic.
    let e = m.extend_with(&parse_file("theorem old(x: Nat): x == x { by linarith_chain((1, Refl(x))) }"),
        |_| panic!("published retired tactic")).unwrap_err();
    assert!(e.message.contains("unknown tactic `linarith_chain`"), "{e:?}");
    assert_eq!(m.len(), before);
}

/// The theorems of `src` after `JOINS`, checked and replayed by the kernel.
fn calculates(src: &str) {
    let mut m = elaborate(JOINS).unwrap();
    let before = m.len();
    m.extend(&parse_file(src)).unwrap_or_else(|e| panic!("{e} at {}", &src[e.span]));
    assert!(m.len() > before);
}

#[test]
fn a_step_takes_any_proof() {
    calculates("
        theorem tactics(a, b, c: Nat, h: a = 2 * b, g: b < c): a < c + c {
            calc { a = 2 * b := h, = b + b := by ring, < c + c := by omega }
        }
        theorem blocks(f: Nat → Nat, a, b, c: Nat, h: a = b, g: b = c): f(a) + 1 = f(c) + 1 {
            calc {
                f(a) + 1 = f(b) + 1 := by rw(h),
                = f(c) + 1 := { have same: f(b) = f(c) := by { rw(g) }; calc { f(b) + 1 = f(c) + 1 := by rw(same) } },
            }
        }
        theorem as_a_term(a, b: Nat, h: a = b): b = a {
            let there = calc { a = b := h };
            calc { b = a := by rw(there) }
        }");
}

#[test]
fn a_chain_over_products_takes_one_budget_for_each_step() {
    // The first version for K1 checked every step's proof four times within
    // one budget. These four are close to what `ring` itself can do.
    calculates("
        theorem next(t, k: Nat, h: 2 * t = k * (k + 1)): 2 * (t + Succ(k)) = Succ(k) * (Succ(k) + 1) {
            calc {
                2 * (t + Succ(k)) = 2 * t + 2 * Succ(k) := by ring,
                = k * (k + 1) + 2 * Succ(k) := by rw(h),
                = Succ(k) * (Succ(k) + 1) := by ring,
            }
        }
        theorem more(a, b: Nat): (a + b) * (a + b) + (a + b) = b * (b + 2 * a + 1) + a * (a + 1) {
            calc {
                (a + b) * (a + b) + (a + b) = (a + b) * (a + b + 1) := by ring,
                = a * (a + b + 1) + b * (a + b + 1) := by ring,
                = a * a + a * b + a + (b * a + b * b + b) := by ring,
                = b * (b + 2 * a + 1) + a * (a + 1) := by ring,
            }
        }");
}

#[test]
fn a_chain_proves_what_its_relations_give() {
    calculates("
        theorem strict(a, b, c, e: Nat, p: a <= b, q: b < c, r: c = e): a < e {
            calc { a <= b := p, < c := q, = e := r }
        }
        theorem down(a, b, c, e: Nat, p: a > b, q: b = c, r: c >= e): a > e {
            calc { a > b := p, = c := q, >= e := r }
        }
        theorem unequal(a, b, c: Nat, p: a = b, q: b ≠ c): a ≠ c { calc { a = b := p, ≠ c := q } }
        theorem family<A>(R: A → A → Sort, a, b, c, e: A, p: a = b, q: R(b, c), r: c = e): R(a, e) {
            calc { a = b := p, R(_, c) := q, = e := r }
        }");
}

#[test]
fn a_type_can_bring_its_own_relations() {
    calculates("
        inductive Word { End, Letter(c: Nat, rest: Word) }
        theorem here<A>(R, S: A → A → Sort, inst d: Trans<A>(R, S, S), a, b, c: A, p: R(a, b), q: S(b, c)): S(a, c) {
            calc { R(a, b) := p, S(_, c) := q }
        }
        class Prefixes(Prefix, Before: Word → Word → Sort) {
            joined: Trans<Word>(Prefix, Before, Before),
            after: Trans<Word>(Before, Prefix, Before),
            back: Symmetric<Word>(Prefix),
        }
        inst fn joins(implicit P, B: Word → Word → Sort, inst d: Prefixes(P, B)) → Trans<Word>(P, B, B) { d.joined }
        inst fn follows(implicit P, B: Word → Word → Sort, inst d: Prefixes(P, B)) → Trans<Word>(B, P, B) { d.after }
        inst fn turns(implicit P, B: Word → Word → Sort, inst d: Prefixes(P, B)) → Symmetric<Word>(P) { d.back }
        // An ordinary parameter brings its laws along.
        theorem words(P, B: Word → Word → Sort, d: Prefixes(P, B), a, b, c: Word, p: P(a, b), q: B(b, c)): B(a, c) {
            calc { P(a, b) := p, B(_, c) := q }
        }
        theorem turned(P, B: Word → Word → Sort, d: Prefixes(P, B), a, b, c: Word, p: B(b, a), q: P(b, c)): B(c, a) {
            calc { P(c, b) := d.back.rel_sym(b, c, q), B(_, a) := p }
        }
        // A symmetric step may be written the other way round.
        theorem either_way(P, B: Word → Word → Sort, d: Prefixes(P, B), a, b, c, e: Word, o: P(b, a), p: B(b, c), q: P(e, c)): B(a, e) {
            calc { P(a, b) := d.back.rel_sym(b, a, o), B(_, c) := p, P(e, _) := q }
        }");
}

#[test]
fn an_equation_can_be_written_from_its_other_end() {
    calculates("
        theorem last(a, b, c: Nat, h: a = b, g: c = b): a = c { calc { a = b := h, c = _ := g } }
        theorem between(a, b, c, d: Nat, h: a = b, g: c = b, k: c = d): a = d { calc { a = b := h, c = _ := g, = d := k } }
        theorem below(a, b, c: Nat, h: b < a, g: c = b): a > c { calc { a > b := h, c = _ := g } }");
}

#[test]
fn steps_use_the_operators_of_a_class() {
    calculates("
        class Ordered<K> {
            join as +: K → K → K,
            same as ≈: K → K → Sort,
            le as <=: K → K → Sort,
            lt as <: K → K → Sort,
            turn: (x, y: K) → same(x, y) → same(y, x),
            le_same: (x, y, z: K) → le(x, y) → same(y, z) → le(x, z),
            le_lt: (x, y, z: K) → le(x, y) → lt(y, z) → lt(x, z),
        }
        inst fn turns<K>(inst d: Ordered<K>) → Symmetric<K>(d.same) { Symmetric::mk(d.turn) }
        inst fn then_same<K>(inst d: Ordered<K>) → Trans<K>(d.le, d.same, d.le) { Trans::mk(d.le_same) }
        inst fn then_lt<K>(inst d: Ordered<K>) → Trans<K>(d.le, d.lt, d.lt) { Trans::mk(d.le_lt) }
        theorem mixed<K>(inst d: Ordered<K>, a, b, c, e: K, p: a <= b + c, q: b + c ≈ c + b, r: c + b < e): a < e {
            calc { a <= b + c := p, ≈ c + b := q, < e := r }
        }
        // Down, an equation of the class turns around.
        theorem down<K>(d: Ordered<K>, a, b, c: K, p: a ≈ b, q: c <= b): a >= c {
            calc { a ≈ b := p, >= c := q }
        }");
}

#[test]
fn a_long_chain_needs_no_deep_stack() {
    let n = 50;
    let steps = (1..=n).map(|i| format!("< f({i}) := h({}), = f({i}) := Refl(),", i - 1)).collect::<String>();
    calculates(&format!("theorem long(f: Nat → Nat, h: (n: Nat) → f(n) < f(n + 1)): f(0) < f({n}) {{
        calc {{ f(0) = f(0) := Refl(), {steps} }}
    }}"));
}

#[test]
fn a_refused_step_is_named_and_shown_where_it_is() {
    let mut m = elaborate(JOINS).unwrap();
    let before = m.len();
    for (steps, goal, span, lines) in [
        // Up, then down.
        ("a <= b := p, > c := r", "a < c", "> c",
            "calc step 2 goes down and the steps before it go up\n step 1: a <= b\n step 2: c < b"),
        ("b > c := r, = c := Refl(), <= d := by omega", "c < d", "<= d",
            "calc step 3 goes up and the steps before it go down\n step 1: c < b\n step 3: c <= d"),
        // Two relations that give nothing.
        ("a ≠ b := s, ≠ c := t", "a ≠ c", "≠ c", "calc can't join these steps\n step 1: a != b\n step 2: b != c\n\
            there is no instance of Trans<Nat>(λ n m => n != m, λ n m => n != m, _)"),
        // A weaker goal is not filled in silently.
        ("a <= b := p, < d + 1 := by omega", "a <= d + 1", "calc { a <= b := p, < d + 1 := by omega }",
            "the steps of this calc don't prove the goal\n  goal: a <= d + 1\nproved: a < d + 1"),
        // Proofs that fail.
        ("a <= b := p, <= d := p", "a <= d", "p", "type mismatch\nexpected: b <= d\n   found: a <= b\nin calc step 2: b <= d"),
        ("a <= b := p, <= c := by omega", "a <= c", "by omega", "in calc step 2: b <= c"),
        ("a <= b := p, <= d := ?next", "a <= d", "?next", "unsolved hole `?next`\ngoal: b <= d\ncontext:\n  a: Nat\n"),
        // Statements that are none, or start elsewhere.
        ("a + b := p, <= d := q", "a <= d", "a + b", "expected type\nin calc step 1"),
        ("a <= b := p, <= nowhere := q", "a <= d", "nowhere", "unknown name `nowhere`\nin calc step 2"),
        ("a <= b := p, a <= d := q", "a <= d", "a <= d",
            "calc step 2 doesn't continue from the step above\n above: … b\n  here: a <= d"),
        ("Nat := a", "a <= d", "Nat", "calc step 1 isn't a relation between two ends: Nat"),
    ] {
        let src = format!("theorem bad(a, b, c, d: Nat, p: a <= b, q: b <= d, r: c < b, s: a ≠ b, t: b ≠ c): {goal} {{ calc {{ {steps} }} }}");
        let e = m.extend_with(&parse_file(&src), |_| panic!("published {steps}")).unwrap_err();
        assert_eq!(&src.as_str()[e.span], span, "{e}");
        assert!(e.to_string().contains(lines), "{e}");
        assert_eq!(m.len(), before);
    }
}

#[test]
fn a_chain_without_the_relation_laws_says_what_to_import() {
    let src = "theorem order(a: Nat): a <= a { by omega } theorem bad(a, b, c: Nat, p: a <= b, q: b <= c): a <= c { calc { a <= b := p, <= c := q } }";
    let e = Module::default().extend(&parse_file(src)).unwrap_err();
    assert!(e.message.contains("Add `import std::core::relation::laws;`"), "{e}");
}

#[test]
fn linarith_publishes_exact_nat_prelude_after_prefix() {
    let mut m = elaborate("axiom keep: Nat;").unwrap();
    let mut expected = heather_k1::Draft::default();
    expected.add(&heather_k1::Decl::Axiom { univ_params:0, ty:heather_k1::Node::Nat.expr() },10_000).unwrap();
    let mut published = vec![];
    m.extend_with(&parse_file("theorem same: keep == keep { have low: keep <= keep := by linarith; Refl() }"),
        |d|published.push(d)).unwrap();
    let (_,block) = heather_k1_nat::NatPrelude::install_with_decls(&mut expected).unwrap();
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
fn rewritten_goals_replay() {
    let src = r#"
        theorem weak(x,y: Nat, p: x == y, h: y <= y): x <= x { rw(p); h }
        theorem strict(x,y: Nat, p: x == y, h: x < x): y < y { rw(-p); h }
        theorem path(x,y,z,w: Nat, p: x == y, q: z == y, h: z == w):
            x == w { rw(p, -q); h }
        theorem pred(P: Nat -> Sort, x,y,z: Nat, p: x == y, q: z == y, h: P(z)):
            P(x) { rw(p, -q); h }
        theorem stmt(P: Nat -> Sort, x,y: Nat, p: x == y, h: P(y)):
            P(x) { rw(p); h }
    "#;
    for prefix in ["theorem warm: 0 <= 1 { by omega }","theorem warm: 0 <= 1 { by linarith }"] {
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
    let mut m = elaborate("theorem warm: 0 <= 1 { by omega }").unwrap();
    let before = m.len();
    for (call,span,msg) in [
        ("rw(p, h); p","h","rw takes proofs of"),
        ("rw(p, 7); h","7","rw takes proofs of"),
        ("rw(p); p","p","type mismatch"),
        ("rw(p); missing","missing","unknown name"),
    ] {
        let src = format!("theorem bad(x,y: Nat, p: x == y, h: y < y): x < y {{ {call} }}");
        let e = m.extend_with(&parse_file(&src),|_|panic!("published failed rewrite")).unwrap_err();
        assert_eq!(&src.as_str()[e.span],span,"{e:?}");
        assert_eq!(e.span.start as usize,src.rfind(span).unwrap());
        assert!(e.message.contains(msg),"{e:?}");
        assert_eq!(m.len(),before);
        assert!(m.lookup("bad").is_none());
    }
    m.extend(&parse_file("theorem bad(x,y: Nat, p: x == y, h: y < y): x < y { rw(p); h }")).unwrap();
}

#[test]
fn omega_and_linarith_elaborate_identical_kernel_types_and_interoperate() {
    // Regression for #1: the proof tactic must never change the kernel constants
    // in a declaration's statement.
    let mut m = Module::default();
    let mut decls = vec![];
    let src = "
        theorem via_omega(a, b: Nat, h: a <= b): 2 * a + 1 < 2 * b + 2 { by omega }
        theorem via_linarith(a, b: Nat, h: a <= b): 2 * a + 1 < 2 * b + 2 { by linarith }
        theorem via_linarith_weighted(a, b: Nat, h: a <= b): 2 * a + 1 < 2 * b + 2 { by linarith((2, h)) }
        theorem mixed_lt(x: Nat): x < Succ(x) {
            have same: x <= x := by linarith;
            by omega
        }
        theorem mixed_eq(x, y: Nat, h: x <= y, k: y <= x): x == y {
            have same: x <= x := by linarith;
            by omega
        }
        theorem sealed_in_linarith(x: Nat): x < Succ(x) { by linarith(mixed_lt(x)) }
    ";
    m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
    let omega_id = m.lookup("via_omega").unwrap();
    let linarith_id = m.lookup("via_linarith").unwrap();
    let weighted_id = m.lookup("via_linarith_weighted").unwrap();
    let export_ty = |m: &Module, id| m.arena().export(m.arena().decl_type(id).unwrap()).unwrap();
    let omega_ty = export_ty(&m, omega_id);
    assert_eq!(omega_ty, export_ty(&m, linarith_id));
    assert_eq!(omega_ty, export_ty(&m, weighted_id));
    for id in [omega_id, linarith_id, weighted_id] {
        assert_eq!(m.read_back(id, "").unwrap().problem, None);
    }
    let decls = terms(&m, decls);
    // Only ONE 60-slot built-in Nat prelude was installed across all 6 theorems.
    assert_eq!(decls.len(), heather_k1_nat::BLOCK_LEN + 6);
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());

    // Also verify when `by linarith` comes first before `by omega`.
    let mut rev = Module::default();
    let rev_src = format!("
        theorem first_linarith(a, b: Nat, h: a <= b): 2 * a + 1 < 2 * b + 2 {{ by linarith }}
        theorem then_omega(a, b: Nat, h: a <= b): 2 * a + 1 < 2 * b + 2 {{ by omega }}
        theorem comp(x: Nat): x == x {ORDERED}
    ");
    rev.extend(&parse_file(&rev_src)).unwrap();
    let a = export_ty(&rev, rev.lookup("first_linarith").unwrap());
    let b = export_ty(&rev, rev.lookup("then_omega").unwrap());
    assert_eq!(a, b);
    assert_eq!(a, omega_ty);
}

#[test]
fn late_kernel_failure_discards_the_entire_installation() {
    let mut m = elaborate("axiom prefix: Nat;").unwrap();
    let nodes = m.arena().nodes().to_vec();
    for proof in ["by omega", "by linarith"] {
        let src = format!("theorem retry(x: Nat): 0 == 1 {{
            have valid: x <= x := {proof};
            Refl()
        }}");
        let e = m.extend_with(&parse_file(&src), |_| panic!("published failed batch")).unwrap_err();
        assert_eq!(e.message, "K1 rejected declaration");
        assert_eq!(m.arena().nodes(), nodes);
        assert_eq!(m.len(), 1);
        assert_eq!(m.lookup("retry"), None);
        assert!(m.arena().decl_type(1).is_err());
    }
    m.extend(&parse_file("theorem retry(x: Nat): x == x { by omega }")).unwrap();
    assert_eq!(m.lookup("retry"), Some(61));
}

#[test]
fn ordinary_rewrite_does_not_bootstrap_order() {
    let m = elaborate("theorem eq(x,y: Nat, p: x == y): x == y { rw(p); Refl(y) }").unwrap();
    assert_eq!(m.len(), 1);
}

#[test]
fn failed_second_installation_preserves_sealed_laws() {
    let mut m = elaborate("theorem sealed(x: Nat): x <= x { by omega }").unwrap();
    let before = m.len();
    m.extend_with(&parse_file("theorem bad(x: Nat): x < 0 { by linarith }"),
        |_| panic!("published failed calculation")).unwrap_err();
    m.extend(&parse_file("theorem next(x: Nat): x <= Succ(x) { by omega }")).unwrap();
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
        theorem ok(x: Nat): x + 1 == Succ(x) { by omega }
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
        theorem involution(b: Bool): flip(flip(b)) == b { by finite_cases(b) }
        fn bump(x: Nat) -> Nat { Succ(x) }
        theorem opened(x: Nat): bump(x) == Succ(x) { by expose(bump) }
        theorem exact(x,y: Nat, p: x == y): Succ(x) == Succ(y) { by rewrite_exact(p) }
        axiom lower: Nat -> Nat -> Sort;
        axiom previous: Pi(λ (d: Nat) => lower(Succ(d), d));
        axiom weaken: Pi(λ (d: Nat, j: Nat) => lower(d, j) -> lower(Succ(d), j));
        fn Below(d: Nat, r: Nat -> Nat, s: Nat -> Nat) -> Sort {
            Pi(λ (j: Nat) => lower(d, j) -> s(j) == r(j))
        }
        axiom bad(p: 0 == 1): Pi(λ (d: Nat) => lower(Succ(d), d));
    ").unwrap();
    rejected_argument(&mut m, "
        theorem rejected(d: Nat, r,s,t: Nat -> Nat, p: Below(d,r,s), q: Below(Succ(d),s,t)):
            Below(d,r,t) { by frame(bad(Refl()), weaken, p, q) }
    ", "bad(Refl())");
    m.extend(&parse_file("
        theorem composed(d: Nat, r,s,t: Nat -> Nat, p: Below(d,r,s), q: Below(Succ(d),s,t)):
            Below(d,r,t) { by frame(previous, weaken, p, q) }
    ")).unwrap();
}

#[test]
fn kernel_rejects_wrong_endpoints_and_unused_proofs_before_publication() {
    let mut m = elaborate("theorem same(n: Nat): n == n { Refl() }").unwrap();
    for (rhs, body) in [
        ("Succ(n)", "same(n)"),
        ("n", "let bound: n + 0 == n := by omega; let bad: n == Succ(n) := Refl(); same(n)"),
    ] {
        let src = format!("theorem rejected(n: Nat): n == {rhs} {{ {body} }}");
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
            rw(h, p);
            q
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
fn rewrite_carries_proofs_that_use_a_changed_binder() {
    // The argument of g is a proof about x. Only the type of h mentions f(x).
    // Check both directions of transport and a second binder depending on h.
    let ast = parse_file("
        theorem again(f: Nat → Nat, x: Nat, h: f(x) == x): x == x { Refl() }

        theorem under(f: Nat → Nat, g: (n: Nat) → ∥n == n∥ → Nat, x, y: Nat, same: f(x) == y):
            ∀ h: f(x) == x, g(x, again(f, x, h)) == g(x, Refl(x)) {
            rw(same);
            λ _ => Refl()
        }

        theorem through(f: Nat → Nat, g: (n: Nat) → ∥n == n∥ → Nat, x, y: Nat, same: f(x) == y,
            given: ∀ h: f(x) == x, ∀ p: h == h, g(x, again(f, x, h)) == y):
            ∀ h: y == x, ∀ p: h == h, g(x, Refl(x)) == y {
            rw(same) in given;
            given
        }

        // The next rule supplies its own proof, independent of the binder.
        fn keep(n: Nat, p: ∥n == n∥) → Nat { n }
        theorem kept(n: Nat): keep(n, Refl(n)) == n { Refl() }
        theorem second(f: Nat → Nat, x, y: Nat, same: f(x) == y):
            ∀ h: f(x) == x, keep(x, again(f, x, h)) == x {
            rw(same, kept(x));
            λ _ => Refl()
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
        theorem right(x: Nat): x + 0 == x { by omega }
        theorem step(x, y: Nat): x + Succ(y) == Succ(x + y) { by omega }
        theorem lift(x, y: Nat, p: x == y): Succ(x) == Succ(y) { by omega }
        theorem other(x, y: Nat, p: x == y): x + 0 == y { by omega }
        theorem diagonal(x: Nat): x <= x { by omega }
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
        axiom good: Pi(λ (x: Nat) => ident(x) == x);
        axiom law: Pi(λ (n: Nat) => n == Succ(n) -> Pi(λ (x: Nat) => ident(x) == x));
        theorem same(x: Nat): x == x { Refl() }
    ").unwrap();
    let before = m.len();
    let src = "
        theorem retry(n, x: Nat): ident(x) == x {
            let z: Nat := n;
            rw(law(z, Refl()));
            same(x)
        }
    ";
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let error = m.extend_with(&ast, |_| panic!("published invalid rule")).unwrap_err();
    assert!(format!("{error:?}").contains("`Refl()` proves an equality only when both sides compute to the same value"), "{error:?}");
    assert_eq!(&src[error.span], "Refl()");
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

    let src = "theorem open_hole(n: Nat, h: P(n)): Q(n) { defer() }";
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
    let src = "theorem via_by(n: Nat): P(n) { by { defer() } }";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "defer()", "{e:?}");
    assert!(e.message.contains("deferred goal: P(n)"), "{e:?}");
    assert_eq!(m.len(), before);

    // Rejects arguments strictly.
    let src = "theorem with_arg(n: Nat): P(n) { defer(n) }";
    let e = m.extend_with(&parse_file(src), |_| panic!("published deferred goal")).unwrap_err();
    assert_eq!(&src[e.span], "n", "{e:?}");
    assert!(e.message.contains("takes no arguments"), "{e:?}");
    assert_eq!(m.len(), before);

    // Empty context.
    let src = "theorem empty_ctx: 0 == 0 { defer() }";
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

        theorem close_exact(n: Nat): P(n) { apply(direct, n) }
        theorem close_unify(n: Nat): P(n) { apply(direct) }
        theorem close_implicit(x, y: Nat, p: x == y): y == x { apply(eq_sym, p) }
        theorem close_partial(a, b: Nat): R(a, b) { apply(dep_r, 0) }
        theorem close_partial_implicit(k: Nat, x, y: Nat, p: x == y): R(k, k) { apply(dep_r_imp, k, x, y, p) }
        theorem close_partial_implicit_unify(k: Nat): R(k, k) { apply(dep_r_imp, k, 0, 0, Refl()) }
        theorem close_partial_arg(a, b: Nat, pa: P(a)): R(a, b) { apply(mk_r, a, b, pa) }
        theorem close_pi_goal: Nat -> Nat { apply(id_nat) }
        theorem close_from_local(f: (x: Nat) -> P(x) -> Q(x), n: Nat, pn: P(n)): Q(n) { apply(f, n, pn) }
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

    let src = "theorem missing_one(n: Nat): Q(n) { apply(use_p) }";
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(use_p)", "{e:?}");
    assert!(e.message.contains("unsolved subgoal"), "{e:?}");
    assert!(e.message.contains("P(n)"), "{e:?}");
    assert!(e.message.contains("n: Nat"), "{e:?}");
    assert_eq!(m.len(), before);
    assert_eq!(m.lookup("missing_one"), None);

    let src = "theorem missing_two(a, b: Nat): R(a, b) { apply(need_two, a) }";
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(need_two, a)", "{e:?}");
    assert!(e.message.contains("2 unsolved subgoals"), "{e:?}");
    assert!(e.message.contains("P(a)"), "{e:?}");
    assert!(e.message.contains("Q(b)"), "{e:?}");
    assert_eq!(m.len(), before);

    let src = "theorem missing_sym(x, y: Nat): y == x { apply(eq_sym) }";
    let e = m.extend_with(&parse_file(src), |_| panic!("published incomplete apply")).unwrap_err();
    assert_eq!(&src[e.span], "apply(eq_sym)", "{e:?}");
    assert!(e.message.contains("unsolved subgoal"), "{e:?}");
    assert!(e.message.contains("x == y"), "{e:?}");
    assert_eq!(m.len(), before);

    // Partial application: `b` is unified from goal `R(a, b)`, leaving only `P(a)`.
    let src = "theorem missing_after_unify(a, b: Nat): R(a, b) { apply(mk_r_one, a) }";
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
        theorem local_defer(defer: Nat -> Nat, x: Nat): Nat { defer(x) }
        theorem local_apply(apply: Nat -> Nat, x: Nat): Nat { apply(x) }
    ";
    let mut m = elaborate(src).unwrap();
    let e = m.extend(&parse_file("theorem bad_infer_defer: Nat { { let h = defer(); 0 } }")).unwrap_err();
    assert!(e.message.contains("requires an expected type"), "{e:?}");
    let e = m.extend(&parse_file("axiom f: Nat -> Nat; theorem bad_infer_apply: Nat { { let h = apply(f); 0 } }")).unwrap_err();
    assert!(e.message.contains("requires an expected type"), "{e:?}");

    // Global definitions named `defer` and `apply` also win over tactic fallback.
    let global_src = "
        fn defer(x: Nat) -> Nat { x }
        fn apply(x: Nat) -> Nat { x }
        theorem call_global_defer: Nat { defer(0) }
        theorem call_global_apply: Nat { apply(0) }
    ";
    m.extend(&parse_file(global_src)).unwrap();
}

#[test]
fn apply_composes_with_inline_omega() {
    let src = "
        theorem seed(n: Nat): n < n + 1 { omega() }
        axiom use_lt: (a: Nat) -> (b: Nat) -> a < b -> a <= b;
        theorem bound(n: Nat): n <= n + 1 { apply(use_lt, n, n + 1, omega()) }
    ";
    let mut decls = vec![];
    let mut m = Module::default();
    m.extend_with(&parse_file(src), |d| decls.push(d)).unwrap();
    let bytes = wire::encode(&terms(&m, decls)).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
}

/// Tactics work on a copy of what was checked, in a kernel that shares nothing.
/// A type that takes too long to check there again must not stop later proofs.
/// `Machine::Step` of the x86 model is one.
#[test]
fn a_type_too_large_for_the_copy_stops_no_tactic() {
    let twice = (0..14).map(|i| format!("let x{} = Tree::join(x{i}, x{i}); ", i + 1)).collect::<String>();
    let big = (0..12).map(|i| format!("big{i}(x0: Tree, h: {{ {twice}x14 == x14 }}), ")).collect::<String>();
    elaborate(&format!("
        inductive Tree {{ leaf(n: Nat), join(l, r: Tree) }}
        inductive Big {{ {big}small }}
        theorem after(a, b: Nat, h: a < b): a < b + 1 {{ by omega }}
        theorem names(x: Big, a: Nat, h: x == Big::small → a < 1, e: x == Big::small): a == 0 {{ have small: a < 1 = h(e); by omega }}
    ")).unwrap();
}
