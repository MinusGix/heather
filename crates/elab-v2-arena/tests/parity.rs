#![forbid(unsafe_code)]
use heather_elab_v2_arena::{Checked, Module};
use heather_syntax_v2::parse_file;

fn check(src: &str) -> Module {
    let mut m = Module::default();
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    if let Err(e) = m.extend_with(&ast, drop) {
        panic!("{} at `{}` after {} slots", e.message, &src[e.span], m.len());
    }
    m
}

#[test]
fn polymorphic_terms_agree_with_reference() {
    let src = "
        fn id.[u](implicit A: Sort(u), x: A) -> A { x }
        fn higher.[u,v](A: Sort(u), B: Sort(v)) -> Sort(max(u,v)) { A -> B }
        fn wrap.[v](A: Sort(v), x: A) -> A { @id.[v](A, x) }
        theorem low: id(3) == 3 { Refl() }
        theorem high: id(Nat) == @id.[1](Sort, Nat) { Refl() }
        fn lift.[u](A: Sort(u)) -> Sort(u) { @id.[u+1](Sort(u), A) }
        axiom unused.[u]: Nat;
        axiom plain: Nat;
        fn generic<A>(x: A) -> A { x }
        theorem inferred: generic(Nat) == Nat { Refl() }
    ";
    let ast = parse_file(src);
    let mut m = Module::default();
    let mut decls = vec![];
    m.extend_with(&ast, |d| decls.push(d)).unwrap();
    let actual: Vec<_> = decls.into_iter().map(|d| {
        let Checked::Term(t) = d else { panic!() };
        m.reference(t)
    }).collect();
    // Reference declarations captured at 8b2f1bfb7 before retirement.
    use heather_k1::wire;
    let expected = wire::decode(include_bytes!("parity.k1")).unwrap();
    assert_eq!(actual, expected);
    let bytes = wire::encode(&actual).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), m.len());
}

#[test]
fn dependent_pairs_and_strict_primitives() {
    check("
        fn fst.[u](A: Sort(u), p: Sigma(λ (x: A) => x == x)) -> A { p.fst }
        fn pack(n: Nat) -> Sigma(λ (x: Nat) => x == x) { (n, Refl()) }
        theorem proj(n: Nat): fst(Nat, pack(n)) == n { Refl() }
        theorem snd(n: Nat): pack(n).snd == Refl(n) { Refl() }
        fn strict.[u](A: Sort(u), x: A) -> SEq(A, x, x) { SRefl() }
        fn absurd.[u](p: SEmpty.[u]) -> Nat { ElimSEmpty(λ e => Nat, p) }
        fn unit.[u] -> Unit.[u] { Triv.[u] }
        fn empty.[u](p: Empty.[u]) -> Nat { ElimEmpty(λ e => Nat, p) }
    ");
}

#[test]
fn polymorphic_families_and_observations() {
    check("
        inductive List.[u](implicit A: Sort(u)): Sort(u) { Nil, Cons(x: A, xs: List.[u](A)) }
        fn first.[u](A: Sort(u), d: A, xs: List(A)) -> A {
            match xs { Nil => d, Cons(x, _) => x }
        }
        theorem high: first(Sort, Nat, Cons(Unit, Nil)) == Unit { Refl() }
        theorem low: first(Nat, 2, Nil) == 2 { Refl() }
        struct Box.[u](A: Sort(u)): Sort(u) { value: A }
        fn unbox.[u](A: Sort(u), b: Box(A)) -> A { b.value }
        theorem box: unbox(Sort, Box::mk(Nat)) == Nat { Refl() }
        coinductive Stream.[u](A: Sort(u)): Sort(u) { head: A, tail: Stream(A) }
        fn repeat.[u](A: Sort(u), x: A) -> Stream(A) {
            corec Stream x { head => λ (s: A) => s, tail => λ (s: A) => s }
        }
        theorem observe: repeat(Sort, Nat).tail.head == Nat { Refl() }
        theorem small: repeat(Nat, 3).head == 3 { Refl() }
    ");
}

#[test]
fn exact_byte_spans_and_recovery() {
    let mut m = Module::default();
    for (source, bad) in [
        ("// λ\nfn bad -> Nat { Succ(Unit) }", "Unit"),
        ("fn α -> Nat { missing(1) }", "missing"),
        ("axiom bad: Sort(?u);", "?u"),
        ("axiom bad.[u]: Sort(v);", "v"),
        ("fn bad.[u](A: Sort(u)) -> Sort { A }", "A"),
        ("axiom bad: Unit.[0,1];", "Unit.[0,1]"),
    ] {
        let e = m.extend_with(&parse_file(source), drop).unwrap_err();
        assert!(!e.is_resource_error());
        assert_eq!(&source[e.span], bad);
        assert!(m.is_empty());
    }
    let broken = parse_file("axiom bad: ;");
    assert_eq!(m.extend_with(&broken, drop).unwrap_err().span, broken.errors[0].span);
    m.extend_with(&parse_file("axiom bad: Nat;"), drop).unwrap();
}

#[test]
fn resource_errors_keep_the_failing_expression() {
    let src = format!("fn α -> Nat {{ {}0{} }}", "Succ(".repeat(100), ")".repeat(100));
    let ast = parse_file(&src);
    assert!(ast.errors.is_empty());
    let e = Module::default().extend_with(&ast, drop).unwrap_err();
    assert!(e.is_resource_error(), "{e:?}");
    assert!(src.as_str()[e.span].starts_with("Succ("));
}

#[test]
fn failed_instantiation_preserves_the_polymorphic_prefix() {
    let mut m = check("fn ident.[u](implicit A: Sort(u), x: A) -> A { x }");
    for src in [
        "fn bad -> Nat { @ident.[1](Nat, 1) }",
        "fn bad -> Nat { @ident.[0, 1](Nat, 1) }",
        "fn bad.[u,u] -> Nat { 0 }",
        "fn bad.[u,v](A: Sort(u)) -> Sort(v) { A }",
        "fn bad.[u](A: Sort(u)) -> Nat { @ident.[u](Nat, 1) }",
    ] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty());
        let e = m.extend_with(&ast, |_| panic!()).unwrap_err();
        assert!(!e.is_resource_error());
        assert_eq!(m.len(), 1);
    }
    m.extend_with(&parse_file("fn good -> Sort { ident(Nat) }"), drop).unwrap();
}
