#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;
use heather_k1::{Decl, wire};

#[test]
fn calls_and_replay() {
    let mut m = Module::default();
    let ast = parse_file("
        inductive Color { Red, Blue }
        generate decidable_eq(Color);
        theorem choose(x: Color, y: Color): Nat =
            Color::decidable_eq(x, y, Nat, |p: x == y| 1, |q: (x == y) -> Empty| 0);
        struct Point { x: Nat, y: Nat }
        generate ext(Point);
        theorem same(a: Point, b: Point, p: a.x == b.x, q: a.y == b.y): a == b =
            Point::ext(a, b, p, q);
        generate decidable_eq(Point);
        inductive N { Z, S(n: N) }
        generate decidable_eq(N);
        inductive List.[u](implicit A: Sort(u)): Sort(u) { Nil, Cons(x: A, xs: List(A)) }
        generate decidable_eq(List);
        inductive Option(A: Sort) { None, Some(x: A) }
        generate decidable_eq(Option);
    ");
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    assert_eq!(m.lookup("Color::decidable_eq"), Some(4));
    let ds = m.reference_batch(0, &batch).unwrap();
    let Decl::IndBlock(block) = &ds[0] else { panic!("expected Color") };
    let hash = heather_k1_derive::target_type_hash(block).unwrap();
    assert_eq!(&m.registry_delta().entries[0].payload_hash[..8], &hash.to_le_bytes());
    assert!(!ds.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let env = wire::replay(&wire::encode(&ds).unwrap(), Default::default()).unwrap();
    assert_eq!(env.len(), m.len());
    assert_eq!(m.registry_delta().entries.len(), 6);
}

#[test]
fn atomic_rejection() {
    let mut m = Module::default();
    m.extend(&parse_file("struct F { f: Nat -> Nat } inductive E { A, B }")).unwrap();
    let start = m.len();
    for src in ["generate decidable_eq(F);", "generate ext(F);", "generate ext(E);",
        "generate unknown(E);", "generate ext(E, F);", "generate ext(Missing);"] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty());
        let err = m.extend_with(&ast, |_| panic!("unexpected publication")).unwrap_err();
        if src.contains("(F)") { assert!(err.message.contains("FunctionField")); }
        assert_eq!(m.len(), start);
        assert!(m.registry_delta().is_empty());
        assert!(m.lookup("F::decidable_eq").is_none());
    }
    let ast = parse_file("generate decidable_eq(E);");
    m.extend(&ast).unwrap();
    assert!(m.extend(&ast).is_err());
    assert_eq!(m.len(), start + 1);
    assert_eq!(m.registry_delta().entries.len(), 1);
}

#[test]
fn lazy_prefix_across_requests() {
    let mut m = Module::default();
    let mut batch = vec![];
    for src in [
        "inductive C { A, B } generate decidable_eq(C);",
        "fn N -> Sort { Nat } struct P { x: N } generate ext(P);",
        "struct Q { y: C } generate decidable_eq(Q); generate decidable_eq(P);",
    ] {
        m.extend_with(&parse_file(src), |d| batch.push(d)).unwrap();
    }
    let ds = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&ds).unwrap();
    assert_eq!(wire::replay(&bytes, Default::default()).unwrap().len(), m.len());
    assert_eq!(m.registry_delta().entries.len(), 4);
}
