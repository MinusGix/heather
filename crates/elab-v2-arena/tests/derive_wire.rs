#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;
use heather_k1::{Decl, wire};

/// What `generate decidable_eq` needs from the library, as short as possible.
const EQUALITY: &str = "
    inductive Bool { False, True }
    fn Bool::and(a, b: Bool) -> Bool { match a { False => False, True => b } }
    class DecEq(A: Sort(0)) { eq_bit: A -> A -> Bool, eq_cases: (x: A, y: A) -> (R: Bool -> Sort(0)) -> (x == y -> R(True)) -> ((x == y -> Empty) -> R(False)) -> R(eq_bit(x, y)) }
    fn DecEq::of(implicit A: Sort(0), test: A -> A -> Bool, cases: (x: A, y: A) -> (R: Bool -> Sort(0)) -> (x == y -> R(True)) -> ((x == y -> Empty) -> R(False)) -> R(test(x, y))) -> DecEq(A) { DecEq::mk(test, cases) }
    fn DecEq::cases(implicit A: Sort(0), inst d: DecEq(A), x: A, y: A, R: Bool -> Sort(0), yes: x == y -> R(True), no: (x == y -> Empty) -> R(False)) -> R(d.eq_bit(x, y)) { d.eq_cases(x, y, R, yes, no) }
    fn bit(implicit A: Sort(0), inst d: DecEq(A), x: A, y: A) -> Bool { d.eq_bit(x, y) }
    fn number(implicit A: Sort(0), inst d: DecEq(A), x: A, y: A) -> Nat { DecEq::cases(x, y, λ (t: Bool) => Nat, λ (p: x == y) => 1, λ (q: (x == y) -> Empty) => 0) }
";

#[test]
fn calls_and_replay() {
    let mut m = Module::default();
    let source = format!("{EQUALITY}
        inductive Color {{ Red, Blue }}
        generate decidable_eq(Color);
        theorem differs: bit(Red, Blue) == False {{ Refl() }}
        theorem in_numbers: number(Red, Blue) == 0 {{ Refl() }}
        struct Point {{ x: Nat, y: Nat }}
        generate ext(Point);
        theorem same(a: Point, b: Point, p: a.x == b.x, q: a.y == b.y): a == b {{ Point::ext(a, b, p, q) }}
        struct Pixel {{ color: Color, under: Color }}
        generate decidable_eq(Pixel);
        inductive N {{ Z, S(n: N) }}
        generate decidable_eq(N);
        inductive List.[u](implicit A: Sort(u)): Sort(u) {{ Nil, Cons(x: A, xs: List(A)) }}
        generate decidable_eq(List);
        inductive Option(A: Sort) {{ None, Some(x: A) }}
        generate decidable_eq(Option);
        struct Drawing {{ lines: List(Pixel), size: N }}
        generate decidable_eq(Drawing);
        theorem lines: bit(Drawing::mk(Cons(Pixel::mk(Red, Red), Nil), S(Z)), Drawing::mk(Cons(Pixel::mk(Red, Blue), Nil), S(Z))) == False {{ Refl() }}
        theorem twice: bit(Drawing::mk(Nil, S(Z)), Drawing::mk(Nil, S(Z))) == True {{ Refl() }}
    ");
    let ast = parse_file(&source);
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    assert!(m.lookup("Color::decidable_eq").is_some());
    let ds = m.reference_batch(0, &batch).unwrap();
    let block = ds.iter().filter_map(|d| if let Decl::IndBlock(b) = d { Some(b) } else { None }).nth(2).expect("Color");
    let hash = heather_k1_derive::target_type_hash(block).unwrap();
    assert_eq!(&m.registry_delta().entries[0].payload_hash[..8], &hash.to_le_bytes());
    assert!(!ds.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let env = wire::replay(&wire::encode(&ds).unwrap(), Default::default()).unwrap();
    assert_eq!(env.len(), m.len());
    assert_eq!(m.registry_delta().entries.len(), 7);
}

#[test]
fn atomic_rejection() {
    let mut m = Module::default();
    let missing = m.extend(&parse_file("inductive T { A } generate decidable_eq(T);")).unwrap_err();
    assert!(missing.message.contains("this needs `DecEq` from `std::core::bool`"), "{}", missing.message);
    let mut m = Module::default();
    m.extend(&parse_file(&format!("{EQUALITY} struct F {{ f: Nat -> Nat }} inductive E {{ A, B }} struct G {{ e: E, f: F }}"))).unwrap();
    let old = m.registry_delta().instances.len();
    let start = m.len();
    for src in ["generate decidable_eq(F);", "generate ext(F);", "generate ext(E);",
        "generate unknown(E);", "generate ext(E, F);", "generate ext(Missing);", "generate decidable_eq(G);"] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty());
        let err = m.extend_with(&ast, |_| panic!("unexpected publication")).unwrap_err();
        if src.contains("(F)") { assert!(err.message.contains("can't be generated for this type: the field `f` of `F` is a function"), "{}", err.message); }
        if src.contains("(G)") { assert_eq!(err.message, "the field `e` of `G` can't be compared: there is no instance of `DecEq<E>`"); }
        assert_eq!(m.len(), start);
        assert!(m.registry_delta().entries.is_empty() && m.registry_delta().instances.len() == old);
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
        EQUALITY,
        "inductive C { A, B } generate decidable_eq(C);",
        "fn N -> Sort { C } struct P { x: N } generate ext(P);",
        "struct Q { y: C } generate decidable_eq(Q); generate decidable_eq(P);",
    ] {
        m.extend_with(&parse_file(src), |d| batch.push(d)).unwrap();
    }
    let ds = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&ds).unwrap();
    assert_eq!(wire::replay(&bytes, Default::default()).unwrap().len(), m.len());
    assert_eq!(m.registry_delta().entries.len(), 4);
}
