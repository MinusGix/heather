use heather_elab_v2::{Module, elaborate};
use heather_syntax_v2::parse_file;

#[test]
fn exact_natural_spellings() {
    for (literal, decimal) in [
        ("0x7f", "127"), ("0B10_1", "5"), ("0o755", "493"), ("1_000", "1000"),
        ("0XFFFF_FFFF_FFFF_FFFF", "18446744073709551615"),
    ] {
        elaborate(&format!("theorem exact: {literal} = {decimal} {{ Refl() }}")).unwrap();
    }
    elaborate("fn f(n: Nat) -> Nat { match n { 0x0 => 0, Succ(k) => k } }").unwrap();
}

#[test]
fn numeric_patterns_reject_nominal_zero() {
    for literal in ["0", "0x0", "1"] {
        for (ty, arms) in [
            ("Flag", format!("{literal} => 1, Other => 2")),
            ("Boxed", format!("Wrap({literal}) => 1, Wrap(Other) => 2")),
        ] {
            let src = format!(r#"
                inductive Flag {{ Zero, Other }}
                inductive Boxed {{ Wrap(value: Flag) }}
                fn classify(x: {ty}) -> Nat {{ match x {{ {arms} }} }}
            "#);
            let e = elaborate(&src).unwrap_err();
            assert_eq!(&src.as_str()[e.span], literal);
            assert!(e.message.contains("numeric pattern requires Nat"), "{e:?}");
        }
    }
}

#[test]
fn nominal_zero_patterns_still_match() {
    elaborate(r#"
        inductive Flag { Zero, Other }
        fn classify(x: Flag) -> Nat { match x { Zero => 1, Other => 2 } }
        fn qualified(x: Flag) -> Nat { match x { Flag::Zero => 1, Flag::Other => 2 } }
    "#).unwrap();
}

#[test]
fn numeric_patterns_accept_nat_and_alias_fields() {
    elaborate(r#"
        fn local_alias(x: Nat) -> Nat {
            let N: Sort := Nat;
            let n: N := x;
            match n { 0x0 => 1, Succ(k) => k }
        }
    "#).unwrap();
    for ty in ["Nat", "Number"] {
        elaborate(&format!(r#"
            fn Number -> Sort {{ Nat }}
            inductive Boxed {{ Wrap(value: {ty}) }}
            fn classify(n: {ty}) -> Nat {{ match n {{ 0x0 => 1, Succ(k) => k }} }}
            fn nested(x: Boxed) -> Nat {{
                match x {{ Wrap(0x0) => 1, Wrap(Succ(k)) => k }}
            }}
        "#)).unwrap();
    }
}

#[test]
fn bad_naturals_point_to_literal() {
    for (literal, message) in [
        ("0x_1", "invalid"), ("0o8", "invalid"), ("0b102", "invalid"), ("10_", "invalid"),
        ("0x1_0000_0000_0000_0000", "overflow"), ("18446744073709551616", "overflow"),
    ] {
        let src = format!("fn f -> Nat {{ {literal} }}");
        let e = elaborate(&src).unwrap_err();
        assert_eq!(&src.as_str()[e.span], literal);
        assert!(e.message.contains(message), "{e:?}");
    }
}

#[test]
fn defaults_use_checked_prefix_across_files() {
    let mut m = elaborate(r#"
        namespace N {
            fn seed -> Nat { 7 }
            fn pick(x: Nat := seed, y: Nat := Succ(x), z: Nat := y) -> Nat { z }
            fn same<A>(x: A, y: A := x, h: x = x := Refl()) -> A { y }
            fn apply(x: Nat, f: Nat -> Nat := |y| x) -> Nat { f(0) }
        }
    "#).unwrap();
    m.extend(&parse_file(r#"
        theorem scoped(seed: Nat): N::pick() = 8 { Refl() }
        theorem skip: N::pick(y := 4) = 4 { Refl() }
        theorem override: N::pick(0, z := 9) = 9 { Refl() }
        theorem generic(x: Nat): N::same<Nat>(x) = x { Refl() }
        theorem capture(x: Nat): N::apply(x) = x { Refl() }
        fn reference -> Nat -> Nat -> Nat -> Nat { N::pick }
    "#)).unwrap();
}

#[test]
fn defaults_reject_cycles_and_rollback() {
    let mut m = Module::default();
    for value in ["x", "later", "bad()", "()", "_"] {
        let src = format!("fn bad(x: Nat := {value}, later: Nat := 0) -> Nat {{ x }}");
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty());
        assert!(m.extend_with(&ast, |_| panic!("published bad default")).is_err());
        assert_eq!(m.lookup("bad"), None);
        assert_eq!(m.env().len(), 0);
    }
    m.extend(&parse_file("fn bad(x: Nat := 3) -> Nat { x }")).unwrap();
    assert!(m.extend(&parse_file("fn use -> Nat { bad(x := ()) }")).is_err());
    assert_eq!(m.env().len(), 1);
    m.extend(&parse_file("theorem use: bad() = 3 { Refl() }")).unwrap();
}

#[test]
fn inferred_lambdas_and_list_arms() {
    elaborate(r#"
        inductive List<A> { Nil, Cons(x: A, xs: List<A>) }
        fn f(xs: List<Nat>) -> Nat {
            match xs { Nil => 0, Cons(x, _) => x }
        }
        fn ident -> (A: Sort) -> A -> A { |A, x| x }
        fn choose(xs: List<Nat>) -> Nat -> Nat {
            match xs { Nil => |x| x, Cons(x, _) => |y| x }
        }
        fn apply(g: Nat -> Nat -> Nat) -> Nat { g(1, 2) }
        theorem run: apply(|x, y| y) = 2 { Refl() }
    "#).unwrap();
    assert!(elaborate("fn wrong -> Nat -> Nat { |x: Unit| 0 }").is_err());
}

#[test]
fn dependent_constructor_inherits_relation() {
    // Exercise the binary corpus's wellFounded example without explicit
    // constructor parameters or annotations on the child functions.
    let source = include_str!("../../k1-corpus/corpus/binary.hthr");
    let (prefix, _) = source.split_once("fn foldAcc").unwrap();
    let inferred = prefix.replace("@Intro(Lt, ", "Intro(")
        .replace("|j: Nat, p: Void|", "|j, p|")
        .replace("|j: Nat, p: Le(j, k)|", "|j, p|");
    assert_eq!(inferred.matches("|j, p|").count(), 2);
    elaborate(&inferred).unwrap();
}

#[test]
fn generated_heads_resolve_lexically() {
    elaborate(r#"
        namespace M {
            fn Concat(a, b: Nat) -> Nat { a }
            fn Vec(A: Sort, n: Nat) -> Sort { A }
            fn AnonCtor(x: Nat) -> Nat { x }
            fn Same(x, y: Nat) -> Sort { x == y }
            fn Not(P: Sort) -> Sort { P -> Empty }
            namespace Inner {
                fn v -> [Nat; 1] { ⟨3 ++ 4⟩ }
                theorem equal: v ≈ 3 { Refl() }
                fn negate(p: ¬Empty) -> Empty -> Empty { p }
            }
        }
    "#).unwrap();
}

#[test]
fn missing_heads_explain_surface_syntax() {
    for (expr, head, form) in [
        ("0 ++ 1", "Concat", "++"), ("[Nat; 1]", "Vec", "[T; n]"),
        ("⟨0⟩", "AnonCtor", "⟨…⟩"), ("0 ≈ 1", "Same", "≈"), ("¬Empty", "Not", "¬"),
    ] {
        let src = format!("fn f -> Nat {{ {expr} }}");
        let e = elaborate(&src).unwrap_err();
        assert!(e.message.contains(head) && e.message.contains(form), "{e:?}");
        assert!(expr.contains(&src.as_str()[e.span]));
    }
}

#[test]
fn defaults_in_families_and_recursive_calls() {
    elaborate(r#"
        struct Box(A: Sort := Nat) { value: A }
        fn boxed -> Box() { MkBox(7) }
        fn descend(n: Nat, v: Nat := n) -> Nat {
            match n { Zero => v, Succ(k) => descend(n := k) }
        }
        theorem computed: descend(2, 9) = 0 { Refl() }
        axiom get(n: Nat := 1): Nat;
        theorem axiom_default: get() = get(1) { Refl() }
    "#).unwrap();
}

#[test]
fn default_omega_installation_is_atomic() {
    let mut m = elaborate("fn keep -> Nat { 0 }").unwrap();
    let bad = parse_file("fn failed(h: 2 < 1 := by omega) -> Nat { 0 }");
    assert!(bad.errors.is_empty());
    let e = m.extend_with(&bad, |_| panic!("published failed prefix")).unwrap_err();
    assert!(e.message.contains("omega"), "{e:?}");
    assert_eq!(m.env().len(), 1);
    assert_eq!(m.lookup("failed"), None);
    m.extend(&parse_file("fn failed(h: 1 < 2 := by omega) -> Nat { keep }")).unwrap();
    m.extend(&parse_file("theorem ok: failed() = 0 { Refl() }")).unwrap();
}

#[test]
fn legacy_type_respects_shadowing() {
    elaborate("
        fn id_type(A: Type) -> Sort { A }
        fn local(Type: Nat) -> Nat { Type }
        fn Type() -> Nat { 1 }
        theorem global: Type == 1 { Refl() }
    ").unwrap();
}

#[test]
fn legacy_j_proof_first() {
    elaborate("
        theorem transport(x, y: Nat, p: x = y): x = y {
            j(p, λ z q => x = z, Refl())
        }
        fn j(x: Nat) -> Nat { x }
        theorem shadow: j(1) = 1 { Refl() }
    ").unwrap();
    assert!(elaborate("theorem bad: 0 = 0 { j(0, λ z q => z = z, Refl()) }")
        .unwrap_err().message.contains("expected Id proof"));
}

#[test]
fn location_named_fields() {
    elaborate("
        struct Location<S, A> { read: S → A, write: S → A → S }
        fn compose_location<S, A, B>(outer: Location<S, A>, inner: Location<A, B>) →
            Location<S, B>
        {
            Location<S, B>(
                read := |state: S| inner.read(outer.read(state)),
                write := |state: S| |value: B|
                    outer.write(state, inner.write(outer.read(state), value)),
            )
        }
    ").unwrap();
}

#[test]
fn option_result_methods() {
    elaborate("
        inductive Option<A> { None, Some(v: A) }
        inductive Result<A, E> { Ok(value: A), Err(error: E) }
        namespace Option {
            fn ok_or<A, E>(o: Option<A>, e: E) → Result<A, E> {
                match o { None => Err(e), Some(v) => Ok(v) }
            }
            theorem ok_or_some<A, E>(v: A, e: E): Some(v).ok_or(e) = Ok<A, E>(v) { Refl() }
        }
    ").unwrap();
}

#[test]
fn receiver_lookup_uses_declaring_namespace_and_prefers_fields() {
    elaborate("
        namespace N {
            struct Box { get: Nat → Nat }
            namespace Box {
                fn get(b: Box, n: Nat) -> Nat { 0 }
                fn read(b: Box, n: Nat := 1) -> Nat { b.get(n) }
            }
        }
        theorem read: N::MkBox(|n| n).read() = 1 { Refl() }
        theorem named: N::MkBox(|n| n).read(n := 2) = 2 { Refl() }
    ").unwrap();
    let src = "struct Row { x: Nat } fn bad(r: Row) -> Nat { r.missing() }";
    let e = elaborate(src).unwrap_err();
    assert_eq!(&src[e.span],"missing");
    assert!(e.message.contains("Row::missing"),"{e:?}");
}

#[test]
fn named_constructor_fields() {
    elaborate("
        inductive Data<A> { Build(left: A, right: Nat) }
        struct Row<A> { value: A, proof: value = value }
        fn data() -> Data<Nat> { Build(right := 2, left := 1) }
        fn row() -> Row<Nat> { MkRow(proof := Refl(), value := 2) }
        fn legacy() -> Row<Nat> { Row(proof := Refl(), value := 2) }
    ").unwrap();
    for (args,msg) in [("x := 1, x := 2","duplicate"), ("x := 1, y := 2","unknown")] {
        let src = format!("struct R {{ x: Nat }} fn bad() -> R {{ R({args}) }}");
        assert!(elaborate(&src).unwrap_err().message.contains(msg));
    }
}
