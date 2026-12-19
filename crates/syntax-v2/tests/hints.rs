use heather_syntax_v2::{Kind, Span, parse_decl, parse_file};

#[test]
fn legacy_boundaries_and_recovery() {
    use Kind::*;
    const NEXT: &str = "pub fn after() -> Nat { 0 }";
    for (bad, token, found, hint) in [
        ("fn List::foo<A>(x: A) -> A { x }", "::", Scope, "plain declaration name"),
        ("fn f<A>(x: A) -> A { x }", "<", Lt, "implicit A: Sort"),
        ("fn f(α: List<Nat>) -> Nat { 0 }", "<", Lt, "List(Nat)"),
        ("fn f -> List<Nat> { xs }", "<", Lt, "List(Nat)"),
        ("axiom a: M::List < // type\n Nat >;", "<", Lt, "List(Nat)"),
        ("theorem t(x: Nat): x = x { refl }", "=", Assign, "`==` for identity"),
        ("fn f -> (x: Nat) -> P(x) { g }", ":", Colon, "Pi(|x: Nat| ...)"),
        ("fn f(a, b: Nat) -> Nat { a }", ",", Comma, "a: Nat, b: Nat"),
        ("fn f({x: Nat}) -> Nat { x }", "{", LBrace, "implicit x: Nat"),
        ("record BitVec(n: Nat) { bits: [Bool; n] }", "record", Ident, "single-constructor"),
        ("struct Point { x: Nat }", "struct", Struct, "inductive"),
        ("theorem t: T { have h: T = p; h }", "have", Ident, "typed `let`"),
        ("theorem t: T { calc { x } }", "calc", Ident, "by { ... }"),
    ] {
        let err = parse_decl(bad).unwrap_err();
        let start = bad.find(token).unwrap() as u32;
        let end = start + token.len() as u32;
        assert_eq!(err.span, Span { start, end }, "{bad}");
        assert_eq!(err.found, found, "{bad}");
        assert!(err.expected.contains(hint), "{bad}: {err:?}");

        let src = format!("{bad}\n{NEXT}");
        let ast = parse_file(&src);
        assert_eq!(ast.errors, [err], "{bad}");
        assert_eq!(ast.roots.len(), 1, "{bad}");
        assert_eq!(&src.as_str()[ast[ast.roots[0]].span], NEXT);
    }
}

#[test]
fn hints_leave_legal_prefixes_and_unrelated_errors_alone() {
    for src in [
        "fn record(implicit A: Sort, x: A) -> List(A) { List::singleton(x) }",
        "theorem t(x: Nat): x == x = Refl(x);",
        "theorem t: T { let have: T = calc(); have }",
        "axiom f: Pi(|x: Nat| P(x));",
        "axiom p: a<b>c;",
        "fn f -> a<b> { c } { d }",
    ] {
        parse_decl(src).unwrap();
    }
    for (src, expected) in [
        ("theorem t: T = p", ";"),
        ("axiom a: x >;", "expression"),
        ("fn f -> T { other { x } }", "; or }"),
        ("axiom a: (x + y: T);", ")"),
    ] {
        assert_eq!(parse_decl(src).unwrap_err().expected, expected);
    }
}
