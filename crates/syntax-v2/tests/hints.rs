use heather_syntax_v2::{Kind, Span, parse_decl, parse_file};

#[test]
fn legacy_boundaries_and_recovery() {
    use Kind::*;
    const NEXT: &str = "pub fn after() -> Nat { 0 }";
    for (bad, token, found, hint) in [
        ("fn List::<A>(x: A) -> A { x }", "<", Lt, "identifier"),
        ("fn f<A(x: A) -> A { x }", "(", LParen, "generic parameter"),
        ("fn f({x: Nat) -> Nat { x }", ")", RParen, "}"),
        ("fn f(a, b) -> Nat { a }", ")", RParen, "shared parameter"),
        ("fn f -> (x: Nat) { g }", "{", LBrace, "after dependent binder"),
        ("fn f(g, h: T := known) -> T { h }", ":=", Define, "single explicit declaration parameter"),
        ("record BitVec(n: Nat) { bits: }", "}", RBrace, "expression"),
        ("struct Point { x = Nat }", "=", Assign, ":"),
        ("theorem t: T { calc { x ] }", "]", RBracket, "a proof after this step of `calc`"),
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
        "fn f<A>(x: A) -> A { x }",
        "fn f(α: List<Nat>) -> List<Nat> { α }",
        "fn f({a, b: Nat}, x, y: Nat) -> Nat { a }",
        "theorem t(x: Nat): x = x { have h: x = x := Refl(); h }",
        "theorem t(p: T): T { have h := p; h }",
        "theorem t(x: Nat): (x = x) { Refl() }",
        "namespace M { theorem t: T { by omega } }",
        "fn record(implicit A: Sort, x: A) -> List(A) { List::singleton(x) }",
        "theorem t(x: Nat): x == x { Refl(x) }",
        "theorem t: T { let have: T = calc(); have }",
        "axiom f: Pi(λ (x: Nat) => P(x));",
        "axiom p: a<b>c;",
        "axiom a: (x + y: T);",
        "fn f -> a < b > { c } { d }",
    ] {
        parse_decl(src).unwrap();
    }
    for (src, expected) in [
        ("theorem t: T = p;", "`{ proof }` for a theorem body (legacy `= proof;` / `:= proof;` syntax was removed)"),
        ("axiom a: x >;", "expression"),
        ("fn f -> T { other { x } }", "; or }"),
        ("axiom a: (x + y: T: U);", ")"),
    ] {
        assert_eq!(parse_decl(src).unwrap_err().expected, expected);
    }
}

#[test]
fn namespace_recovery() {
    let src = "namespace M { axiom a: T; fn bad<> axiom b: T; } axiom c: T;";
    let a = parse_file(src);
    assert_eq!(a.errors, [parse_decl(src).unwrap_err()]);
    assert_eq!(a.roots.len(), 2);
    let heather_syntax_v2::Item::Namespace(_, members) = &a[a.roots[0]].kind.item else { panic!() };
    assert_eq!(members.len(), 2);
}
