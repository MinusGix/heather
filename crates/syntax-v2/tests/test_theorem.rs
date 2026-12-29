use heather_syntax_v2::{Item, format_ast, format_source, parse_file};

#[test]
fn parses_and_round_trips_test_theorem() {
    let src = "\
fn f(n: Nat) → Nat { n }

test theorem simple: f(0) = 0 { Refl() }

namespace N {
    test theorem test(x: Nat): f(x) = x { Refl() }
}

section(x: Nat) {
    test theorem in_section: f(x) = x { Refl() }
}

test theorem measured(n: Nat): f(n) = n decreases n { Refl() }
";
    let mut ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    assert!(ast.unread().is_empty(), "{:?}", ast.unread());
    assert!(!ast.is_test(ast.roots[0]));
    assert!(ast.is_test(ast.roots[1]));
    assert_eq!(ast.modifier(ast.roots[1]), Some("test"));

    let formatted = format_source(src).unwrap();
    assert!(formatted.contains("test theorem simple"), "{formatted}");
    assert!(formatted.contains("test theorem test(x: Nat)"), "{formatted}");
    assert!(formatted.contains("test theorem in_section"), "{formatted}");
    assert!(formatted.contains("test theorem measured(n: Nat)"), "{formatted}");
    assert_eq!(format_source(&formatted).unwrap(), formatted);

    let printed = format_ast(&ast);
    assert!(printed.contains("test theorem simple"), "{printed}");
    let reparsed = parse_file(&printed);
    assert!(reparsed.errors.is_empty(), "{:?}", reparsed.errors);
    assert_eq!(format_ast(&reparsed), printed);

    // Splicing sections keeps `test` modifier and splices section parameters.
    ast.splice_sections();
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    assert!(ast.unread().is_empty(), "{:?}", ast.unread());
    let in_section = ast.roots[3];
    assert!(ast.is_test(in_section));
    let Item::Theorem(h, ..) = &ast[in_section].kind.item else { panic!("expected theorem") };
    assert_eq!(h.params.len(), 1);
    assert_eq!(ast[h.params[0].kind.name.kind], "x");
}

#[test]
fn test_modifier_rejects_invalid_forms() {
    for bad in [
        "test inst theorem t: Nat { 0 }",
        "test fn f -> Nat { 0 }",
        "test def x: Nat = 0;",
        "test axiom a: Nat;",
        "test struct S { x: Nat }",
        "test inductive E { A }",
        "export test theorem t: Nat { 0 }",
        "priv test theorem t: Nat { 0 }",
        "test priv theorem t: Nat { 0 }",
        "spec inst fn f() -> Nat { 0 }",
        "interface inst fn f() -> Nat { 0 }",
        "rule inst theorem t: Nat { 0 }",
    ] {
        let ast = parse_file(bad);
        assert!(!ast.errors.is_empty(), "expected parse error for `{bad}`");
    }
}

#[test]
fn test_remains_ordinary_identifier() {
    let src = "\
inductive Kind { test, other }
struct Box { test: Nat }
fn test(test: Nat) → Nat { test }
theorem test_ok(b: Box): test(b.test) = b.test { Refl() }
";
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    assert!(ast.unread().is_empty(), "{:?}", ast.unread());
    for &r in &ast.roots {
        assert!(!ast.is_test(r));
    }
    let formatted = format_source(src).unwrap();
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn test_theorem_does_not_collide_with_ctor_or_join_mutual() {
    let src = "\
inductive Color { Red, Blue }
test theorem Red: Color { Color::Red }
";
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let Item::Inductive(_, _, ctors) = &ast[ast.roots[0]].kind.item else { panic!() };
    assert!(!ast.shares_name(ctors[0].kind.name), "test theorem must not mark ctor shared");

    let mut mutual = parse_file("\
test theorem a: Nat { b }
test theorem b: Nat { a }
");
    assert!(mutual.errors.is_empty(), "{:?}", mutual.errors);
    mutual.join_recursions("test theorem a: Nat { b }\ntest theorem b: Nat { a }\n");
    assert_eq!(mutual.roots.len(), 2);
    assert!(mutual.roots.iter().all(|&r| matches!(mutual[r].kind.item, Item::Theorem(..))));
}

#[test]
fn synchronize_only_breaks_on_test_before_theorem() {
    // Broken header mentioning `test` followed by a valid `test theorem`.
    let src = "\
fn broken(x: test) =
test theorem recovered: Nat { 0 }
";
    let ast = parse_file(src);
    assert!(!ast.errors.is_empty());
    assert!(ast.roots.iter().any(|&r| ast.is_test(r)), "expected parser to recover at `test theorem`");
}
