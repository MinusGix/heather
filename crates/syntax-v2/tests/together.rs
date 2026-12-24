//! Which neighbours are defined together.
use heather_syntax_v2::{Item, parse_file};

/// The members of each group, in the order of the source.
fn groups(source: &str) -> Vec<String> {
    let mut ast = parse_file(source);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    ast.join_recursions(source);
    ast.decls.iter().filter_map(|d| {
        let Item::Mutual(ids) = &d.kind.item else { return None };
        Some(ids.iter().map(|&id| {
            let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &ast[id].kind.item else { panic!("a type in a group") };
            ast[h.name.kind]
        }).collect::<Vec<_>>().join(" "))
    }).collect()
}

#[test]
fn neighbours_that_call_each_other_are_a_group() {
    for (source, expected) in [
        ("fn a() → T { b() } fn b() → T { a() }", &["a b"][..]),
        ("fn a() → T { b() } fn b() → T { c() } fn c() → T { a() }", &["a b c"]),
        ("fn a() → T { b() } fn b() → T { a() } fn c() → T { d() } fn d() → T { c() }", &["a b", "c d"]),
        ("theorem a: P { b } theorem b: P { a }", &["a b"]),
        // Only one direction is no circle.
        ("fn a() → T { x() } fn b() → T { a() }", &[]),
        ("fn a() → T { b() } fn b() → T { x() }", &[]),
        // Something else between them, or of another kind.
        ("fn a() → T { b() } def x: T = y; fn b() → T { a() }", &[]),
        ("fn a() → T { b() } theorem b: P { a() }", &[]),
        // `c` is between two that need each other, and has nothing to do with them.
        ("fn a() → T { b() } fn c() → T { x() } fn b() → T { a() }", &[]),
        // The names that a declaration binds itself.
        ("fn a(b: S) → T { b() } fn b() → T { a() }", &[]),
        ("fn a() → T { let b := x; b() } fn b() → T { a() }", &[]),
        ("fn a() → T { λ b => b } fn b() → T { a() }", &[]),
        // Names with a namespace.
        ("fn A::f() → T { B::f() } fn B::f() → T { A::f() }", &["f f"]),
        ("fn A::f() → T { g() } fn A::g() → T { f() }", &["f g"]),
        ("fn A::f() → T { C::g() } fn B::g() → T { A::f() }", &[]),
        ("namespace N { fn a() → T { b() } fn b() → T { N::a() } }", &["a b"]),
        // A call with a dot counts for what stands above.
        ("fn A::f(x: A) → T { B::g(y) } fn B::g(y: B) → T { y.f() }", &["f g"]),
        ("fn A::f(x: A) → T { x.g() } fn B::g(y: B) → T { y.f() }", &[]),
    ] {
        assert_eq!(groups(source), expected, "{source}");
    }
}
