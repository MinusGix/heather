#![forbid(unsafe_code)]
use heather_syntax_v2::{format_ast, parse_decl};

#[test]
fn binding_and_pattern_round_trips() {
    for src in [
        "fn f -> M { let x <- a; let y ← b; pure(x + y) }",
        "fn f -> M { match <- get() { Some(x) => pure(x), _ => none } }",
        "fn f -> T { if let Some(v) = o { v } else { d } }",
        "fn f -> T { a < -b }",
        // As after `if`, a statement needs no `else`.
        "fn f -> T { var x = a; if let Some(v) = o { x = v; } x }",
    ] {
        let printed = format_ast(&parse_decl(src).unwrap());
        assert_eq!(printed, format_ast(&parse_decl(&printed).unwrap()));
        assert!(!printed.contains("#match"));
    }
    for bad in ["let x < -a; x", "match < -a { _ => x }"] {
        assert!(parse_decl(&format!("fn f -> T {{ {bad} }}")).is_err());
    }
}

/// The `=` in the braces of `with` isn't the one before a proof, in a `have` as in a `theorem`.
#[test]
fn an_update_can_stand_in_a_claim() {
    let claim = "v = v with { rip = f(v) }";
    for src in [format!("theorem t(v: V): {claim} {{ p }}"), format!("theorem t(v: V): P {{ have h: {claim} := p; h }}"), "theorem t(v: V): P { have h: v == v with { rip = f(v) } = p; h }".to_owned()] {
        let printed = format_ast(&parse_decl(&src).unwrap_or_else(|e| panic!("{src}: {e:?}")));
        assert!(printed.contains("v == RecordUpdate(v, rip = f(v))"), "{printed}");
    }
}

/// Statements can lead up to what a theorem says. They mean the same as a block.
#[test]
fn a_claim_can_follow_statements() {
    use heather_syntax_v2::{format_source, parse_file};
    let plain = "theorem t(a: App): let mut b = a; bump(&mut b.log); let r = b; r == b { Refl() }\n";
    let braced = "theorem t(a: App): { let mut b = a; bump(&mut b.log); let r = b; r == b } { Refl() }\n";
    let printed = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        format_ast(&ast)
    };
    assert_eq!(printed(plain), printed(braced));
    assert_eq!(printed(&printed(plain)), printed(plain));
    assert!(printed(plain).contains("): var b := a; bump(&mut b.log); let r := b; r == b {"), "{}", printed(plain));
    assert_eq!(format_source(plain).unwrap(), plain);
    // `=` starts a proof here, so an assignment needs the braces.
    let assigns = "theorem t(n: Nat): { n = Succ(n); n == n } { Refl() }";
    assert_eq!(printed(&printed(assigns)), printed(assigns));
    for (src, reason) in [
        ("theorem t(n: Nat): bump(&mut n);", "a proof in place of `;`, or a claim after it"),
        ("theorem t(n: Nat): n == n; theorem u: 0 == 0 { Refl() }", "a proof in place of `;`, or a claim after it"),
    ] {
        let ast = parse_file(src);
        assert!(ast.errors[0].expected.contains(reason), "{src}: {:?}", ast.errors);
    }
}

/// `<` right after a name starts type arguments, if no operand follows the `>`.
#[test]
fn a_value_with_a_type_argument_can_be_subtracted_from() {
    use heather_syntax_v2::parse_file;
    let printed = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        format_ast(&ast)
    };
    let text = printed("theorem t<K: Ring>(x: K): zero<K> - x = -x { Refl() }");
    assert!(text.contains("zero<K> - x == -x"), "{text}");
    // A sign is right before its number.
    let text = printed("fn f(a, b, c: Bool) → Bool { (a<b) == (b> -c) }");
    assert!(text.contains("a < b"), "{text}");
}

#[test]
fn a_symbol_stands_between_two_values() {
    use heather_syntax_v2::parse_file;
    let printed = |src: &str| {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        format_ast(&ast)
    };
    let text = printed("theorem t<A>(op as ⋄: A → A → A, x, y: A): (x ⋄ y) ⋄ x = x ⋄ (y ⋄ x) { Refl() }");
    assert!(text.contains("op as ⋄: A -> A -> A") && text.contains("(x ⋄ y) ⋄ x == x ⋄ (y ⋄ x)"), "{text}");
    assert_eq!(printed(&text), text);
    let text = printed("theorem t(n: ℕ, k: ℕ): (↑n ^ k: ℤ) = ↑(n ^ k) { Refl() }");
    assert!(text.contains("(↑n ^ k: ℤ) == ↑(n ^ k)"), "{text}");
    assert_eq!(printed(&text), text);
}

#[test]
fn an_operator_in_parentheses_is_a_function() {
    use heather_syntax_v2::{format_source, parse_file};
    for src in ["fn f<A: Order + Decidable(<)>(x, y: A) → A { x }", "fn f<A: Decidable(=)>(x: A) → A { g((+), x) }",
        "fn f(x: ℕ) → ℕ { any(<=, x, 3) }", "fn f(x: ℕ) → ℕ { any((|), x, 3) }", "theorem t(x, y: ℕ): (+)(x, y) = x + y { Refl() }", "fn f<A: CommRing + Decidable(≈)>(x: A) → A { x }"]
    {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        let text = format_ast(&ast);
        assert_eq!(format_ast(&parse_file(&text)), text, "{src}");
        assert!(!text.contains("λ") && !text.contains("|x"), "{text}");
        let source = format_source(src).unwrap();
        assert_eq!(source.split_whitespace().collect::<String>(), src.split_whitespace().collect::<String>());
    }
}
