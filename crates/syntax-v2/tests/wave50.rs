use heather_syntax_v2::{Binary, Expr, Item, Stmt, format_ast, parse_decl, parse_file};

fn canonical(src: &str) -> String {
    let ast = parse_decl(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let printed = format_ast(&ast);
    assert_eq!(format_ast(&parse_decl(&printed).unwrap()), printed);
    printed
}

#[test]
fn bound_and_nested_comparisons() {
    canonical("axiom t<A: F<(a > b)>>: Nat;");
    for op in [">=", "<=", "!=", "≥", "≤", "≠", "<", ">"] {
        let src = format!("axiom t: F<⟨a {op} b, c⟩>;");
        let ast = parse_decl(&src).unwrap();
        let Item::Axiom(_, ty) = ast[ast.roots[0]].kind.item else { panic!() };
        assert!(matches!(ast[ty].kind, Expr::Generic(..)), "{src}");
        canonical(&src);
    }
}

#[test]
fn theorem_separator_skips_only_generic_arguments() {
    for proof in ["prove<A = B>(p)", "prove::<A = B>(p)", "M::prove<F<A = B>>(p)",
                  "x.prove<A = B>(p)", "prove<(a > b) = c>(p)"] {
        let src = format!("theorem t: P = {proof};");
        let ast = parse_decl(&src).unwrap();
        let Item::Theorem(_, goal, body) = ast[ast.roots[0]].kind.item else { panic!() };
        assert_eq!(&src.as_str()[ast[goal].span], "P");
        assert_eq!(&src.as_str()[ast[body].span], proof);
    }
    assert!(canonical("theorem t: a = b<c = p;").contains("a == b < c"));
    assert!(canonical("theorem t: a = b → c = d { p }").contains("a == b -> c == d"));
}

#[test]
fn block_tail_and_assignment_are_distinct() {
    let src = "fn f -> Type { x = v; a = b ∧ c = d }";
    let ast = parse_decl(src).unwrap();
    let Item::Fn(_, _, body) = ast[ast.roots[0]].kind.item else { panic!() };
    let Expr::Block(stmts, Some(tail)) = &ast[body].kind else { panic!() };
    assert!(matches!(ast[stmts[0]].kind, Stmt::Assign(..)));
    assert!(matches!(ast[*tail].kind, Expr::Binary(Binary::And, ..)));
    assert!(canonical(src).contains("a == b && c == d"));
    canonical("fn f -> Type { ¬(x = y) }");
    canonical("fn f -> Type { (x: T) → f(x) = y → a = b }");
}

#[test]
fn generic_domains_and_legacy_binders() {
    for (surface, core) in [
        ("Or<A, B ∧ C>", "Or<A, B && C>"),
        ("And<a ≠ b, (x: A) → P(x)>", "And<a != b, Pi(|x: A| P(x))>"),
        ("Or<F(λ x y => f(x, y)), B>", "Or<F(|x: _, y: _| f(x, y)), B>"),
        ("x y ⊢ f(x, y)", "|x: _, y: _| f(x, y)"),
        ("λ (_: T) => True", "|_: T| True"),
        ("∃ p: Rat, f(p) < x", "Exists<Rat>(|p: Rat| f(p) < x)"),
    ] {
        assert_eq!(canonical(&format!("axiom t: {surface};")), format!("axiom t: {core};\n"));
    }
}

#[test]
fn contextual_names_imports_and_updates() {
    canonical("fn inductive -> T { M::inductive(op.by(x)) }");
    let import = "import super::core::{Cursor, Success};";
    assert_eq!(canonical(import).trim(), import);
    let ast = parse_decl(import).unwrap();
    assert_eq!(ast.selections[0].0, ast.roots[0]);
    assert_eq!(ast.selections[0].1.len(), 2);
    let out = canonical("fn f -> T { t with { a = y, b = s with { c = z } } }");
    assert!(out.contains("RecordUpdate(t, a = y, b = RecordUpdate(s, c = z))"));
}

#[test]
fn bind_and_destructure_scope_over_the_suffix() {
    let out = canonical("fn f -> M { let a := p; let x: A <- read(a); let _ ← log(x); done(x) }");
    assert!(out.contains("Bind::seq(read(a), |x: A| {"));
    assert!(out.contains("Bind::seq(log(x), |_: _| {"));
    assert!(out.contains("done(x)"));
    assert!(canonical("fn f -> T { x<-y }").contains("x < -y"));
    let out = canonical("fn f -> T { let (a, b) = g(); let ⟨y, _, z⟩ := h(a); f(b, y, z) }");
    assert_eq!(out.matches("g()").count(), 1);
    assert!(out.contains("match g() {"));
    assert!(out.contains("(a, b) => {"));
    assert!(out.contains("match h(a) {"));
    assert!(out.contains("(y, _, z) => {"));
}

#[test]
fn malformed_forms_keep_the_following_declaration() {
    for bad in [
        "import M::{};", "axiom bad: ∃ x: T, ;", "axiom bad: x ⊢ ;",
        "axiom bad: F<⟨x >= , y⟩>;", "fn bad -> T { let x <- ; x }",
        "fn bad -> T { let _ ← f() x }", "fn bad -> T { let (x,) = p; x }",
        "fn bad -> T { let ⟨x, y) := pair; x }", "fn bad -> T { t with { x = } }",
        "fn bad -> T { t with {} }", "fn bad -> T { let (None(), y) = p; y }",
    ] {
        let src = format!("{bad}\naxiom next: T;");
        let ast = parse_file(&src);
        assert!(!ast.errors.is_empty(), "{bad}");
        assert_eq!(ast.roots.len(), 1, "{bad}");
        assert_eq!(format_ast(&ast), "axiom next: T;\n");
    }
}
