use heather_syntax_v2::{Binary, Expr, Item, Stmt, format_ast, parse_decl};

fn canonical(src: &str) -> String {
    let ast = parse_decl(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let printed = format_ast(&ast);
    assert_eq!(format_ast(&parse_decl(&printed).unwrap()), printed);
    printed
}

#[test]
fn projections_in_goals_and_contextual_inst() {
    let src = "theorem shift: a = f(OpShl.by(x, y)) { by omega }";
    let ast = parse_decl(src).unwrap();
    let Item::Theorem(_, goal, _) = ast[ast.roots[0]].kind.item else { panic!() };
    assert!(matches!(ast[goal].kind, Expr::Binary(Binary::Eq, ..)));
    canonical(src);
    canonical("fn emit(inst ctx: C, inst: I) -> T { match xs { Cons(inst, rest) => f(inst) } }");
}

#[test]
fn ascriptions_retain_the_type_and_leave_pi_domains_intact() {
    let src = "axiom a: (Nil: List<A>);";
    let ast = parse_decl(src).unwrap();
    let Item::Axiom(_, id) = ast[ast.roots[0]].kind.item else { panic!() };
    let Expr::Block(stmts, Some(tail)) = &ast[id].kind else { panic!() };
    let Stmt::Bind { name, ty: Some(ty), value, .. } = ast[stmts[0]].kind else { panic!() };
    assert_eq!(&src[ast[ty].span], "List<A>");
    assert_eq!(&src[ast[value].span], "Nil");
    assert_eq!(&src[name.span], ast[name.kind]);
    assert!(matches!(&ast[*tail].kind, Expr::Path(path) if path == &[name]));
    canonical("axiom a: (x: Nat) → (Nil: List<A>).nth(x) = (None: Option<A>);");
    canonical("fn f -> T { ((0: Nat).max(1), ([]: List<A>), (Cons(x, xs): List<A>)) }");
    assert!(parse_decl("axiom bad: (x, y: T);").is_err());
}

#[test]
fn implicit_lambda_and_else_if() {
    let out = canonical("fn f -> T { λ {a: M} {b: M} (x: F(a, b)) => if p { x } else if q { y } else { z } }");
    assert!(out.contains("|{a: M}, {b: M}, x: F(a, b)|"));
    assert!(out.contains("else if q"));
    canonical("theorem t: x = if p { a } else if q { b } else { c } { proof }");
}

#[test]
fn rewrite_scopes_over_the_proof_suffix() {
    let out = canonical("theorem t: T { rewrite dm.right, sym(eq); let x := p; f(x) }");
    assert!(out.contains("rewrite(dm.right, sym(eq), {"));
    assert!(out.contains("let x := p;"));
    canonical("theorem t: T { rewrite(eq, sym(q), in := body) }");
    assert!(parse_decl("theorem t: T { rewrite eq; }").is_err());
}

#[test]
fn nested_constructors_use_the_pratt_stack() {
    let src = format!("axiom a: {}p{};", "⟨x, ".repeat(512), "⟩".repeat(512));
    assert_eq!(canonical(&src).matches("AnonCtor(").count(), 512);
}

#[test]
fn theorem_proof_delimiters_pass_format_check() {
    for source in [
        "theorem t(p: T): T = (p: T);\n",
        "theorem t: T {\n    p\n}\n",
    ] {
        // fmt --check requires exact file equality, including the final newline.
        assert_eq!(canonical(source), source);
    }
    assert_eq!(canonical("theorem t: T { p }"), "theorem t: T {\n    p\n}\n");
}

#[test]
fn callable_ascriptions_and_proof_binders() {
    let out = canonical("fn f -> Nat { (g: Nat → Nat)(0) }");
    assert!(out.contains("(g: Nat -> Nat)(0)"));
    canonical("fn f -> Nat { (g: T)(x, y) }");
    canonical("fn f -> Nat { (g: T)({ x }) }");
    canonical("theorem t: T { (h: P) (inst k: Q) ⊢ h }");
    assert!(canonical("theorem t: T { (h: P) ⊢ h }").contains("|h: P| h"));
    assert!(canonical("theorem t: T { (h: P) (k: Q) ⊢ h }").contains("|h: P, k: Q| h"));
    for bad in ["(g: T)(,)", "(h: P) (k: Q)", "(h: P) ⊢", "(g, h: T)(0)"] {
        assert!(parse_decl(&format!("fn f -> T {{ {bad} }}")).is_err(), "{bad}");
    }
}
