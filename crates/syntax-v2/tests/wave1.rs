use heather_syntax_v2::{Expr, Item, format_ast, parse_decl, parse_file};

#[test]
fn surface_forms_print_as_existing_core_syntax() {
    for (surface, core) in [
        ("(x: Nat) -> P(x)", "Pi(|x: Nat| P(x))"),
        ("(a, b: Nat) → (h: a = b) → T", "Pi(|a, b: Nat| Pi(|h: a == b| T))"),
        ("(a + b) -> (a, b)", "(a + b) -> (a, b)"),
        ("|x| x", "|x: _| x"),
        ("|x, y| f(x, y)", "|x: _, y: _| f(x, y)"),
        ("λ c _ => a = c", "|c: _, _: _| a == c"),
        ("λ (p: P) (q: Q) => f(p, q)", "|p: P, q: Q| f(p, q)"),
        ("λ(x)", "λ(x)"),
        ("(k: ¬P) ⊢ k(p)", "|k: Not(P)| k(p)"),
        ("¬¬a = b && !c", "Not(Not(a == b)) && !c"),
        ("[]", "Nil"),
        ("[List<A>; n + 1]", "Vec(List<A>, n + 1)"),
        ("F<[C; k]>", "F<Vec(C, k)>"),
        ("a ++ b ++ c", "Concat(a, Concat(b, c))"),
        ("a + b ++ c + d * e", "a + Concat(b, c + d * e)"),
        ("a * b ++ c ≈ d", "Same(Concat(a * b, c), d)"),
        ("⟨a, f(b),⟩", "AnonCtor(a, f(b))"),
        ("Frame { x: v, y: f(w), }", "Frame(x = v, y = f(w))"),
        ("Alg<A> { f: λ x => x }", "Alg<A>(f = |x: _| x)"),
        ("apply M::f; give x; apply g; y", "M::f(x, g(y))"),
        ("apply(x)", "apply(x)"),
        ("(l: T) (r: T) ih ⊢ apply f; give l; ih", "|l: T, r: T, ih: _| f(l, ih)"),
        ("And<a = b, c = d>", "And<a == b, c == d>"),
        ("squash_map<B, C>(squash_map<A, B>(q, f), g)", "squash_map<B, C>(squash_map<A, B>(q, f), g)"),
        ("[a, b, c,]", "Cons(a, Cons(b, Cons(c, Nil)))"),
        ("[[], x.[i]]", "Cons(Nil, Cons(x.[i], Nil))"),
        ("|h: And<P, Q>| h", "|h: And<P, Q>| h"),
        ("squash_bind<∥A∥, A>(q, λ x => x)", "squash_bind<Squash(A), A>(q, |x: _| x)"),
        ("MkIff(mp := f, mpr := g)", "MkIff(mp = f, mpr = g)"),
        ("@cong<A, B>(f)", "@cong<A, B>(f)"),
    ] {
        let src = format!("axiom t: {surface};");
        let ast = parse_decl(&src).unwrap();
        let printed = format_ast(&ast);
        assert_eq!(printed, format!("axiom t: {core};\n"), "{surface}");
        assert_eq!(format_ast(&parse_decl(&printed).unwrap()), printed);
    }
}

#[test]
fn grouped_domains_share_a_type_but_inferred_binders_get_distinct_holes() {
    let ast = parse_decl("axiom t: (a, b: Nat) -> |x, y| T;").unwrap();
    let Item::Axiom(_, ty) = &ast[ast.roots[0]].kind.item else { panic!() };
    let Expr::Call(_, args) = &ast[*ty].kind else { panic!() };
    let Expr::Lambda(ps, body) = &ast[args[0].kind.value].kind else { panic!() };
    assert_eq!(ps[0].kind.ty, ps[1].kind.ty);
    let Expr::Lambda(xs, _) = &ast[*body].kind else { panic!() };
    assert_ne!(xs[0].kind.ty, xs[1].kind.ty);
    for x in xs {
        assert!(matches!(ast[x.kind.ty].kind, Expr::Hole(None)));
    }
}

#[test]
fn natural_spellings_and_patterns() {
    for literal in ["0x7f", "0xFFFF_FFFF", "0b10_01", "0o7_55", "1_000"] {
        let src = format!("axiom t: {literal};");
        let ast = parse_decl(&src).unwrap();
        let Item::Axiom(_, ty) = ast[ast.roots[0]].kind.item else { panic!() };
        let Expr::Nat(n) = ast[ty].kind else { panic!() };
        assert_eq!(ast[n], literal);
        assert_eq!(format_ast(&ast).trim(), src);
    }
    parse_decl("fn f -> Nat { match n { 0xA => 0b1, _ => 0o7 } }").unwrap();
}

#[test]
fn defaults_and_long_equality_arguments_survive_formatting() {
    let src = "axiom bump(k: Key, valid: s.Valid(k) := known): And<Graph::follow(Graph::bump(s, c), a, i) = Some(s.read(c).bumped()), Graph::follow(Graph::bump(s, c), b, j) = Some(s.read(c).bumped())>;";
    let ast = parse_decl(src).unwrap();
    let Item::Axiom(h, _) = &ast[ast.roots[0]].kind.item else { panic!() };
    let &[(ty, value)] = ast.defaults.as_slice() else { panic!() };
    assert_eq!(ty, h.params[1].kind.ty);
    assert_eq!(&src[ast[value].span], "known");
    let printed = format_ast(&ast);
    assert!(printed.contains("valid: s.Valid(k) := known"));
    assert_eq!(format_ast(&parse_decl(&printed).unwrap()), printed);
    parse_decl("struct S: T { x: A }").unwrap();
    parse_decl("theorem t: T { match x { C => apply f; give p; q } }").unwrap();
}

#[test]
fn malformed_surface_forms_recover_at_next_declaration() {
    for bad in [
        "0x", "0b102", "0o8", "0x_1", "0xA__B", "10_", "a ++", "a ≈",
        "[T;]", "[T; n, m]", "[a, b; n]", "⟨x,,y⟩", "⟨x, y", "F { x: }",
        "apply f; give x;", "apply f x", "(x: A) y -> B", "And<a = , b>",
    ] {
        let src = format!("axiom bad: {bad}; axiom good: T;");
        let ast = parse_file(&src);
        assert_eq!(ast.errors.len(), 1, "{bad}");
        assert_eq!(format_ast(&ast), "axiom good: T;\n", "{bad}");
    }
    for bad in ["fn f(x: T := ) -> T { x }", "fn f(x: T := known) -> T {"] {
        let src = format!("{bad} axiom good: T;");
        let ast = parse_file(&src);
        assert_eq!(ast.errors.len(), 1);
        assert!(ast.defaults.is_empty());
        assert_eq!(format_ast(&ast), "axiom good: T;\n");
    }
}

#[test]
fn generic_arguments_accept_surface_operators_and_constructors() {
    for (surface, core) in [
        ("F<A ≈ B>", "F<Same(A, B)>"),
        ("F<x ++ y>", "F<Concat(x, y)>"),
        ("F<⟨a, b⟩>", "F<AnonCtor(a, b)>"),
        ("F<⟨G<A>, ⟨b, c⟩⟩>", "F<AnonCtor(G<A>, AnonCtor(b, c))>"),
    ] {
        let src = format!("axiom t: {surface};");
        let ast = parse_decl(&src).unwrap();
        assert_eq!(format_ast(&ast), format!("axiom t: {core};\n"));
    }
}

#[test]
fn comparisons_respect_anonymous_constructor_boundaries() {
    for expr in ["a<⟨b > c, d⟩", "⟨a<b, c⟩ > d", "a<b>⟨c, d⟩"] {
        let src = format!("axiom t: {expr};");
        let ast = parse_decl(&src).unwrap();
        assert!(!ast.exprs.iter().any(|e| matches!(e.kind, Expr::Generic(..))), "{expr}");
    }
    for expr in ["F<⟨a, b>", "F<a, b⟩>"] {
        assert!(parse_decl(&format!("axiom t: {expr};")).is_err(), "{expr}");
    }
}

#[test]
fn theorem_proof_delimiters_ignore_nested_named_arguments() {
    for (src, goal, proof) in [
        ("theorem t: P = prove([T; n], witness := x);", "P", "prove([T; n], witness := x)"),
        ("theorem t: x = [T; n] := p;", "x = [T; n]", "p"),
    ] {
        let ast = parse_decl(src).unwrap();
        let Item::Theorem(_, ty, body) = ast[ast.roots[0]].kind.item else { panic!() };
        assert_eq!(&src[ast[ty].span], goal);
        assert_eq!(&src[ast[body].span], proof);
    }
}

#[test]
fn generic_closers_respect_nested_comparisons() {
    for arg in ["⟨a > b, c⟩", "⟨a < b, c⟩", "⟨a<b, c⟩", "(a > b)", "[a > b; n]",
                "⟨G<A>, (a > b)⟩"] {
        let src = format!("axiom t: F<{arg}>;");
        let ast = parse_decl(&src).unwrap();
        let Item::Axiom(_, ty) = ast[ast.roots[0]].kind.item else { panic!() };
        let Expr::Generic(_, args, false) = &ast[ty].kind else { panic!("{src}") };
        assert_eq!(args.len(), 1);
        assert_eq!(&src.as_str()[ast[args[0].kind.value].span], arg);
    }
}

#[test]
fn unclosed_generics_do_not_borrow_constructor_comparisons() {
    for expr in ["F<⟨a > b, c⟩", "F<⟨a < b, c⟩"] {
        // Without a final '>', the outer '<' is itself a comparison.
        let src = format!("axiom t: {expr};");
        let ast = parse_decl(&src).unwrap();
        assert!(!ast.exprs.iter().any(|e| matches!(e.kind, Expr::Generic(..))), "{expr}");
    }
    for expr in ["F<⟨a > b, c>", "F<⟨a < b, c>", "F::<⟨a > b, c⟩", "F::<⟨a < b, c⟩"] {
        assert!(parse_decl(&format!("axiom t: {expr};")).is_err(), "{expr}");
    }
}
