use heather_syntax_v2::{Expr, Item, format_ast, parse_decl};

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
        ("¬¬a = b ∧ !c", "Not(Not(a == b)) && !c"),
        ("[]", "Nil"),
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
