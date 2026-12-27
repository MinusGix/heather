use heather_syntax_v2::{Ast, Binary, Expr, Item, Surface, format_ast, format_source, parse_decl, parse_file};

#[path = "std400/shape.rs"]
mod shape;

fn round_trip(src: &str) -> Ast<'_> {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{src} {:?}", ast.errors);
    let printed = format_ast(&ast);
    let second = parse_file(&printed);
    assert!(second.errors.is_empty(), "{printed} {:?}", second.errors);
    assert_eq!(printed, format_ast(&second));
    assert_eq!(shape::snapshot(&ast), shape::snapshot(&second), "{printed}");
    ast
}

#[test]
fn lambda_type_pipe_preserves_the_first_parse() {
    round_trip("fn f -> T { λ (z: (x: T) | z) => z }");
    round_trip("fn f -> T { λ (h: And<P, Q>) => h }");
}

/// `λ (a, b) => e` is a `λ` whose body takes its parameter apart.
#[test]
fn a_lambda_can_take_its_parameters_apart() {
    for (written, printed) in [
        ("λ (a, b) => a", "λ ⟨a, b⟩ => a"), ("λ ⟨u, ⟨v, _⟩, h⟩ => g(u)", "λ ⟨u, (v, _), h⟩ => g(u)"),
        ("λ x ⟨a, b⟩ (c, d) y => a", "λ (x: _) ⟨a, b⟩ ⟨c, d⟩ (y: _) => a"), ("λ (x, y: A) ⟨a⟩ {z} => a", "λ (x, y: A) ⟨a⟩ ({z: _}) => a"),
        ("λ { a, b := (c, d), .. } => c", "λ { a, b := (c, d), .. } => c"),
        ("λ Refl() => x", "λ Refl() => x"), ("λ n (a, b) => a", "λ (n: _) ⟨a, b⟩ => a"), ("f(λ ⟨a, b⟩ => λ ⟨c, d⟩ => a, b)", "f(λ ⟨a, b⟩ => λ ⟨c, d⟩ => a, b)"),
        ("g::<λ (a, b) => G(a)>(x)", "λ ⟨a, b⟩ => G(a)"), ("λ [x, ..rest] => x", "λ [x, ..rest] => x"), ("λ 0 => x", "λ 0 => x"),
        // A name is still a name, and `(a: A, b: B)` are two parameters.
        ("λ(a, b)", "λ(a, b)"), ("λ[i]", "λ[i]"), ("λ (a: A, b: B) => a", "λ (a: A, b: B) => a"), ("if λ(a, b) { x } else { y }", "if λ(a, b) {"),
    ] {
        let source = format!("fn f -> T {{ {written} }}");
        let text = format_ast(&round_trip(&source));
        assert!(text.contains(printed), "{written}: {text}");
    }
    round_trip("fn f -> T { λ ⟨a, b⟩ => { let c := a; c } }");
    round_trip("fn f -> T { λ (a, b) => f((<- a), b) }");
    for (written, kept) in [
        ("λ (a,b)n (c , d) (x: A) {y} => a", "λ (a, b) n (c, d) (x: A) { y } => a"), ("λ ⟨a,⟨b,c⟩⟩=>a", "λ ⟨a, ⟨b, c⟩⟩ => a"), ("λ Some(x) => x", "λ Some(x) => x"),
        ("λ (x: A) (y: B) => x", "λ (x: A) (y: B) => x"),
        ("λ(x: A) (y: B) => x", "λ (x: A) (y: B) => x"),
        ("apply P::mk; ?x := f(n)?; ?y := { if n = 1 { return a; } n };", "\n    apply P::mk;\n    ?x := f(n)?;\n    ?y := {\n"),
    ] {
        let text = format_source(&format!("fn f → T {{ {written} }}\n")).unwrap();
        assert!(text.contains(kept), "{written}: {text}");
        assert_eq!(format_source(&text).unwrap(), text);
    }
}

#[test]
fn defaults_belong_to_parameter_slots() {
    let first = round_trip("fn f(x: T := a, y: T) -> T { x }");
    let second = round_trip("fn f(x: T, y: T := a) -> T { x }");
    assert_ne!(shape::snapshot(&first), shape::snapshot(&second));
}

#[test]
fn declaration_forms_keep_their_core_children() {
    let ast = round_trip("
        record BitVec(n: Nat) { bits: [Bool; n] }
        priv record M::Rule<A> { key: A, active: Bool := True }
        codata Tree<R>: Type { Ret(r: R), Delay(t: Tree<R>) }
        inductive Result<A, E> varies A { Ok(x: A), Err(e: E) }
        generate decidable(M::ok);
        datarepr I8 for SInt(8) { R := BitVec(8), abs := signed, mk SInt := λ b => b }
    ");
    let Item::Struct(_, _, fields) = &ast[ast.roots[1]].kind.item else { panic!() };
    assert_eq!(ast.defaults[0].0, fields[1].kind.value);
    assert!(ast.syntax.contains(&Surface::Record(ast.roots[1])));
    let Item::Inductive(_, _, ctors) = &ast[ast.roots[2]].kind.item else { panic!() };
    assert_eq!(ctors.len(), 2);
    assert!(ast.syntax.contains(&Surface::Codata(ast.roots[2])));
}

#[test]
fn splices_are_expressions_and_retain_delimiters() {
    let ast = round_trip("fn q -> T { quote_term(f($x, ${Hd(a)}, ${b.field}, ${$x})) }");
    assert_eq!(ast.syntax.iter().filter(|s| matches!(s, Surface::Splice(..))).count(), 5);
    assert!(format_ast(&ast).contains("f($x, ${Hd(a)}, ${b.field}, ${$x})"));
}

#[test]
fn arithmetic_range_body_stops_at_comparison() {
    let ast = round_trip("axiom p: ∑ i < n + 1, a[i] * c + b = ∏ j < m, f(j);");
    let Item::Axiom(_, ty) = ast[ast.roots[0]].kind.item else { panic!() };
    let Expr::Binary(Binary::Eq, left, _) = ast[ty].kind else { panic!() };
    let Expr::Call(_, args) = &ast[left].kind else { panic!() };
    let Expr::Lambda(_, body) = ast[args[1].kind.value].kind else { panic!() };
    assert!(matches!(ast[body].kind, Expr::Binary(Binary::Add, ..)));
    assert_eq!(ast.syntax.iter().filter(|s| matches!(s, Surface::Range(..))).count(), 2);
}

#[test]
fn shift_precedence_and_generic_closers() {
    let ast = round_trip("fn f(x: F<G<T>>) -> T { x >> a + b & mask | y<<2 }");
    let text = format_ast(&ast);
    assert!(text.contains("F<G<T>>"));
    assert!(text.contains("x >> a + b & mask | y << 2"));
    let ops: Vec<_> = ast.exprs.iter().filter_map(|node| {
        let Expr::Call(f, _) = node.kind else { return None };
        let Expr::Path(path) = &ast[f].kind else { panic!() };
        Some(ast[path[0].kind])
    }).collect();
    assert_eq!(ops, [">>", "&", "<<", "|"]);
    round_trip("axiom t: F<(x >> 3)>; fn h -> T { λ (x: T) => x | y }");
}

#[test]
fn control_flow_and_literals() {
    round_trip(r"
        owned fn clear(xs: &mut List<T>) {
            for x in xs { if x == '\n' { break; } }
            while i < n decreases n - i { xs[i] := '\u{FFFD}'; i := i + 1 }
        }
        fn f -> T { if let Some(v) := o { v } else { d } }
        fn g -> T { if h: p = q { yes(h) } else { no(h) } }
        fn k -> T { let { x := y, z := w } := t; y }
    ");
}

#[test]
fn proof_statements_and_goals() {
    round_trip("
        theorem t: P { induct x { True => { invert e as a, b; a }, False => by solve(fixed := [x]) } }
        theorem g: P { f(x, ?up, ?down); ?up := p; ?down: a < b := λ h => { rw(h, -k) in q; rw(q); r }; }
        theorem h: P { have q: Q := g(?low); ?low := p; match q { A => k(?a), B => l(?b) }; ?a := c; ?b := d; }
        theorem i: P { apply f(x, up := p); λ h => { apply g; ?low := h; ?up: Q := c; } }
        fn h -> T { within Eventually for i: Nat { require ok: i < n; use(ok) } }
        fn k -> T { within Squash { let ⟨x, y⟩ <- pair; x } }
        instance Bind<λ (A: Type) => Result<A, E>> { bind := λ x f => x.and_then(f) }
    ");
}

#[test]
fn malformed_forms_do_not_escape_into_the_next_declaration() {
    for bad in [
        "record R { x: T := }", "codata T { K(x:) }", "axiom a: $;",
        "axiom a: ${};", "axiom a: ∑ i < n, ;", "axiom a: x << ;",
        "axiom a: x[];", "axiom a: 'ab';", r"axiom a: '\u{D800}';",
        "fn f -> T { g(?n); ?n := ; }", "fn f -> T { λ (x) => x }", "fn f -> T { λ (a: A, ⟨b, c⟩) => x }",
    ] {
        assert!(parse_decl(bad).is_err(), "{bad}");
        let src = format!("{bad}\nrecord Next {{ x: T }}");
        let ast = parse_file(&src);
        assert_eq!(format_ast(&ast), "record Next {\n    x: T,\n}\n", "{bad}");
    }
}

#[test]
fn calculation_proof_in_block_round_trips() {
    let ast = round_trip("theorem t: P { calc { a = b := p } }");
    assert!(format_ast(&ast).contains("calc {"));
}

#[test]
fn contextual_requirement_names_parse_as_instance_parameters() {
    for name in ["var", "const", "inst"] {
        let src = format!("instance C requires {name}: D {{ op := f }}");
        assert!(format_ast(&round_trip(&src)).contains(&format!("(inst {name}: D)")));
    }
}

#[test]
fn a_pair_that_gets_smaller_is_no_call() {
    let src = "fn f(m, n: Nat) -> Nat decreases (m, n) { f(m, n) }";
    assert!(format_ast(&round_trip(src)).contains("decreases (m, n) {"));
}

#[test]
fn generalizing_follows_the_value() {
    let src = "fn f -> T { match h: y generalizing (x) { _ => p } }";
    assert!(format_ast(&round_trip(src)).contains("match h: y generalizing (x) {"));
}

#[test]
fn if_let_rejects_capture_at_opening_pipe() {
    let src = "fn f -> T { if let Some(x) := o |h| { h } else { d } }";
    let err = parse_decl(src).unwrap_err();
    assert_eq!(&src[err.span], "|");
    assert_eq!(err.span.start as usize, src.find('|').unwrap());
    assert!(err.expected.contains("if let"));
    let ast = round_trip("fn f -> T { if p |h| { h } else { d } }");
    assert!(format_ast(&ast).contains("if p |h|"));
    let uncaptured = round_trip("fn f -> T { if p { h } else { d } }");
    assert_ne!(shape::snapshot(&ast), shape::snapshot(&uncaptured));
}

#[test]
fn typed_ascriptions_before_operators() {
    for suffix in [
        " & mask", "[i]", " << n", " >> n", " | y", " ^ y", " ⊕ y",
        " ∙ y", " ⊓ y", " ⊔ y", "⁻¹", "::<A>", " ++ y", " ≈ y",
    ] {
        let src = format!("fn f -> T {{ (x: T){suffix} }}");
        let ast = round_trip(&src);
        let expected = match suffix {
            " ++ y" => "Concat((x: T), y)".to_owned(),
            _ => format!("(x: T){suffix}"),
        };
        assert!(format_ast(&ast).contains(&expected), "{src}");
    }
}

/// What the author wrote stays, where there are two ways to write it.
#[test]
fn mathematical_notation_is_kept() {
    for source in [
        "fn pow as ^<K: Semiring>(x: K, n: ℕ) -> K {\n    match n {\n        0 => 1,\n        m + 2 with (ih) => x * ih,\n        Succ(m) => 1,\n    }\n}\n",
        "fn Bound as |_| <=<K: OrderedRing>(x, e: K) -> Type {\n    -e <= x ∧ x <= e\n}\n",
        "axiom p<K: CommRing>(x: K, n: Nat): ∑ i <= n, 2 * x ^ i ≈ ∏ _ < n + 1, (x ⊕ 2);\n",
        "axiom q<K: OrderedRing>(x, e: K, h: |x - 1| <= e): |x| <= e + 1;\n",
    ] {
        round_trip(source);
        assert_eq!(format_ast(&parse_file(source)), source);
        assert_eq!(format_source(source).unwrap(), source.replace("->", "→"));
    }
}
