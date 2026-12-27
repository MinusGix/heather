use heather_syntax_v2::{Ast, Expr, Item, Mode, Surface, format_ast, parse_decl, parse_file};

fn round_trip(src: &str) -> Ast<'_> {
    let a = parse_file(src);
    assert!(a.errors.is_empty(), "{src}: {:?}", a.errors);
    let text = format_ast(&a);
    let b = parse_file(&text);
    assert!(b.errors.is_empty(), "{text}: {:?}", b.errors);
    assert_eq!(format_ast(&b), text);
    a
}

#[test]
fn class_signatures_and_instance_methods() {
    let a = round_trip("
        class Clone<A> { clone: A → A }
        class View<A, out V>(same as ≈: A → A → Type) extends Clone<A> as parent {
            spec view: A → V, law: (a: A) → a ≈ a,
        }
        instance(n: Nat) DecEq<Fin(n)> {
            eq_dec := Fin::eq_dec(n), eq_bit := Fin::eq_bit(n),
        }
        instance<A> ExactClone<List<A>> requires c: Clone<A> { clone := λ (xs: List<A>) => xs }
        instance Bind<Option> { bind := λ {A} {B} m f => m.bind(f) }
    ");
    let Item::Struct(h, _, fields) = &a[a.roots[1]].kind.item else { panic!() };
    assert_eq!(h.params.len(), 3);
    assert_eq!(a[fields[0].kind.name.kind], "view");
    let d = &a[a.roots[2]].kind;
    assert!(d.instance);
    let Item::Fn(h, target, body) = &d.item else { panic!() };
    assert_eq!(a[h.params[0].kind.name.kind], "n");
    assert!(matches!(a[*target].kind, Expr::Generic(..)));
    let Expr::Call(_, args) = &a[*body].kind else { panic!() };
    assert_eq!(a[args[1].kind.name.unwrap().kind], "eq_bit");
    let Item::Fn(h, ..) = &a[a.roots[3]].kind.item else { panic!() };
    assert_eq!(h.params[1].kind.mode, Mode::Inst);
    assert!(format_ast(&a).contains("extends Clone<A> as parent"));
}

#[test]
fn section_scope_and_measures() {
    let a = round_trip("
        section<A: CommRing(≈, +, *)>(op as ∙: A → A → A) {
            namespace X { spec fn double(a: A) → A { a ∙ a } }
            priv fn f(n: Nat) -> List<A> decreases n { [] }
            evidence theorem List::law(n: Nat): n = n decreases n { Refl() }
        }
        def U8_MOD: Nat = 256;
        register def reflect_bitvec_lt: Reflection = reflect();
    ");
    let Item::Namespace(_, members) = &a[a.roots[0]].kind.item else { panic!() };
    assert_eq!((a.roots.len(), members.len()), (3, 3));
    let text = format_ast(&a);
    assert!(text.starts_with("section<A: CommRing(≈, +, *)>"));
    assert_eq!(text.matches("decreases n").count(), 2);
    assert!(text.contains("evidence theorem List::law"));
    assert!(text.contains("register def reflect_bitvec_lt"));
}

#[test]
fn imports_and_designations() {
    let a = round_trip("
        export import nat;
        export data::{Fin :: succ, Fin::pred};
        import grind for tactics;
        designation + := Add::add;
        register simp Nat::add;
        designation + at Nat := Nat::add
        designation < at Nat := Nat::Lt
        designation<A> ++ at List<A> := List::append
        designation prefix - at Int := Int::neg
        designation postfix ⁻¹ at Rat := Rat::inv
        fn inverse(x: Rat) -> Rat { x⁻¹⁻¹ }
    ");
    assert!(a[a.roots[0]].kind.public && a[a.roots[1]].kind.public);
    assert_eq!(a.selections[0].1.len(), 2);
    let text = format_ast(&a);
    assert!(text.contains("Fin::succ, Fin::pred"));
    assert!(text.contains("import grind for tactics;"));
    assert!(text.contains("designation prefix - at Int := Int::neg"));
}

#[test]
fn register_rule_round_trips_and_expands_idempotently() {
    let mut a = round_trip("
        namespace N {
            register rule BitVec::add_zero;
            priv register rule BitVec::mul_one;
        }
        register rule rules;
    ");
    let text = format_ast(&a);
    assert!(text.contains("register rule BitVec::add_zero;"), "{text}");
    assert!(text.contains("priv register rule BitVec::mul_one;"), "{text}");
    assert!(text.contains("register rule rules;"), "{text}");
    assert!(a.has_rules());
    a.add_rules();
    assert!(!a.has_rules(), "add_rules must be idempotent");
    let count = a.decls.len();
    a.add_rules();
    assert_eq!(a.decls.len(), count);
    // Namespace `N` gets 4 decls for `BitVec::add_zero` and 4 for `BitVec::mul_one`;
    // top-level `register rule rules;` becomes 4 roots after `N`.
    let Item::Namespace(_, members) = &a[a.roots[0]].kind.item else { panic!() };
    assert_eq!(members.len(), 8);
    assert_eq!(a.roots.len(), 5);
    // `priv` propagates to all 4 generated decls of `BitVec::mul_one`, and not to `BitVec::add_zero`.
    let is_priv = |id| a.syntax.iter().any(|s| matches!(s, Surface::Modifier(d, w) if *d == id && a[w.kind] == "priv"));
    assert!(members[..4].iter().all(|&id| !is_priv(id)));
    assert!(members[4..].iter().all(|&id| is_priv(id)));
}

#[test]
fn actions_inside_expressions_print_where_they_stand() {
    let a = round_trip("
        fn f -> M { let x = g((<- a), (<- b(<- c))); <- d(x); if (<- e).on { h(<- i) } else { j }; k(λ y => l((<- m(y)))) }
        fn g -> M { match x { A => p((<- q)), B => r }; <- s }
    ");
    let text = format_ast(&a);
    assert!(!text.contains('#') && !text.contains("Bind::seq"), "{text}");
    for s in ["g((<- a), (<- b(<- c)))", "<- d(x);", "if (<- e).on {", "h(<- i)", "l((<- m(y)))", "=> p((<- q))"] {
        assert!(text.contains(s), "{s}: {text}");
    }
    round_trip(&format!("fn f -> M {{ pure({}) }}", ["(<- x)"; 300].join(" + ")));
}

#[test]
fn binding_matches_and_long_continuations() {
    let a = round_trip("
        fn f -> Tac<T> { match <- view(<- quote_term(t)) { Some(x) => pure(x), _ => fallback } }
        fn g -> Tac<T> { match ← view(t) { _ => fallback } }
        fn h -> T { match e: l.same(r) as λ b => P(b) { True => yes(e), False => no(e) } }
    ");
    assert_eq!(format_ast(&a).matches("match <-").count(), 2);
    round_trip(&format!("fn f -> M {{ {} pure(x) }}", "let x <- action; ".repeat(48)));
}

#[test]
fn calculation_in_expression_positions() {
    let chain = "calc { a + b = c := p, ≈ d := q, <= e := r, }";
    for body in [chain.to_owned(), format!("f({chain})"), format!("let x := {chain}; x"),
                 format!("match b {{ True => {chain}, False => p }}")] {
        let src = format!("theorem t: P {{ {body} }}");
        let a = round_trip(&src);
        assert!(format_ast(&a).contains("≈ d := q"));
    }
}

#[test]
fn calculation_steps_are_statements() {
    // Each step has the shape of the same statement written out, apart from
    // the end it takes over. The weakest operator is the relation.
    for (step, whole, printed) in [
        ("= b + c * d", "end = b + c * d", "== b + c * d"), ("<= b ++ c", "end <= b ++ c", "<= Concat(b, c)"),
        ("> b", "end > b", "> b"), ("≈ f(b)", "end ≈ f(b)", "≈ f(b)"), ("↔ b = c", "end ↔ b = c", "↔ b == c"),
        ("≠ b", "end ≠ b", "!= b"), ("→ b", "end → b", "-> b"), ("ModEq(m, _, b)", "ModEq(m, end, b)", "ModEq(m, _, b)"),
    ] {
        let source = format!("theorem t: P {{ calc {{ x = a := p, {step} := q }} }}");
        let ast = round_trip(&source);
        let text = format_ast(&ast);
        assert!(text.contains(&format!("\n        {printed} := q,\n")), "{text}");
        let id = ast.syntax.iter().find_map(|s| if let Surface::Calculation(id) = s { Some(*id) } else { None }).unwrap();
        let Expr::Call(_, args) = &ast[id].kind else { panic!() };
        let [_, p, step, q] = args.as_slice() else { panic!("{args:?}") };
        for proof in [p, q] { assert!(matches!(ast[proof.kind.value].kind, Expr::Path(_))); }
        let whole = format!("axiom t: {whole};");
        let alone = parse_decl(&whole).unwrap();
        let Item::Axiom(_, ty) = &alone[alone.roots[0]].kind.item else { panic!() };
        assert_eq!(format!("{:?}", std::mem::discriminant(&ast[step.kind.value].kind)),
            format!("{:?}", std::mem::discriminant(&alone[*ty].kind)), "{whole}");
        if let (Expr::Binary(a, ..), Expr::Binary(b, ..)) = (&ast[step.kind.value].kind, &alone[*ty].kind) { assert_eq!(a, b); }
    }
    // A hole in a proof is still a hole, and so is one in the first step.
    let ast = round_trip("theorem t: P { calc { f(_, x) = a := p(_), = b := q(_) } }");
    assert_eq!(ast.exprs.iter().filter(|e| matches!(e.kind, Expr::Hole(None))).count(), 3);
}

#[test]
fn a_calculation_step_needs_a_proof() {
    for bad in ["calc { a = b }", "calc { a = b := p, = c }", "calc { }", "calc { = b := p }", "calc { a = b := p, + c := q }"] {
        assert!(parse_decl(&format!("theorem t: P {{ {bad} }}")).is_err(), "{bad}");
    }
}

#[test]
fn contextual_words_and_field_names() {
    round_trip("
        struct CTerm { var: Nat, const: Int }
        fn section(class: CTerm, instance: Nat) -> Nat { class.var + instance }
        fn spec -> T { def(export, evidence, designation, calc()) }
        fn calc -> T { match calc { _ => calc { x: value } } }
        fn f -> T { let ⟨a, ⟨b, c⟩⟩ := x; within Squash { let y <- a; y } }
    ");
}

#[test]
fn recovery_drops_annotations_and_keeps_scope() {
    for bad in ["class C<A> { f: }", "instance C { op := }", "export x;",
                "import m for syntax;", "spec theorem t: P { p }", "def n: Nat = ;",
                "fn f -> T decreases { x }", "designation + at T := ;",
                "theorem t: P { calc { a = b := } }", "fn f -> T { match <- { } }"] {
        assert!(parse_decl(bad).is_err(), "{bad}");
    }
    let a = parse_file("section<A> { spec fn bad -> T { ; } class C { x: A } } def k: Nat = 1;");
    assert_eq!(a.errors.len(), 1);
    assert_eq!(a.roots.len(), 2);
    assert!(!a.syntax.iter().any(|s| matches!(s, Surface::Modifier(..))));
    round_trip(&format_ast(&a));
}

#[test]
fn section_parameters_are_spliced() {
    let splice = |src: &'static str| { let mut a = parse_file(src); assert!(a.errors.is_empty(), "{:?}", a.errors); a.splice_sections(); a };
    let a = splice("section<A>(x: A) { fn f<B>(y: B) → A { x } section(z: A) { theorem t: x = z { p } } } fn g → Nat { 0 }");
    assert!(a.errors.is_empty(), "{:?}", a.errors);
    let heads: Vec<_> = a.roots.iter().map(|&id| {
        let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &a[id].kind.item else { panic!() };
        (a[h.name.kind], h.params.iter().map(|p| a[p.kind.name.kind]).collect::<Vec<_>>())
    }).collect();
    assert_eq!(heads, [("f", vec!["A", "B", "x", "y"]), ("t", vec!["A", "x", "z"]), ("g", vec![])]);
    let a = splice("namespace N<A> { fn f(y: A) → A { y } namespace M(z: A) { theorem t: z = z { p } } }");
    assert!(a.errors.is_empty(), "{:?}", a.errors);
    let Item::Namespace(n, inner) = &a[a.roots[0]].kind.item else { panic!() };
    let Item::Namespace(m, last) = &a[inner[1]].kind.item else { panic!() };
    let Item::Theorem(h, ..) = &a[last[0]].kind.item else { panic!() };
    assert_eq!((a.roots.len(), a[n.kind], a[m.kind]), (1, "N", "M"));
    assert_eq!(h.params.iter().map(|p| a[p.kind.name.kind]).collect::<Vec<_>>(), ["A", "z"]);
    for (src, why) in [
        ("namespace N(x: A) { theorem t(x: A): P { p } }", "doesn't already use"),
        ("namespace N<A> { struct T { a: A } }", "only `fn`, `theorem`"),
        ("section<A>(x: A) { theorem t(x: A): P { p } }", "doesn't already use"),
        ("section<A>(x: A) { section(x: A) { fn f → A { x } } }", "doesn't already use"),
        ("section<A>({ d: A → Sort }) { theorem t(x: A): x = x { p(d) } }", "mentions every section parameter"),
        ("section<A>(x: A) { struct T { a: A } }", "only `fn`, `theorem`"),
    ] {
        let a = splice(src);
        assert!(a.errors[0].describe(src).contains(why), "{src}: {}", a.errors[0].describe(src));
    }
}

#[test]
fn nested_namespace_paths() {
    let a = round_trip("namespace A::B::C { fn f() → Nat { 0 } }");
    assert_eq!(format_ast(&a), "namespace A::B::C {\n    fn f() -> Nat {\n        0\n    }\n}\n");
    let a_id = a.roots[0];
    let Item::Namespace(na, a_kids) = &a[a_id].kind.item else { panic!() };
    let b_id = a_kids[0];
    let Item::Namespace(nb, b_kids) = &a[b_id].kind.item else { panic!() };
    let c_id = b_kids[0];
    let Item::Namespace(nc, c_kids) = &a[c_id].kind.item else { panic!() };
    assert_eq!((a[na.kind], a[nb.kind], a[nc.kind], c_kids.len()), ("A", "B", "C", 1));
    assert!(a[a_id].span.start < a[b_id].span.start && a[b_id].span.start < a[c_id].span.start);
    assert_eq!((a[a_id].span.end, a[b_id].span.end), (a[c_id].span.end, a[c_id].span.end));

    // Nested single-child namespaces print collapsed in `format_ast`, except around sections or outer params.
    assert_eq!(format_ast(&parse_file("namespace A { namespace B { fn f() -> Nat { 0 } } }")),
        "namespace A::B {\n    fn f() -> Nat {\n        0\n    }\n}\n");
    let kept_outer = round_trip("namespace A<K: Ring> { namespace B { fn f(x: K) -> K { x } } }");
    assert!(format_ast(&kept_outer).starts_with("namespace A<K: Ring> {\n    namespace B {"));
    let kept_section = round_trip("section { namespace A { fn f() -> Nat { 0 } } }");
    assert!(format_ast(&kept_section).starts_with("section {\n    namespace A {"));
    let inner_section = round_trip("namespace A { section { fn f() -> Nat { 0 } } }");
    assert!(format_ast(&inner_section).starts_with("namespace A {\n    section {"));

    // Section parameters on nested namespace paths splice into members.
    let mut param = round_trip("namespace A::B<K: Ring>(x: K) { fn f() → K { x } }");
    assert!(format_ast(&param).starts_with("namespace A::B<K: Ring>(x: K) {"));
    param.splice_sections();
    assert!(param.errors.is_empty(), "{:?}", param.errors);
    let Item::Namespace(na, a_kids) = &param[param.roots[0]].kind.item else { panic!() };
    let Item::Namespace(nb, b_kids) = &param[a_kids[0]].kind.item else { panic!() };
    let Item::Fn(h, ..) = &param[b_kids[0]].kind.item else { panic!() };
    assert_eq!((param[na.kind], param[nb.kind]), ("A", "B"));
    assert_eq!(h.params.iter().map(|p| param[p.kind.name.kind]).collect::<Vec<_>>(), ["K", "x"]);

    // Refusals: `section` in any segment, malformed paths, and excessive depth.
    let too_deep = format!("namespace {} {{}}", (0..65).map(|_| "A").collect::<Vec<_>>().join("::"));
    for (bad, why) in [
        ("namespace section {}", "another name for a namespace"),
        ("namespace A::section {}", "another name for a namespace"),
        ("namespace A::B::section {}", "another name for a namespace"),
        ("namespace A:: {}", "identifier"),
        ("namespace ::A {}", "identifier"),
        ("namespace A::::B {}", "identifier"),
        ("section::A {}", "{"),
        (&too_deep, "shallower namespace"),
    ] {
        let err = parse_decl(bad).unwrap_err();
        assert!(err.expected.contains(why), "{bad}: expected {why:?}, got {:?}", err.expected);
    }
}

#[test]
fn ascription_before_lbrace_round_trips() {
    round_trip("theorem id_nil<A>(): (Nil: List<A>) = (Nil: List<A>) { Refl() }");
    round_trip("theorem empty_arrow<A>(xs: List<A>): xs = ([]: List<A>) -> xs = [] { Refl() }");
    round_trip("fn pick(b: Bool) -> Nat { if (b: Bool) { 1 } else { 0 } }");
    round_trip("fn inspect(b: Bool) -> Nat { match (b: Bool) { true => 1, false => 0 } }");
}
