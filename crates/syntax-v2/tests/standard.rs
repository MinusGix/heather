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
        instance<A> ExactClone<List<A>> requires c: Clone<A> { clone := |xs: List<A>| xs }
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
fn actions_inside_expressions_print_where_they_stand() {
    let a = round_trip("
        fn f -> M { let x = g((<- a), (<- b(<- c))); <- d(x); if (<- e).on { h(<- i) } else { j }; k(|y| l((<- m(y)))) }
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
