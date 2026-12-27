#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

fn extend(module: &mut Module, src: &str) -> Result<(), String> {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    module.extend_with(&ast, drop).map_err(|e| e.message)
}

#[test]
fn shadowable_aliases_and_proof_first_transport() {
    extend(
        &mut Module::default(),
        "
        fn id_type(A: Type) -> Sort { A }
        fn local(Type: Nat) -> Nat { Type }
        fn Type() -> Nat { 1 }
        theorem global: Type == 1 { Refl() }
        theorem transport(x, y: Nat, p: x = y): x = y {
            j(p, λ z q => x = z, Refl())
        }
        fn j(x: Nat) -> Nat { x }
        theorem shadow: j(1) = 1 { Refl() }
    ",
    )
    .unwrap();
}

#[test]
fn defaults_capture_only_the_declaration_prefix() {
    let mut module = Module::default();
    extend(
        &mut module,
        "
        namespace N {
            fn seed -> Nat { 7 }
            fn pick(x: Nat := seed, y: Nat := Succ(x), z: Nat := y) -> Nat { z }
            fn same<A>(x: A, y: A := x, h: x = x := Refl()) -> A { y }
            fn apply(x: Nat, f: Nat -> Nat := λ y => x) -> Nat { f(0) }
        }
        struct Box(A: Sort := Nat) { value: A }
        axiom get(n: Nat := 1): Nat;
    ",
    )
    .unwrap();
    extend(
        &mut module,
        "
        theorem scoped(seed: Nat): N::pick() = 8 { Refl() }
        theorem skip: N::pick(y := 4) = 4 { Refl() }
        theorem override: N::pick(0, z := 9) = 9 { Refl() }
        theorem generic(x: Nat): N::same<Nat>(x) = x { Refl() }
        theorem capture(x: Nat): N::apply(x) = x { Refl() }
        fn reference -> Nat -> Nat -> Nat -> Nat { N::pick }
        fn boxed -> Box() { Box::mk(7) }
        theorem use_get: get() = get(1) { Refl() }
    ",
    )
    .unwrap();
    let before = module.len();
    for value in ["x", "later", "bad()", "()", "_"] {
        let src = format!("fn bad(x: Nat := {value}, later: Nat := 0) -> Nat {{ x }}");
        assert!(extend(&mut module, &src).is_err());
        assert_eq!(module.len(), before);
    }
}

#[test]
fn fields_and_methods() {
    extend(
        &mut Module::default(),
        "
        namespace N {
            struct Box { get: Nat → Nat }
            namespace Box {
                fn zero(b: Box, n: Nat) -> Nat { 0 }
                fn read(b: Box, n: Nat := 1) -> Nat { b.get(n) }
            }
        }
        theorem read: N::Box::mk(λ n => n).read() = 1 { Refl() }
        theorem named: N::Box::mk(λ n => n).read(n := 2) = 2 { Refl() }
        inductive Option<A> { None, Some(v: A) }
        namespace Option {
            fn fallback<A>(o: Option<A>, e: A) → A {
                match o { None => e, Some(v) => v }
            }
        }
        theorem method: N::Box::mk(λ n => n).zero(2) = 0 { Refl() }
        theorem picked: Some(3).fallback(2) = 3 { Refl() }
    ",
    )
    .unwrap();
}

#[test]
fn named_fields_follow_the_uniform_prefix() {
    let mut module = Module::default();
    extend(
        &mut module,
        "
        inductive Data<A> { Build(left: A, right: Nat) }
        struct Row<A> { value: A, proof: value = value }
        fn data() -> Data<Nat> { Build(right := 2, left := 1) }
        fn row() -> Row<Nat> { Row::mk(proof := Refl(), value := 2) }
        fn legacy() -> Row<Nat> { Row(proof := Refl(), value := 2) }
        struct D(A: Sort) { x: A }
        fn typed -> D(A := Nat) { D(x := 1) }
        fn explicit -> D(Nat) { D::mk(x := 1, A := Nat) }
    ",
    )
    .unwrap();
    for args in ["x := 1, x := 2", "x := 1, y := 2", "A := Unit, x := 1", "0, x := 2"] {
        assert!(extend(&mut module, &format!("fn bad -> D(Nat) {{ D::mk({args}) }}")).is_err());
    }
}

#[test]
fn generated_names_and_diagnostics() {
    extend(
        &mut Module::default(),
        "
        namespace M {
            fn Concat(a, b: Nat) -> Nat { a }
            fn Array<A, n: Nat> -> Sort { A }
            fn AnonCtor(x: Nat) -> Nat { x }
            fn Same(x, y: Nat) -> Sort { x == y }
            fn Not(P: Sort) -> Sort { P -> Empty }
            namespace Inner {
                fn v -> [Nat; 1] { ⟨3 ++ 4⟩ }
                theorem equal: v ≈ 3 { Refl() }
                fn negate(p: ¬Empty) -> Empty -> Empty { p }
            }
        }
        fn local(Concat: Nat -> Nat -> Nat) -> Nat { 1 ++ 2 }
    ",
    )
    .unwrap();
    for (expr, head, form) in [
        ("0 ++ 1", "std::data::list::list", "++"),
        ("[Nat; 1]", "std::data::vec::array", "[A; n]"),
        ("⟨0⟩", "one constructor", "⟨…⟩"),
        ("0 ≈ 1", "Same", "≈"),
        ("¬Empty", "Not", "¬"),
    ] {
        let src = format!("fn f -> Nat {{ {expr} }}");
        let err = extend(&mut Module::default(), &src).unwrap_err();
        assert!(err.contains(head) && err.contains(form), "{err}");
    }
}

#[test]
fn structural_calls_require_a_child_and_allow_a_changing_prefix() {
    let mut module = Module::default();
    extend(&mut module, "inductive Chain { End, Link(tail: Chain) }").unwrap();
    for args in ["n, xs", "Succ(n), xs", "tail", "n, tail, n"] {
        let src = format!(
            "fn first(n: Nat, xs: Chain) -> Nat {{
            match xs {{ End => n, Link(tail) => first({args}) }}
        }}"
        );
        assert!(extend(&mut module, &src).is_err());
    }
    extend(
        &mut module,
        "
        fn count(n: Nat, xs: Chain) -> Nat {
            match xs { End => n, Link(tail) => count(Succ(n), tail) }
        }
        theorem counted: count(3, Link(Link(End))) == 5 { Refl() }
        fn first(n: Nat, xs: Chain) -> Nat {
            match xs { End => n, Link(tail) => first(n, tail) }
        }
        theorem computed: first(3, Link(Link(End))) = 3 {
            let x := 3;
            have proof: x = 3 := Refl();
            proof
        }
    ",
    )
    .unwrap();
}

#[test]
fn failed_default_leaves_checked_prefix_and_restores_namespace() {
    let mut module = Module::default();
    let src = "namespace N {
        fn seed -> Nat { 7 }
        struct Bad(h: 0 = 1 := Refl()) { n: Nat }
    }";
    assert!(extend(&mut module, src).is_err());
    assert_eq!(module.len(), 1);
    extend(
        &mut module,
        "
        fn seed -> Nat { 9 }
        namespace N { struct Bad(n: Nat := seed) { value: Nat } }
        fn item -> N::Bad() { N::Bad::mk(n := 7, value := 0) }
    ",
    )
    .unwrap();
}

#[test]
fn namespaced_field_patterns_are_not_catch_alls() {
    let prefix = "namespace N {
        inductive B { F, T }
        inductive W { Wrap(b: B) }
        fn f(w: W) -> Nat { match w { Wrap(F) => 0";
    let bad = format!("{prefix} }} }} }}");
    assert_eq!(extend(&mut Module::default(), &bad).unwrap_err(), "missing arm");
    let good = format!("{prefix}, Wrap(T) => 1 }} }}
        theorem second: f(Wrap(T)) == 1 {{ Refl() }} }}");
    extend(&mut Module::default(), &good).unwrap();
    extend(&mut Module::default(), "
        inductive Other { F }
        namespace N {
            inductive B { F, T }
            fn Alias -> Sort { B }
            inductive W { Wrap(b: Alias) }
            namespace Inner {
                fn f(w: W) -> Nat { match w { Wrap(F) => 0, Wrap(T) => 1 } }
            }
        }
    ").unwrap();
}

#[test]
fn motive_uses_the_carrier_universe() {
    extend(&mut Module::default(), "
        inductive B { F, T }
        fn choose(b: B) -> Sort { match b as λ (x: B) => Sort { F => Nat, T => Unit } }
        fn higher(A: Sort(1), a: A, b: B) -> A {
            match b as λ (x: B) => A { F => a, T => a }
        }
        fn inferred(A: Sort(1), a: A, b: B) -> A { match b { F => a, T => a } }
    ").unwrap();
}

#[test]
fn occupied_uniform_parameter_selects_record_field() {
    extend(&mut Module::default(), "
        struct R<A> { A: Nat }
        fn f -> R<Nat> { R<Nat> { A: 1 } }
        theorem value: f.A == 1 { Refl() }
        fn alias -> Sort { R { A: Nat } }
        fn plain -> alias { f }
    ").unwrap();
    for literal in ["R<Nat> { A: Nat }", "R<Nat> { A: 1, A: 2 }", "R { A: Nat }"] {
        let src = format!("struct R<A> {{ A: Nat }} fn f -> R<Nat> {{ {literal} }}");
        assert!(extend(&mut Module::default(), &src).is_err(), "{src}");
    }
}

#[test]
fn refl_shorthand_respects_declaration_scope() {
    extend(&mut Module::default(), "
        fn Refl() -> Nat { 7 }
        fn f(p: Nat := Refl()) -> Nat { Refl() }
    ").unwrap();
    for src in [
        "fn Refl() -> Nat { 7 } fn f(p: 0 == 0 := Refl()) -> Nat { 1 }",
        "namespace N { fn Refl() -> Nat { 7 } theorem bad: 0 == 0 { Refl() } }",
        "fn f(Refl: Nat, p: 0 == 0 := Refl()) -> Nat { 1 }",
        "theorem bad: 0 == 0 { let Refl = 7; Refl() }",
    ] {
        assert!(extend(&mut Module::default(), src).is_err(), "{src}");
    }
}

#[test]
fn recursive_counter_can_precede_fixed_or_changing_parameters() {
    extend(&mut Module::default(), "
        fn iterate(n: Nat, x: Nat) -> Nat {
            match (n) { Zero => x, Succ(k) => Succ(iterate(k, x)) }
        }
        theorem steps: iterate(2, 3) == 5 { Refl() }
        fn accumulate(n: Nat, x: Nat) -> Nat {
            match n { Zero => x, Succ(k) => accumulate(k, Succ(x)) }
        }
        fn replace(n: Nat, x: Nat) -> Nat {
            match n { Zero => x, Succ(k) => replace(k, k) }
        }
        theorem accumulated: accumulate(2, 3) == 5 { Refl() }
        theorem replaced: replace(2, 3) == 0 { Refl() }
    ").unwrap();
    for args in ["Succ(k), x", "n, k", "k, Succ(x), x"] {
        let src = format!("fn bad(n: Nat, x: Nat) -> Nat {{
            match n {{ Zero => x, Succ(k) => bad({args}) }}
        }}");
        assert!(extend(&mut Module::default(), &src).is_err());
    }
}

// A driver goes through a file one declaration at a time, in one syntax tree.
// Each expansion of a class bound has to be gone before the next declaration,
// also after an error.
#[test]
fn bounds_leave_the_syntax_as_it_was() {
    let src = "class Op<A> { op: A -> A -> A, comm: Pi(λ (x: A, y: A) => op(x, y) == op(y, x)) }
        namespace N { theorem one<K: Op>(a, b: K): K.op(a, b) == K.op(b, a) { K.comm(a, b) } }
        theorem bad<K: Op>(a, b: K): K.op(a, b) == a { K.comm(a, b) }
        fn two<K: Op, L: Op>(a: K, b: L) -> L { L.op(b, b) }";
    let mut ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let before = format!("{ast:?}");
    let mut m = Module::default();
    let mut failed = vec![];
    for (i, root) in std::mem::take(&mut ast.roots).into_iter().enumerate() {
        ast.roots.push(root);
        if m.extend_in_place(&mut ast, drop).is_err() { failed.push(i); }
        ast.roots.clear();
    }
    assert_eq!(failed, [2]);
    ast.roots = parse_file(src).roots;
    assert_eq!(format!("{ast:?}"), before);
}
