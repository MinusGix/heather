#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

#[test]
fn compare_checked_declarations() {
    let ast = parse_file(
        "fn ident(implicit A: Sort, x: A) -> A { x }
 axiom combine(x: Nat, y: Nat): Nat;
 fn lift(x: Nat) -> Nat { match x { Zero => 0, Succ(k) => ident(combine(k,x)) } }
 theorem law(x: Nat): ident(lift(x)) == lift(x) = Refl();
 fn inc() -> Nat -> Nat { |x: Nat| Succ(x) }
 fn dep() -> Pi(|A: Sort, x: A| A) { |A: Sort, x: A| ident(x) }
 theorem same: Id(Nat,Zero,Zero) = Refl(Zero);",
    );
    let mut expected = vec![];
    heather_elab_v2::Module::default()
        .extend_with(&ast, |d| expected.push(d))
        .unwrap();
    let mut got = vec![];
    let mut module = Module::default();
    module.extend_with(&ast, |d| got.push(d)).unwrap();
    let got: Vec<_> = got
        .into_iter()
        .map(|d| match d {
            heather_elab_v2_arena::Checked::Term(d) => module.reference(d),
            _ => panic!(),
        })
        .collect();
    assert_eq!(got, expected);
}

#[test]
fn failed_declaration_never_published() {
    let mut m = Module::default();
    m.extend_with(&parse_file("theorem opaque: Nat = 0;"), drop)
        .unwrap();
    for src in [
        "theorem bad: 0 == 1 = Refl();",
        "theorem bad: opaque == 0 = Refl();",
        "fn bad(x: Nat) -> Nat { Nat }",
        "fn bad(x: Nat) -> Nat { unknown(x) }",
        "axiom bad: Zero;",
        "fn bad(x: Nat) -> Nat { match x { Zero => 0, Zero => 1 } }",
        "axiom opaque: Nat;",
    ] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}");
        let result = m.extend_with(&ast, |_| panic!("published {src}"));
        assert!(result.is_err(), "{src}");
        if src.starts_with("theorem") {
            assert_eq!(result, Err("K1 rejected declaration"));
        }
        assert_eq!(m.len(), 1);
    }
    m.extend_with(&parse_file("fn bad() -> Nat { opaque }"), drop)
        .unwrap();
    assert_eq!(m.len(), 2);
}

#[test]
fn unresolved_implicits_fail() {
    let mut m = Module::default();
    let ast = parse_file("axiom forget(implicit A: Sort): Nat; fn useIt() -> Nat { forget() }");
    assert_eq!(m.extend_with(&ast, drop), Err("unsolved implicit"));
    assert_eq!(m.len(), 1);
}

#[test]
fn kernel_checks_inferred_implicit_domains() {
    // Solving A := Sort would make the result fit, but Sort : Sort 1.
    let ast = parse_file(
        "fn ident(implicit A: Sort, x: A) -> A { x }
                          fn bad() -> Sort { ident(Nat) }",
    );
    let mut m = Module::default();
    assert_eq!(m.extend_with(&ast, drop), Err("K1 rejected declaration"));
    assert_eq!(m.len(), 1);
}

fn run(src: &str) -> Result<(), &'static str> {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
    Module::default().extend_with(&ast, drop)
}

#[test]
fn let_values_survive_shadowing_and_binders() {
    run("theorem chain(x: Nat): x == x {
            let y = x;
            let z = y;
            let y = Succ(z);
            let p: y == Succ(x) = Refl(y);
            Refl(z)
        }
        theorem under(x: Nat): Pi(|i: Nat| x == x) {
            let y = x;
            |i: Nat| Refl(y)
        }
        fn result(n: Nat) -> Nat { let A = Nat; let x: A = n; x }
        theorem reduced: result(3) == 3 = Refl();")
    .unwrap();
    assert!(run("fn bad -> Nat { let p: 1 == 2 = Refl(); 0 }").is_err());
}

#[test]
fn structs_and_dependent_projections() {
    run("struct Result(A: Sort) { value: A, below: value == value }
        fn make(n: Nat) -> Result(Nat) { MkResult(n, Refl()) }
        fn proof(pf: Result(Nat)) -> pf.value == pf.value { pf.below }
        theorem value: make(9).value == 9 = Refl();
        theorem computed: make(9).below == Refl(9) = Refl();
        struct Point { value: Nat }
        theorem point: MkPoint(2).value == 2 = Refl();
        fn unbox(p: Point) -> Nat { match p { MkPoint(x) => x } }")
    .unwrap();
}

#[test]
fn constructor_order_wildcards_and_recursion() {
    run("inductive List(A: Sort) { Nil, Cons(h: A, t: List(A)) }
        fn first(xs: List(Nat)) -> Nat { match xs { Cons(x, _) => x, Nil => 0 } }
        theorem hit: first(Cons(3,Nil)) == 3 = Refl();
        theorem miss: first(Nil) == 0 = Refl();")
    .unwrap();
}

#[test]
fn newest_local_and_global_backtracking() {
    run("inductive D(A: Sort) { Mk(x: A) }
        inductive Box(A: Sort) { Wrap(x: A) }
        inst fn old() -> D(Nat) { Mk(3) }
        inst fn base() -> D(Nat) { Mk(9) }
        inst fn boxed(implicit A: Sort, inst d: D(A)) -> D(Box(A)) {
            match d { Mk(x) => Mk(Wrap(x)) }
        }
        inst axiom growing(implicit A: Sort, inst d: D(Box(A))): D(A);
        inst axiom incomplete(implicit A: Sort): D(Nat);
        inst axiom cycle(inst d: D(Nat)): D(Nat);
        fn get(implicit A: Sort, inst d: D(A)) -> A { match d { Mk(x) => x } }
        fn nine() -> Nat { get() }
        theorem chosen(): nine == 9 = Refl();
        fn boxedNat() -> Box(Nat) { get() }
        theorem wrapped(): boxedNat == Wrap(9) = Refl();
        fn local(inst d: D(Nat)) -> Nat { get() }
        fn select(inst d: D(Nat)) -> D(Nat) { d }
        theorem override(inst a: D(Nat), inst b: D(Nat)): select() == b = Refl();")
    .unwrap();
}

#[test]
fn negative_surface() {
    for src in [
        "theorem bad: 1 == 2 = Refl(1);",
        "theorem bad: 1 == 1 = Refl(2);",
        "struct P { x: Nat, x: Nat }",
        "struct P { x: Nat } fn bad(p: P) -> Nat { p.y }",
        "inductive Bad { Mk(f: Bad -> Nat) }",
        "inductive Bad { Mk(x: Sort) }",
        "inductive B { T, F } fn bad(b: B) -> Nat { match b { T => 0 } }",
        "inductive B { T, F } fn bad(b: B) -> Nat { match b { T => 0, T => 1 } }",
        "inductive B { T, F } fn bad(b: B) -> Nat { match b { T(x) => x, F => 0 } }",
        "inductive B { T, F } fn bad(b: B) -> Nat { match b { T => T, F => 0 } }",
        "axiom D(A: Sort): Sort; inst axiom cycle(inst d: D(Nat)): D(Nat); axiom read(inst d: D(Nat)): Nat; fn bad -> Nat { read() }",
    ] {
        assert!(run(src).is_err(), "{src}")
    }
}

#[test]
fn block_failure_preserves_checked_prefix() {
    let mut m = Module::default();
    let mut seen = 0;
    let result = m.extend_with(
        &parse_file("struct P { x: Nat } inductive Bad { Mk(A: Sort) }"),
        |d| {
            assert!(matches!(d, heather_elab_v2_arena::Checked::Block(_)));
            seen += 1;
        },
    );
    assert_eq!(result, Err("K1 rejected block"));
    assert_eq!((seen, m.len()), (1, 3));
    assert!(m.arena().decl_type(3).is_err());
    m.extend_with(
        &parse_file("inductive Bad { Mk } theorem ok: MkP(4).x == 4 = Refl();"),
        drop,
    )
    .unwrap();
    assert_eq!(m.len(), 7);
}

#[test]
fn diamond_with_shared_leaf() {
    run("axiom Leaf(a: Nat, b: Nat): Sort;
         axiom Left(i: Nat): Sort;
         axiom Right(i: Nat): Sort;
         axiom Top(i: Nat): Sort;
         inst axiom hit: Leaf(0,1);
         inst axiom miss: Leaf(0,2);
         inst axiom left(implicit i: Nat, inst d: Leaf(0,i)): Left(i);
         inst axiom right(implicit i: Nat, inst d: Leaf(0,i)): Right(i);
         inst axiom top(implicit i: Nat, inst a: Left(i), inst b: Right(i)): Top(i);
         axiom read(i: Nat, inst d: Top(i)): Nat;
         fn query -> Nat { read(1) }")
    .unwrap();
}
