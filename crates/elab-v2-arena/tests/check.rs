#![forbid(unsafe_code)]
use heather_elab_v2_arena::{Access, Module};
use heather_syntax_v2::parse_file;

#[test]
fn compare_checked_declarations() {
    let ast = parse_file(
        "fn ident(implicit A: Sort, x: A) -> A { x }
 axiom combine(x: Nat, y: Nat): Nat;
 fn lift(x: Nat) -> Nat { match x { Zero => 0, Succ(k) => ident(combine(k,x)) } }
 theorem law(x: Nat): ident(lift(x)) == lift(x) { Refl() }
 fn inc() -> Nat -> Nat { λ (x: Nat) => Succ(x) }
 fn dep() -> Pi(λ (A: Sort, x: A) => A) { λ (A: Sort, x: A) => ident(x) }
 theorem same: Id(Nat,Zero,Zero) { Refl(Zero) }",
    );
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
    // Reference declarations captured at 8b2f1bfb7 before retirement.
    use heather_k1::wire;
    let expected = wire::decode(include_bytes!("check.k1")).unwrap();
    assert_eq!(got, expected);
    let bytes = wire::encode(&got).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.len());
}

#[test]
fn failed_declaration_never_published() {
    let mut m = Module::default();
    m.extend_with(&parse_file("theorem opaque: Nat { 0 }"), drop)
        .unwrap();
    for src in [
        "theorem bad: 0 == 1 { Refl() }",
        "theorem bad: opaque == 0 { Refl() }",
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
            assert_eq!(result.unwrap_err().message, "K1 rejected declaration");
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
    assert_eq!(m.extend_with(&ast, drop).unwrap_err().message, "unsolved implicit");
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
    assert_eq!(m.extend_with(&ast, drop).unwrap_err().message, "K1 rejected declaration");
    assert_eq!(m.len(), 1);
}

fn run(src: &str) -> Result<(), String> {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
    Module::default().extend_with(&ast, drop).map_err(|e| e.message)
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
        theorem under(x: Nat): Pi(λ (i: Nat) => x == x) {
            let y = x;
            λ (i: Nat) => Refl(y)
        }
        fn result(n: Nat) -> Nat { let A = Nat; let x: A = n; x }
        theorem reduced: result(3) == 3 { Refl() }")
    .unwrap();
    assert!(run("fn bad -> Nat { let p: 1 == 2 = Refl(); 0 }").is_err());
}

#[test]
fn structs_and_dependent_projections() {
    run("struct Result(A: Sort) { value: A, below: value == value }
        fn make(n: Nat) -> Result(Nat) { Result::mk(n, Refl()) }
        fn proof(pf: Result(Nat)) -> pf.value == pf.value { pf.below }
        theorem value: make(9).value == 9 { Refl() }
        theorem computed: make(9).below == Refl(9) { Refl() }
        struct Point { value: Nat }
        theorem point: Point::mk(2).value == 2 { Refl() }
        fn unbox(p: Point) -> Nat { match p { Point::mk(x) => x } }")
    .unwrap();
}

#[test]
fn constructor_order_wildcards_and_recursion() {
    run("inductive List(A: Sort) { Nil, Cons(h: A, t: List(A)) }
        fn first(xs: List(Nat)) -> Nat { match xs { Cons(x, _) => x, Nil => 0 } }
        theorem hit: first(Cons(3,Nil)) == 3 { Refl() }
        theorem miss: first(Nil) == 0 { Refl() }")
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
        theorem chosen(): nine == 9 { Refl() }
        fn boxedNat() -> Box(Nat) { get() }
        theorem wrapped(): boxedNat == Wrap(9) { Refl() }
        fn local(inst d: D(Nat)) -> Nat { get() }
        fn select(inst d: D(Nat)) -> D(Nat) { d }
        theorem override(inst a: D(Nat), inst b: D(Nat)): select() == b { Refl() }")
    .unwrap();
}

/// The type of pairs is a part of the kernel, and its parts are smaller than it, too.
#[test]
fn instances_for_pairs() {
    run("inductive D(A: Sort) { Mk(x: A) }
        fn get(implicit A: Sort, inst d: D(A)) -> A { match d { Mk(x) => x } }
        inst fn number() -> D(Nat) { Mk(9) }
        inst fn both(implicit A: Sort, implicit B: Sort, inst c: D(A), inst d: D(B)) -> D(Sigma(λ (_: A) => B)) { Mk((get(), get())) }
        fn three -> Sigma(λ (_: Nat) => Sigma(λ (_: Nat) => Nat)) { get() }
        theorem finds: three == (9, (9, 9)) { Refl() }").unwrap();
}

/// The parts of `P -> Q` are smaller than it, so an instance can need theirs.
#[test]
fn instances_for_function_types() {
    let base = "inductive D(A: Sort) { Mk(x: A) }
        inductive Box(A: Sort) { Wrap(x: A) }
        fn get(implicit A: Sort, inst d: D(A)) -> A { match d { Mk(x) => x } }
        inst fn number() -> D(Nat) { Mk(9) }
        inst fn boxed(implicit A: Sort, inst d: D(A)) -> D(Box(A)) { Mk(Wrap(get())) }
        inst fn constant(implicit A: Sort, implicit B: Sort, inst d: D(B)) -> D(A -> B) { Mk(λ (_: A) => get()) }";
    run(&format!("{base}
        fn one(P: Sort) -> P -> Nat {{ get() }}
        theorem says(P: Sort, p: P): one(P)(p) == 9 {{ Refl() }}
        fn two(P: Sort) -> Nat -> P -> Nat {{ get() }}
        fn inside(P: Sort) -> Box(P -> Box(Nat)) {{ get() }}
        theorem finds(P: Sort): inside(P) == Wrap(λ (_: P) => Wrap(9)) {{ Refl() }}")).unwrap();
    let refused = |source: &str| run(&format!("{base} {source}")).unwrap_err();
    assert_eq!(refused("fn bad(P: Sort) -> Nat -> P { get() }"), "there is no instance of `D<Nat -> P>`");
    // This one needs a larger type each time, and the search ends all the same.
    assert_eq!(refused("inst axiom growing(implicit A: Sort, inst d: D(Nat -> A)): D(A); fn bad(P: Sort) -> P { get() }"), "there is no instance of `D<P>`");
    // It gives up at some depth, and says that this is why.
    let deep = |arrows: usize| format!("fn deep() -> {}Nat {{ get() }}", "Box(Nat) -> ".repeat(arrows));
    run(&format!("{base} {}", deep(23))).unwrap();
    let said = refused(&deep(24));
    assert!(said.starts_with("no instance of `D<Box<Nat> -> ") && said.ends_with("` was found: the search stops after 24 instances that need one another"), "{said}");
}

#[test]
fn negative_surface() {
    for src in [
        "theorem bad: 1 == 2 { Refl(1) }",
        "theorem bad: 1 == 1 { Refl(2) }",
        "struct P { x: Nat, x: Nat }",
        "struct P { x: Nat } fn bad(p: P) -> Nat { p.y }",
        "inductive Bad { Mk(f: Bad -> Nat) }",
        "inductive Bad: Sort { Mk(x: Sort) }",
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
        &parse_file("struct P { x: Nat } inductive Bad: Sort { Mk(A: Sort) }"),
        |d| {
            assert!(matches!(d, heather_elab_v2_arena::Checked::Block(_)));
            seen += 1;
        },
    );
    assert_eq!(result.unwrap_err().message, "K1 rejected block");
    assert_eq!((seen, m.len()), (1, 3));
    assert!(m.arena().decl_type(3).is_err());
    m.extend_with(
        &parse_file("inductive Bad { Mk } theorem ok: P::mk(4).x == 4 { Refl() }"),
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

#[test]
fn indexed_vector() {
    run("inductive Vec(A: Sort): Nat -> Sort {
            VNil: Vec(A, 0),
            VCons(n: Nat, x: A, tail: Vec(A, n)): Vec(A, Succ(n))
        }
        fn size(n: Nat, v: Vec(Nat,n)) -> Nat {
            match v { VNil => 0, VCons(_, _, _, ih) => Succ(ih) }
        }
        theorem index(): size(1,VCons(0,2,VNil)) == 1 { Refl() }")
    .unwrap();
    for bad in [
        "inductive V: Nat -> Sort { Nil: V(Nat) }",
        "inductive V: Nat -> Sort { Nil: V(0) } fn bad -> V(1) { Nil }",
        "inductive V(A: Sort): Nat -> Sort { Nil: V(Nat,0) }",
    ] {
        assert!(run(bad).is_err(), "{bad}");
    }
}

#[test]
fn observations() {
    run("coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
        fn from(n: Nat) -> Stream(Nat) {
            corec Stream n { tail => λ (k: Nat) => Succ(k), head => λ (k: Nat) => k }
        }
        fn observe(n: Nat) -> Nat { from(n).tail.tail.head }
        theorem open(n: Nat): observe(n) == Succ(Succ(n)) { Refl() }
        coinductive Tick(A: Sort): Nat -> Sort { value: A, next: Tick(A, 1) }
        fn ticks(A: Sort, x: A) -> Tick(A, 0) {
            corec Tick x { value => λ (i: Nat, s: A) => s, next => λ (i: Nat, s: A) => s }
        }
        fn later -> Tick(Nat, 1) { ticks(Nat, 7).next }
        theorem observeTick: later.value == 7 { Refl() }")
    .unwrap();
    assert!(
        run("coinductive T: Nat -> Sort { x: Nat } fn f -> T(0) { corec T 0 { x => λ (s: Nat) => s } }")
            .is_err()
    );
}

#[test]
fn level_inference() {
    run("fn small -> Sort(_) { Nat }
         fn large -> Sort(?u + 1) { Sort(2) }
         fn again -> Sort(3) { large }
         fn shared(A: Sort(?u)) -> Sort(1) { A }")
    .unwrap();
    assert_eq!(run("axiom missing: Sort(_);"), Err("unsolved universe".into()));
    assert_eq!(
        run("fn cycle(A: Sort(?u)) -> Sort(?u + 1) { A }"),
        Err("universe cycle".into())
    );
}

#[test]
fn kernel_input_rollback_keeps_ids() {
    let mut m = Module::default();
    let mut prefix = vec![];
    m.extend_with(
        &parse_file(
            "axiom high: Sort(7); struct P { x: Nat }
        coinductive T { head: Nat, tail: T }
        fn ticks -> T { corec T 0 { head => λ (k: Nat) => k, tail => λ (k: Nat) => Succ(k) } }
        theorem ok: ticks.tail.head == 1 { Refl() }",
        ),
        |d| prefix.push(d),
    )
    .unwrap();
    let before = m.arena().nodes().to_vec();
    for bad in [
        "theorem bad: 123 == 456 { Refl() }",
        "inductive Bad: Sort { Mk(x: Sort(5)) }",
        "coinductive Bad: Sort { x: Sort(4) }",
    ] {
        assert!(m.extend_with(&parse_file(bad), |_| panic!()).is_err());
        assert_eq!(before, m.arena().nodes());
    }
    for checked in prefix {
        if let heather_elab_v2_arena::Checked::Term(t) = checked {
            m.reference(t);
        }
    }
    m.extend_with(
        &parse_file("fn reuse -> Sort(7) { high } theorem good: P::mk(8).x == 8 { Refl() }"),
        drop,
    )
    .unwrap();
}

#[test]
fn later_argument_wakes_nonpattern() {
    run(
        "axiom choose(implicit F: Nat -> Sort, x: F(0), g: Pi(λ (n: Nat) => F(n))): Nat;
         fn ok -> Nat { choose(0, λ (n: Nat) => n) }",
    )
    .unwrap();
    assert!(
        run(
            "axiom choose(implicit F: Nat -> Sort, x: F(0), g: Pi(λ (n: Nat) => F(n))): Nat;
         fn bad -> Nat { choose(Nat, λ (n: Nat) => n) }"
        )
        .is_err()
    );
}

#[test]
fn equality_uses_carrier_universe() {
    run("fn proposition -> Sort(1) { Nat == Nat }
         fn inferred -> Sort(_) { Nat == Nat }
         fn explicit -> Sort(1) { Id(Sort, Nat, Nat) }
         fn bound(A: Sort(2), x: A) -> Sort(2) { x == x }
         axiom F(x: Nat): Sort(2);
         fn applied(x: F(0)) -> Sort(2) { x == x }
         fn functions(f: Nat -> Sort) -> Sort(1) { f == f }").unwrap();
}

#[test]
fn level_constraints_wake_across_arguments() {
    run("fn forced(A: Sort(max(?u, ?v))) -> Sort { A }
         fn later(g: Sort(?u) -> Sort(2) -> Nat, A: Sort(max(?u, 1)), B: Sort(?u)) -> Nat {
             g(A, B)
         }").unwrap();
}

#[test]
fn late_rejection_matches_uninterrupted_module() {
    let prefix: String = (0..1024)
        .map(|i| format!("fn v{i} -> Nat {{ {i} }}\n"))
        .collect();
    let mut clean = Module::default();
    clean.extend_with(&parse_file(&prefix), drop).unwrap();
    let mut m = Module::default();
    let batch = prefix + "theorem retry: v1023 == 4096 { Refl() }";
    let mut seen = 0;
    let result = m.extend_with(&parse_file(&batch), |_| seen += 1);
    assert_eq!(result.unwrap_err().message, "K1 rejected declaration");
    assert_eq!((seen, m.len()), (1024, 1024));
    assert!(m.arena().decl_type(1024).is_err());
    assert_eq!(m.arena().nodes(), clean.arena().nodes());

    let next = parse_file("fn retry -> Nat { v512 }
        theorem first: v0 == 0 { Refl() }
        theorem last: v1023 == 1023 { Refl() }
        theorem middle: retry == 512 { Refl() }");
    for module in [&mut m, &mut clean] {
        module.extend_with(&next, drop).unwrap();
        assert_eq!(module.len(), 1028);
    }
    assert_eq!(m.arena().nodes(), clean.arena().nodes());
    for i in 0..1028 {
        let expected = clean.arena().decl_type(i).unwrap();
        assert_eq!(m.arena().decl_type(i).unwrap(), expected);
    }
}

#[test]
fn beta_dependent_carrier_and_signature() {
    run("axiom get(F: Nat -> Sort): F(0);
         fn proposition -> Sort { get(λ (n: Nat) => Nat) == get(λ (n: Nat) => Nat) }
         axiom useF(F: Nat -> Sort(1)): F(0);
         axiom elem: useF(λ (n: Nat) => Nat -> Sort, 0);
         fn prop2 -> Sort { elem == elem }").unwrap();
}

#[test]
fn shifted_zero_max() {
    run("fn forced(A: Sort(max(?u + 1, ?v + 1))) -> Sort(1) { A }").unwrap();
    assert_eq!(run("fn bad(A: Sort(max(?u + 2, ?v + 1))) -> Sort(1) { A }"),
               Err("universe mismatch".into()));
}

#[test]
fn conversion_under_applications_and_binders() {
    run("fn N -> Sort { Nat }
         fn Fun -> Sort { N -> N }
         fn apply(f: Fun) -> Nat { f(0) }
         fn pred(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => k } }
         axiom P(n: Nat): Sort;
         fn cast(x: P(pred(2))) -> P(1) { x }
         fn beta(x: P((λ (n: Nat) => n)(1))) -> P(1) { x }
         fn arrow(f: Nat -> P(pred(0))) -> Nat -> P(0) { f }").unwrap();
    assert!(run("fn N -> Sort { Nat } fn bad(x: N) -> Sort { x }").is_err());
}

#[test]
fn mutual_induction_and_iota() {
    run("mutual {
            inductive Tree(A: Sort) { Node(x: A, f: Forest(A)) }
            inductive Forest(A: Sort) { Empty, More(t: Tree(A), f: Forest(A)) }
         }
         fn size(t: Tree(Nat)) -> Nat {
            match t { Empty => 0, Node(_, _, ih) => Succ(ih), More(_, _, a, _) => a }
         }
         fn count(f: Forest(Nat)) -> Nat {
            match f { Empty => 0, Node(_, _, ih) => Succ(ih), More(_, _, a, _) => a }
         }
         axiom P(n: Nat): Sort;
         fn cast(x: P(size(Node(0, More(Node(1, Empty), Empty))))) -> P(2) { x }
         fn cast2(x: P(count(More(Node(1, Empty), Empty)))) -> P(1) { x }").unwrap();
}

#[test]
fn mutual_failure_is_atomic() {
    let mut m = Module::default();
    for src in [
        "mutual { inductive T { C(f: F) } inductive F { D, D } }",
        "mutual { inductive T: Sort { C(f: F) } inductive F: Sort { D(x: Sort) } }",
        "mutual { inductive T(A: Sort) { C } inductive F { D } }",
    ] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty());
        assert!(m.extend_with(&ast, |_| panic!()).is_err());
        assert!(m.is_empty());
    }
    m.extend_with(&parse_file("mutual { inductive T { C(f: F) } inductive F { D } }"),
        |d| assert!(matches!(d, heather_elab_v2_arena::Checked::Block(b) if b.members.len() == 2))).unwrap();
    assert_eq!(m.len(), 6);
}

#[test]
fn nested_constructors() {
    run("inductive List(A: Sort) { Nil, Cons(x: A, xs: List(A)) }
         fn second(xs: List(Nat)) -> Nat {
             match xs { Nil => 0, Cons(x, Nil) => x, Cons(_, Cons(y, _)) => y }
         }
         axiom P(n: Nat): Sort;
         fn cast(x: P(second(Cons(1, Cons(2, Nil))))) -> P(2) { x }
         fn two(n: Nat) -> Nat {
             match n { Zero => 0, Succ(Zero) => 0, Succ(Succ(k)) => k }
         }
         inductive B { T, F }
         inductive Pair { Both(x: B, y: B) }
         fn both(p: Pair) -> Nat {
             match p { Both(T,T) => 1, Both(T,F) => 0, Both(F,_) => 0 }
         }
         fn other(p: Pair) -> Nat {
             match p { Both(T,T) => 1, Both(F,T) => 0, Both(_,F) => 0 }
         }").unwrap();
    for arms in ["W(T) => 0", "W(F) => 1, W(F) => 0", "W(_) => 0, W(T) => 1"] {
        assert!(run(&format!("inductive B {{ T, F }} inductive Box {{ W(b: B) }}
             fn bad(x: Box) -> Nat {{ match x {{ {arms} }} }}")).is_err());
    }
}

#[test]
fn indexed_iota_and_instance_conversion() {
    run("inductive V: Nat -> Sort {
             Nil: V(0), Push(n: Nat, tail: V(n)): V(Succ(n))
         }
         fn len(n: Nat, v: V(n)) -> Nat {
             match v { Nil => 0, Push(_, _, ih) => Succ(ih) }
         }
         axiom P(n: Nat): Sort;
         fn cast(x: P(len(1, Push(0, Nil)))) -> P(1) { x }
         fn N -> Sort { Nat }
         axiom C(A: Sort): Sort;
         inst axiom cn: C(N);
         axiom read(inst c: C(Nat)): Nat;
         fn longNameForConversion -> Nat { read() }
         fn reuse -> Nat { longNameForConversion }").unwrap();
}

#[test]
fn conversion_keeps_theorems_opaque() {
    assert_eq!(run("theorem hidden: Nat { 0 }
                    axiom P(n: Nat): Sort;
                    fn cast(x: P(hidden)) -> P(0) { x }"), Err("type mismatch".into()));
}

const VEC: &str = "inductive Vec(A: Sort): Nat -> Sort {
    Nil: Vec(A, 0), Cons(k: Nat, x: A, xs: Vec(A,k)): Vec(A, Succ(k))
}";

#[test]
fn dependent_vectors_and_impossible_minors() {
    run(&format!("{VEC}{}", r#"
        fn head(A: Sort, n: Nat, v: Vec(A,Succ(n))) -> A {
            match v { Cons(_, x, _) => x }
        }
        fn tail(A: Sort, n: Nat, v: Vec(A,Succ(n))) -> Vec(A,n) {
            match v { Cons(_, _, xs) => xs }
        }
        fn copy(n: Nat, v: Vec(Nat,n)) -> Vec(Nat,n) {
            match v { Nil => Nil, Cons(k,x,_) with (ih) => Cons(k,x,ih) }
        }
        fn singleton(x: Nat) -> Vec(Nat,1) {
            match Cons(0,x,Nil) as λ (n: Nat, v: Vec(Nat,n)) => Vec(Nat,n) {
                Nil => Nil, Cons(k,y,_,ih) => Cons(k,y,ih)
            }
        }
        theorem first: head(Nat,0,copy(1,singleton(7))) == 7 {{ Refl() }}
        theorem rest: tail(Nat,0,singleton(7)) == Nil {{ Refl() }}
    "#)).unwrap();
    for bad in [
        "fn f(n: Nat, v: Vec(Nat,n)) -> Nat { match v { Nil => 0 } }",
        "fn f(n: Nat, v: Vec(Nat,n)) -> Vec(Nat,n) {
            match v { Nil => Nil, Cons(_,_,xs) => xs }
        }",
        "fn f(n: Nat, v: Vec(Nat,Succ(n))) -> Nat { match v { Nil => 0 } }",
    ] {
        assert!(run(&format!("{VEC} {bad}")).is_err(), "{bad}");
    }
}

#[test]
fn explicit_and_inferred_motives() {
    run("axiom P(n: Nat): Sort;
         axiom base: P(0);
         axiom next(k: Nat, ih: P(k)): P(Succ(k));
         fn induction(n: Nat) -> P(n) {
             match n { Zero => base, Succ(k) with (ih) => next(k,ih) }
         }
         theorem explicit(n: Nat): Succ(n) == Succ(n) {
             match Succ(n) as λ (k: Nat) => k == k { Zero => Refl(), Succ(k) => Refl() }
         }
         fn inferred(n: Nat) -> P(n) {
             let v = match n as λ (k: Nat) => P(k) { Zero => base, Succ(k,ih) => next(k,ih) };
             v
         }
         fn inferConstant(n: Nat) -> Nat {
             let v = match n { Zero => 1, Succ(k) => k };
             v
         }
         inductive B { T, F }
         theorem byCases(b: B): b == b {
             match b { T => Refl(T), F => Refl(F) }
         }
         fn under(b: B) -> Nat -> b == b {
             match b { T => λ (n: Nat) => Refl(T), F => λ (n: Nat) => Refl(F) }
         }
         mutual { inductive E { L, Seq(s: S) } inductive S { Print(e: E) } }
         fn copy(e: E) -> E {
             match e as (λ (x: E) => E, λ (s: S) => S) {
                 L => L, Seq(_, ih) => Seq(ih), Print(_, ih) => Print(ih)
             }
         }").unwrap();
    for bad in [
        "fn f(n: Nat) -> Nat { match n as λ (k: Nat) => k == k { _ => Refl() } }",
        "fn f(n: Nat) -> n == n { match n as λ (k: Nat) => k == k { Zero => Refl(), Succ(_) => 0 } }",
        "fn f(n: Nat) -> n == n { match n { Zero => Refl(), Succ(k,ih) => ih } }",
    ] {
        assert!(run(bad).is_err(), "{bad}");
    }
}

#[test]
fn ordered_fallthrough_and_nested_coverage() {
    run("inductive List { Nil, Cons(x: Nat, xs: List) }
         inductive Box { Wrap(xs: List) }
         fn empty(b: Box) -> Nat { match b { Wrap(Nil) => 1, Wrap(_) => 0 } }
         fn pick(xs: List) -> Nat {
             match xs { Cons(h, Nil) => h, Cons(Succ(i), Cons(_, _)) => i, _ => 0 }
         }
         theorem a: empty(Wrap(Nil)) == 1 { Refl() }
         theorem b: empty(Wrap(Cons(1,Nil))) == 0 { Refl() }
         theorem c: pick(Cons(7,Nil)) == 7 { Refl() }
         theorem d: pick(Cons(7,Cons(0,Nil))) == 6 { Refl() }
         theorem e: pick(Cons(0,Cons(0,Nil))) == 0 { Refl() }
         fn pred2(n: Nat) -> Nat { match n { Succ(Succ(k)) => k, _ => 0 } }
         theorem two: pred2(6) == 4 { Refl() }").unwrap();
    for arms in ["Zero => 0, Succ(_) => 1, _ => 2", "_ => 0, Zero => 1",
                 "Succ(Zero) => 1, _ => Nat"] {
        assert!(run(&format!("fn f(n: Nat) -> Nat {{ match n {{ {arms} }} }}")).is_err());
    }
}

#[test]
fn a_failed_wildcard_arm_leaves_no_splits_for_the_next_case() {
    let src = "inductive W { A, B, C }
        theorem law(x: W, f: W → Nat): f(x) == f(x) {
            match x {
                A => Refl(),
                _ => match h: f(x) {
                    Zero => Refl(),
                    Succ(Zero) => Refl(),
                    Succ(Succ(y)) => missing,
                },
            }
        }";
    let ast = parse_file(src);
    assert!(ast.errors.is_empty());
    let err = Module::default().extend_with(&ast, drop).unwrap_err();
    let message = err.to_string();
    assert!(message.contains("`_` fails in 2 of 2 cases"), "{message}");
    for case in ["B", "C"] {
        assert!(message.contains(&format!("\n  {case}\n    unknown name `missing`")), "{message}");
    }
    run(&src.replace("missing", "Refl()")).unwrap();
}

#[test]
fn indexed_wildcards_track_use_across_all_splits() {
    let src = "inductive V: Nat -> Sort { Nil: V(0), One: V(Succ(0)) }
        inductive Box { Wrap(v: V(0)) }
        fn f(b: Box) -> Nat { match b { Wrap(Nil) => 0, Wrap(_) => 1 } }";
    for pat in ["Wrap(_)", "Wrap(One)", "_"] {
        assert_eq!(run(&src.replace("Wrap(_)", pat)), Err("duplicate arm or unreachable pattern".into()));
    }
    run(&src.replace(", Wrap(_) => 1", "")).unwrap();
    run(&src.replace("One: V(Succ(0))", "One: V(0)")).unwrap();
    run("inductive D: Nat -> Sort { Mk(i: Nat): D(i) }
         fn get(x: D(0)) -> Nat { match x { Mk(i) => i } }").unwrap();
    let mixed = "inductive D: Nat -> Sort { Z: D(0), S: D(1), Mk(i: Nat): D(i) }
        fn get(x: D(0)) -> Nat { match x { Z => 1, _ => 2 } }
        fn next(x: D(1)) -> Nat { match x { S => 3, Mk(i) => i } }
        theorem zero: get(Mk(0)) == 2 { Refl() }
        theorem one: next(Mk(1)) == 1 { Refl() }";
    run(mixed).unwrap();
    assert_eq!(run(&mixed.replace(", _ => 2", "")), Err("missing arm".into()));
    assert_eq!(run(&mixed.replace("_ => 2", "_ => Nat")), Err("type mismatch".into()));
    assert!(run("inductive D: Nat -> Sort { Mk(i: Nat): D(i) }
         fn get(x: D(0)) -> Nat { match x {} }").is_err());
}

#[test]
fn conversion_observes_only_the_requested_field() {
    let src = "coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
        fn from(n: Nat) -> Stream(Nat) {
            corec Stream n { tail => λ (k: Nat) => Succ(k), head => λ (k: Nat) => k }
        }
        axiom P(i: Nat): Sort;";
    run(&format!("{src} {}", "
        fn cast(n: Nat, x: P(from(n).tail.tail.head)) -> P(Succ(Succ(n))) { x }
        coinductive Tick(A: Sort): Nat -> Sort { value: Nat, next: Tick(A, 1), data: A }
        fn ticks(n: Nat) -> Tick(Nat,0) {
            corec Tick n { value => λ (i: Nat, s: Nat) => i, next => λ (i: Nat, s: Nat) => Succ(s),
                           data => λ (i: Nat, s: Nat) => s }
        }
        fn index(x: P(ticks(3).next.value)) -> P(1) { x }
        fn state(x: P(ticks(3).next.data)) -> P(4) { x }
        fn neutral(s: Stream(Nat), x: P(s.head)) -> P(s.head) { x }
        coinductive Reader { read: Nat -> Nat }
        fn reader -> Reader {
            corec Reader 0 { read => λ (s: Nat) => λ (n: Nat) => Succ(n) }
        }
        fn applied(n: Nat, x: P(reader.read(n))) -> P(Succ(n)) { x }")).unwrap();
    for bad in [
        "fn cast(n: Nat, x: P(from(n).tail.head)) -> P(n) { x }",
        "fn bad -> Stream(Nat) { corec Stream 0 { head => λ (s: Nat) => Nat, tail => λ (s: Nat) => s } }",
        "fn bad -> Stream(Nat) { corec Stream 0 { head => λ (s: Nat) => s, tail => λ (s: Nat) => Nat } }",
        "fn eta(s: Stream(Nat)) -> Stream(Nat) {
             corec Stream s { head => λ (x: Stream(Nat)) => x.head, tail => λ (x: Stream(Nat)) => x.tail }
         }
         axiom Q(s: Stream(Nat)): Sort;
         fn bad(s: Stream(Nat), x: Q(eta(s))) -> Q(s) { x }",
    ] {
        assert_eq!(run(&format!("{src} {bad}")), Err("type mismatch".into()), "{bad}");
    }
}

#[test]
fn mutual_fields_shadow_family_names() {
    assert_eq!(run("mutual { inductive T { C(F: Nat, x: F) } inductive F { D } }"),
               Err("expected type".into()));
    run("mutual { inductive T(F: Sort) { C(x: F) } inductive F(A: Sort) { D } }
         fn wrap -> T(Nat) { C(0) }").unwrap();
}

#[test]
fn higher_order_assignment_unfolds_endo() {
    run("fn Endo -> Sort { Nat -> Nat }
         axiom choose(implicit f: Endo, g: Pi(λ (n: Nat) => f(n) == n)): Nat;
         fn ok -> Nat { choose(λ (n: Nat) => Refl(n)) }").unwrap();
}

#[test]
fn invalid_defaults_publish_nothing() {
    let mut m = Module::default();
    let before = m.arena().nodes().len();
    for src in ["fn bad(x: Nat := Nat) -> Nat { x }",
                "fn bad(x: Nat := y, y: Nat := 0) -> Nat { x }",
                "axiom bad(h: 0 == 1 := Refl()): Nat;"] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty());
        assert!(m.extend_with(&ast, |_| panic!("published {src}")).is_err());
        assert!(m.is_empty());
        assert_eq!(m.arena().nodes().len(), before);
    }
    m.extend_with(&parse_file("axiom first: Nat; axiom bad: Nat;"), drop).unwrap();
}

#[test]
fn nat_binders_ignore_unrelated_constructors() {
    run("inductive Flag { Off, On }
         inductive B { T, F }
         fn predecessor(n: Nat) -> Nat { match n { Zero => 0, Succ(Off) => Off } }
         fn reverse(n: Nat) -> Nat { match n { Succ(T) => T, Zero => 0 } }
         theorem a: predecessor(7) == 6 { Refl() }
         theorem b: reverse(5) == 4 { Refl() }").unwrap();
}

#[test]
fn nested_patterns_use_normalized_field_carrier() {
    run("inductive Flag { Off, On }
         fn Alias -> Sort { Flag }
         inductive Box { Wrap(f: Alias) }
         inductive Other { T }
         fn unwrap(b: Box) -> Flag { match b { Wrap(T) => T } }
         theorem unwrapped: unwrap(Wrap(On)) == On { Refl() }
         fn read(b: Box) -> Nat { match b { Wrap(Off) => 0, Wrap(On) => 1 } }
         theorem a: read(Wrap(On)) == 1 { Refl() }
         fn small(n: Nat) -> Nat {
             match n { Zero => 1, Succ(Zero) => 0, Succ(Succ(Off)) => Off }
         }
         theorem b: small(1) == 0 { Refl() }
         theorem c: small(5) == 3 { Refl() }").unwrap();
    assert_eq!(run("fn bad(n: Nat) -> Nat { match n { Zero => 0, Succ(Zero) => 0 } }"),
               Err("missing arm".into()));
}

#[test]
fn unresolved_field_rejects_constructor_names() {
    for name in ["Zero", "Succ", "Off"] {
        let src = format!("inductive Flag {{ Off, On }}
            inductive Box(A: Sort) {{ Wrap(x: A) }}
            axiom mystery(implicit A: Sort): Box(A);
            fn bad -> Nat {{ match mystery() {{ Wrap({name}) => {name} }} }}");
        assert_eq!(run(&src),
                   Err("ambiguous constructor pattern: specify the field type or rename the binder".into()),
                   "{name}");
    }
}

#[test]
fn unresolved_field_infers_binder_type() {
    run("inductive Box(A: Sort) { Wrap(x: A) }
         axiom mystery(implicit A: Sort): Box(A);
         axiom other: Nat;
         fn unwrap -> Nat { match mystery() { Wrap(x) => x } }
         fn shadow -> Nat { match mystery() { Wrap(other) => other } }").unwrap();
}

#[test]
fn boxed_nat_binds_unrelated_constructor() {
    run("inductive Flag { Off, On }
         inductive Box(A: Sort) { Wrap(x: A) }
         fn unwrap(b: Box(Nat)) -> Nat { match b { Wrap(Off) => Off } }
         theorem check: unwrap(Wrap(7)) == 7 { Refl() }").unwrap();
}

#[test]
fn boxed_nat_zero_requires_succ() {
    assert_eq!(run("inductive Box(A: Sort) { Wrap(x: A) }
         fn bad(b: Box(Nat)) -> Nat { match b { Wrap(Zero) => 0 } }"),
               Err("missing arm".into()));
}

#[test]
fn ih_names_always_bind() {
    run("inductive Flag { Off, On }
         fn f(n: Nat) -> Nat { match n { Zero => 1, Succ(_,Zero) => Zero } }
         fn g(n: Nat) -> Nat { match n { Zero => 2, Succ(_) with (Off) => Off } }
         theorem a: f(3) == 1 { Refl() }
         theorem b: g(3) == 2 { Refl() }").unwrap();
}

#[test]
fn nat_predecessor_cannot_bind_constructor() {
    for pat in ["Succ", "Succ(a,b,c)", "Zero(a)"] {
        let src = format!("inductive B {{ T, F }}
            fn bad(n: Nat) -> Nat {{ match n {{ Zero => 0, Succ({pat}) => 1 }} }}");
        assert!(run(&src).is_err(), "{src}");
    }
}

#[test]
fn nat_match_succ_first() {
    run("fn pred(n: Nat) -> Nat { match n { Succ(k) => k, Zero => 0 } }
         theorem base: pred(0) == 0 { Refl() }
         theorem step: pred(8) == 7 { Refl() }").unwrap();
}

#[test]
fn nat_literal_radices_and_overflow() {
    run("theorem hex: 0xF_f == 255 { Refl() }
         theorem bin: 0b1010_0101 == 165 { Refl() }
         theorem oct: 0o7_77 == 511 { Refl() }
         theorem maxNat: 0XFFFF_FFFF_FFFF_FFFF == 18_446_744_073_709_551_615 { Refl() }").unwrap();
    run("theorem past: 0x1_0000_0000_0000_0000 == 18_446_744_073_709_551_616 { Refl() }
         theorem next: 0x1_0000_0000_0000_0000 == Succ(0xFFFF_FFFF_FFFF_FFFF) { Refl() }").unwrap();
    assert_eq!(run("theorem off: 0x1_0000_0000_0000_0000 == 0xFFFF_FFFF_FFFF_FFFF { Refl() }"),
        Err("K1 rejected declaration".into()));
    let long = "9".repeat(20_001);
    assert_eq!(run(&format!("fn bad -> Nat {{ {long} }}")), Err("Nat literal overflow".into()));
    // Patterns still need a machine word.
    assert_eq!(run("fn bad(n: Nat) -> Nat { match n { 18_446_744_073_709_551_616 => 1, _ => 0 } }"),
        Err("Nat literal overflow".into()));
}

#[test]
fn dependent_field_patterns_refine_or_reject() {
    let prelude = "inductive B { F, T }
        fn pick(n: Nat) -> Sort { match n { Zero => B, Succ(_) => Nat } }
        inductive W { Wrap(n: Nat, x: pick(n)) }";
    let f = format!("{prelude}
        fn f(w: W) -> Nat {{ match w {{ Wrap(Zero, F) => 0, _ => 1 }} }}");
    use heather_k1::{Node, wire};
    let src = format!("{f}
        fn probe -> Nat {{ f(Wrap(Zero, T)) }}
        theorem hit: f(Wrap(Zero, F)) == 0 {{ Refl() }}
        theorem miss: f(Wrap(Zero, T)) == 1 {{ Refl() }}
        theorem other: f(Wrap(1, 2)) == 1 {{ Refl() }}");
    let mut module = Module::default();
    let mut batch = vec![];
    let ast = parse_file(&src);
    assert!(ast.errors.is_empty());
    module.extend_with(&ast, |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&module.reference_batch(0, &batch).unwrap()).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let probe = Node::Const(module.lookup("probe").unwrap(), vec![]).expr();
    assert_eq!(*env.whnf(0, &probe, 100_000).unwrap(), Node::NatLit(1));
    assert!(run(&format!("{f} theorem wrong: f(Wrap(Zero, T)) == 0 {{ Refl() }}")).is_err());
    assert!(run(&format!("{prelude}
        fn bad(w: W) -> Nat {{ match w {{ Wrap(_, F) => 0, _ => 1 }} }}"))
        .unwrap_err().contains("ambiguous constructor"));
}

#[test]
fn literal_tests_are_nat_only_and_ordered() {
    run("fn pick(n: Nat) -> Nat { match n { 2 => 5, 0 => 7, _ => 9 } }
         theorem a: pick(2) == 5 { Refl() }
         theorem b: pick(0) == 7 { Refl() }
         theorem c: pick(1) == 9 { Refl() }
         theorem d: pick(3) == 9 { Refl() }").unwrap();
    assert!(run("inductive B { F, T }
        fn bad(b: B) -> Nat { match b { 0 => 0, _ => 1 } }").is_err());
}

#[test]
fn oversized_literal_pattern_exhausts_depth_safely() {
    assert!(run("fn bad(n: Nat) -> Nat { match n { 100000 => 1, _ => 0 } }").is_err());
}

fn check_nat_probes(src: &str, probes: &[(&str, u64)]) {
    use heather_k1::{Node, wire};
    let mut module = Module::default();
    let mut batch = vec![];
    module.extend_with(&parse_file(src), |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&module.reference_batch(0, &batch).unwrap()).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    for &(name, expected) in probes {
        let probe = Node::Const(module.lookup(name).unwrap(), vec![]).expr();
        let value = env.whnf(0, &probe, 100_000).unwrap();
        assert!(env.def_eq(0, &value, &Node::NatLit(expected).expr(), 100_000).unwrap(),
            "{name} evaluated to {value:?}, expected {expected}");
    }
}

#[test]
fn recursive_calls_use_the_current_parent() {
    check_nat_probes("
        fn f(n: Nat, x: Nat) -> Nat { match n { Zero => n, Succ(k) => f(k, x) } }
        fn g(n: Nat, x: Nat) -> Nat {
            match n generalizing (x) { Zero => x, Succ(k) => g(k, n) }
        }
        fn h(n: Nat, x: Nat) -> Nat { match n { Zero => x, Succ(k) => h(k, n) } }
        fn fast -> Nat { f(2, 7) }
        fn explicit -> Nat { g(2, 7) }
        fn automatic -> Nat { h(2, 7) }
    ", &[("fast", 0), ("explicit", 1), ("automatic", 1)]);
}

#[test]
fn a_recursive_arm_may_name_the_matched_value() {
    for general in ["", " generalizing (x)"] {
        run(&format!("inductive L {{ Nil, Cons(n: Nat, tail: L) }}
            fn last(xs: L, x: L) -> L {{
                match xs{general} {{ Nil => xs, Cons(_, tail) => last(tail, x) }}
            }}
            theorem at_nil(x: L): last(Nil, x) == Nil {{ Refl() }}
            theorem at_cons(n: Nat, xs, x: L): last(Cons(n, xs), x) == last(xs, x) {{ Refl() }}")).unwrap();
    }
    run("inductive L { Nil, Cons(n: Nat, tail: L) }
        fn tails(xs: L, n: Nat) -> L { match xs { Nil => Nil, Cons(0, tail) => xs, Cons(_, tail) => tails(tail, n) } }
        theorem whole(xs: L, n: Nat): tails(Cons(0, xs), n) == Cons(0, xs) { Refl() }").unwrap();
}

#[test]
fn nested_patterns_specialize_before_dependent_siblings() {
    check_nat_probes("
        inductive B { F, T }
        fn pick(n: Nat) -> Sort {
            match n { Zero => Nat, Succ(k) => match k { Zero => B, Succ(_) => Nat } }
        }
        inductive W { Wrap(n: Nat, x: pick(n)) }
        fn test(w: W) -> Nat { match w { Wrap(Succ(Zero), F) => 0, _ => 1 } }
        fn hit -> Nat { test(Wrap(Succ(Zero), F)) }
        fn miss -> Nat { test(Wrap(Succ(Zero), T)) }
    ", &[("hit", 0), ("miss", 1)]);
}

#[test]
fn interned_axioms_keep_their_own_universe_arity() {
    use heather_elab_v2_arena::Checked;
    use heather_k1::Decl;
    let mut module = Module::with_interning(true);
    let mut batch = vec![];
    module.extend_with(&parse_file("axiom a: Nat; axiom b.[u]: Nat;"), |d| batch.push(d)).unwrap();
    let arities: Vec<_> = batch.into_iter().map(|d| {
        let Checked::Term(t) = d else { panic!() };
        let Decl::Axiom { univ_params, .. } = module.reference(t) else { panic!() };
        univ_params
    }).collect();
    assert_eq!(arities, [0, 1]);
}

#[test]
fn recursive_domains_use_the_child() {
    assert_eq!(run("fn bad(n: Nat, p: n == n) -> Nat {
        match n { Zero => 0, Succ(k) => bad(k, p) }
    }").unwrap_err(), "type mismatch");
    check_nat_probes("
        fn good(n: Nat, p: n == n) -> Nat {
            match n { Zero => 0, Succ(k) => Succ(good(k, Refl())) }
        }
        fn result -> Nat { good(3, Refl()) }
    ", &[("result", 3)]);
}

#[test]
fn recursive_fixed_argument_wrappers() {
    let source = |arg: &str| format!("
        fn f(n: Nat, x: Nat, p: x == x) -> Nat {{
            match n {{ Zero => x, Succ(k) => f(k, {arg}, p) }}
        }}
        fn result -> Nat {{ f(2, 7, Refl()) }}
    ");
    for arg in ["x", "(x)", "((x))", "{ (x) }"] {
        check_nat_probes(&source(arg), &[("result", 7)]);
    }
    // `p` is about `x`, and the call needs a proof about `Succ(x)`.
    assert_eq!(run(&source("Succ(x)")).unwrap_err(), "type mismatch");
}

#[test]
fn recursive_shadowed_accumulator() {
    check_nat_probes("
        fn f(n: Nat, x: Nat) -> Nat { match n { Zero => x, Succ(x) => f(n := x, x := x) } }
        fn g(n: Nat, x: Nat) -> Nat { match n { Zero => x, Succ(k) => g(n := k, x := k) } }
        fn h(n: Nat, x: Nat) -> Nat {
            match n { Zero => x, Succ(k) => { let x := Succ(k); h(k, x := x) } }
        }
        fn shadowed -> Nat { f(3, 7) }
        fn renamed -> Nat { g(3, 7) }
        fn base -> Nat { f(0, 7) }
        fn local -> Nat { h(3, 7) }
    ", &[("shadowed", 0), ("renamed", 0), ("base", 7), ("local", 1)]);
    let duplicate = "fn f(n: Nat, x: Nat) -> Nat {
        match n { Zero => x, Succ(x, x) => f(n := x, x := x) }
    }";
    assert_eq!(run(duplicate).unwrap_err(), "duplicate binder");
}

#[test]
fn recursive_argument_order() {
    for (args, error) in [
        ("7, n := k", "duplicate argument"),
        ("n := k, 7", "positional argument after named argument"),
    ] {
        let src = format!("fn f(n: Nat, x: Nat) -> Nat {{
            match n {{ Zero => x, Succ(k) => f({args}) }}
        }}");
        assert_eq!(run(&src).unwrap_err(), error);
    }
}

#[test]
fn recursive_names_and_defaults() {
    check_nat_probes("
        fn f(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(f(n := k)) } }
        fn g(n: Nat, x: Nat := Succ(n)) -> Nat {
            match n { Zero => x, Succ(k) => g(k) }
        }
        fn h(n: Nat, x: Nat) -> Nat {
            match n { Zero => x, Succ(k) => h(x := Succ(x), n := k) }
        }
        fn named -> Nat { f(2) }
        fn omitted -> Nat { g(2, 7) }
        fn reordered -> Nat { h(2, 7) }
    ", &[("named", 2), ("omitted", 1), ("reordered", 9)]);
    for (args, error) in [
        ("unknown := k", "there is no parameter `unknown` here. If this argument is an equation, write it in parentheses: `(unknown = …)`"),
        ("n := k, n := k", "duplicate argument"),
        ("n := Nat", "type mismatch"),
    ] {
        let src = format!("fn f(n: Nat) -> Nat {{
            match n {{ Zero => 0, Succ(k) => f({args}) }}
        }}");
        assert_eq!(run(&src).unwrap_err(), error);
    }
}

#[test]
fn recursive_match_under_groups_and_empty_blocks() {
    check_nat_probes("
        fn f(n: Nat) -> Nat { (match n { Zero => 0, Succ(k) => f(k) }) }
        fn g(n: Nat) -> Nat { (({ ({ match n { Zero => 1, Succ(k) => g(k) } }) })) }
        fn single -> Nat { f(2) }
        fn nested -> Nat { g(2) }
    ", &[("single", 0), ("nested", 1)]);
}

#[test]
fn linked_operators_use_dictionary_search() {
    for op in ["+", "-", "*", "<", "<=", "=="] {
        let mut m = Module::default();
        let src = format!("class Pick(A: Sort) {{ pick: A -> A -> A }}
            designation {op} := Pick::pick;");
        m.extend(&parse_file(&src)).unwrap();
        let call = format!("fn chosen -> Nat {{ 2 {op} 3 }}");
        let err = m.extend(&parse_file(&call)).unwrap_err();
        assert!(err.message.contains("no instance"), "{err:?}");
        assert!(m.registry_reads().classes.contains("Pick"));
        m.extend(&parse_file("inst fn left -> Pick(Nat) { Pick::mk(λ (x: Nat, y: Nat) => x) }")).unwrap();
        m.extend(&parse_file(&call)).unwrap();
        m.extend(&parse_file("theorem ok: Id(Nat, chosen, 2) { Refl() }")).unwrap();
        let delta = m.registry_delta();
        assert_eq!(delta.designations[0].method_sym, "Pick::pick");
        assert_eq!(delta.instances[0].heads, ["Nat"]);
        assert_eq!(delta.instances[0].specificity, 1);
    }
}

#[test]
fn registry_directives_require_checked_targets() {
    let mut m = Module::default();
    for bad in ["register native missing;", "designation + := Missing::add;",
        "class D { x: Nat } designation + := D::missing;"] {
        assert!(m.extend(&parse_file(bad)).is_err());
    }
    assert!(m.registry_delta().is_empty());
    m.extend(&parse_file("axiom rule1: Nat; register native rule1;")).unwrap();
    let (delta, reads) = m.take_registry();
    assert!(reads.is_empty());
    assert_eq!(delta.entries[0].decl_id, m.lookup("rule1").unwrap());
    assert_eq!(delta.entries[0].head, "rule1");
    assert!(m.registry_delta().is_empty());
}

#[test]
fn nominal_eta_matches_and_projects_without_recursors() {
    use heather_k1::{Kind, wire};
    let ast = parse_file("
        struct D(A: Sort) { x: A, p: x == x }
        theorem eta(s: D(Nat)): s == D::mk(s.x, s.p) { Refl() }
        theorem eta_fn(f: Nat -> D(Nat)): f == (λ (n: Nat) => D::mk(f(n).x, f(n).p)) { Refl() }
        fn proof(s: D(Nat)) -> s.x == s.x { match s { D::mk(x, p) => p } }
        theorem compute: proof(D::mk(2, Refl())) == Refl(2) { Refl() }
        struct Nothing {}
        theorem empty(a: Nothing, b: Nothing): a == b { Refl() }
        struct Proofs { a: Unit, b: Squash(Nat), c: SEq(Nat, 0, 0), d: Nothing }
        theorem irr(a: Proofs, b: Proofs): a == b { Refl() }
    ");
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut m = Module::default();
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&m.reference_batch(0, &batch).unwrap()).unwrap();
    let env = wire::replay(&bytes, Default::default()).unwrap();
    assert_eq!(env.len(), m.len());
    assert!(matches!(env.decl(3).unwrap().kind, Kind::StructProj { field: 1, .. }));
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Rec { .. })));
    assert_eq!(k1_arena::replay(&bytes, Default::default()).unwrap().0, env.len());
    for src in [
        "struct P { x: Nat } theorem bad(a: P, b: P): a == b { Refl() }",
        "inductive P { mk(x: Nat) } theorem bad(a: P): a == P::mk(0) { Refl() }",
        "struct Loop { next: Loop }",
    ] {
        assert!(Module::default().extend(&parse_file(src)).is_err());
    }
}

#[test]
fn owner_and_import_scope() {
    let defs = parse_file("priv fn hidden -> Nat { 0 } interface fn value -> Nat { 0 }");
    let law = parse_file("theorem law: value == hidden { Refl() }");
    let mut owner = Module::default();
    owner.extend(&defs).unwrap();
    owner.extend(&law).unwrap();

    let mut importer = Module::default();
    importer.extend(&defs).unwrap();
    importer.import_scope(|id| if id == 0 { Access::Private } else { Access::Open });
    assert_eq!(importer.lookup("hidden"), None);
    assert_eq!(importer.lookup("value"), Some(1));
    importer.extend(&parse_file("theorem ok: value == value { Refl() }")).unwrap();
    importer.import_scope(|_| Access::Open);
    assert_eq!(importer.lookup("hidden"), Some(0));
}
