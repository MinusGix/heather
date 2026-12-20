use heather_elab_v2::elaborate;

#[test]
fn stuck_let_and_recursive_suffix() {
    elaborate(r#"
        theorem stuck(x: Nat): (match x { Zero => 0, Succ(i) => i }) == (match x { Zero => 0, Succ(i) => i }) {
            let y = x;
            Refl(match y { Zero => 0, Succ(i) => i })
        }
        theorem under(x: Nat): (match x { Zero => x, Succ(i) => x }) == (match x { Zero => x, Succ(i) => x }) {
            let z = x;
            let y = z;
            Refl(match x { Zero => y, Succ(i) => y })
        }
        fn f(n: Nat, implicit k: Nat) -> Nat -> Nat {
            match n { Zero => |x: Nat| x, Succ(i) => |x: Nat| f(i, k) }
        }
        fn full(n: Nat, implicit k: Nat) -> Nat -> Nat {
            match n { Zero => |x: Nat| x, Succ(i) => full(i, k) }
        }
        theorem kept: @full(1, 7, 3) == 3 = Refl();
        theorem applied: @f(1, 7, 3) == 7 = Refl();
    "#).unwrap();
}

fn good(src: &str) {
    elaborate(src).unwrap_or_else(|e| panic!("{} at {}",e.message,&src[e.span.start as usize..e.span.end as usize]));
}

fn bad(src: &str, message: &str) {
    let e = elaborate(src).unwrap_err();
    assert!(e.message.contains(message),"{src}: {e:?}");
}

#[test]
fn columns_and_fold_results() {
    good(r#"
        fn pred2(n: Nat) -> Nat { match n { Succ(Succ(k)) => k, _ => 0 } }
        theorem two: pred2(6) == 4 = Refl();
        theorem one: pred2(1) == 0 = Refl();
        inductive List { Nil, Cons(h: Nat, t: List) }
        fn singleton(xs: List) -> Nat {
            match xs { Cons(h, Nil) => h, Cons(Succ(i), Cons(_, _)) => i, _ => 0 }
        }
        theorem head: singleton(Cons(7, Nil)) == 7 = Refl();
        theorem many: singleton(Cons(7, Cons(0, Nil))) == 6 = Refl();
        inductive H { Leaf, HBin(op: Nat, a: H, b: H) }
        fn depth(x: H) -> Nat {
            match x { Leaf => 0, HBin(op, _, _) with (l, r) => Succ(l) }
        }
        theorem bin: depth(HBin(0, Leaf, Leaf)) == 1 = Refl();
    "#);
    for (arms, msg) in [
        ("Zero => bad, Succ() with (h) => 0","field pattern arity"),
        ("Zero => bad, Succ(i) with () => 0","IH arity"),
        ("Zero => 0, Succ(Succ(k)) => k","missing arm Zero inside Succ"),
        ("_ => 0, Zero => 1","wildcard must be final"),
        ("Zero => 0, Succ(_) => 1, _ => 2","unreachable"),
        ("Zero => 0, Succ(Succ(k)) => f(k), _ => 0","direct child"),
    ] {
        bad(&format!("fn f(n: Nat) -> Nat {{ match n {{ {arms} }} }}"),msg);
    }
}

#[test]
fn generalized_telescope() {
    let prefix = r#"
        inductive V: Nat -> Sort { Nil: V(0), Cons(i: Nat, t: V(i)): V(Succ(i)) }
    "#;
    good(&format!("{prefix}{}", r#"
        fn second(n: Nat, x: V(n), y: V(n)) -> V(n) {
            match x generalizing (y) { Nil => y, Cons(_, _) => y }
        }
        fn proof(n: Nat, x: V(n), y: V(n), z: y == y) -> y == y {
            match x generalizing (z, y) { Nil => z, Cons(_, _) => z }
        }
        fn copy(n: Nat, x: V(n), y: V(n)) -> V(n) {
            match x generalizing (y) { Nil => y, Cons(i, t) with (ih) => Cons(i, ih(t)) }
        }
        theorem folded: copy(1, Cons(0, Nil), Cons(0, Nil)) == Cons(0, Nil) = Refl();
        theorem once: second(0, Nil, Nil) == Nil = Refl();
        fn indexed(x: V(0)) -> Nat { match x { _ => 1 } }
        theorem reachable: indexed(Nil) == 1 = Refl();
    "#));
    for (names,msg) in [("z","missing dependency y"),("a","unknown generalizing"),("y,y","duplicate")] {
        bad(&format!("{prefix} fn f(n: Nat, x: V(n), y: V(n), z: y == y) -> y == y {{
            match x generalizing ({names}) {{ _ => z }}
        }}"),msg);
    }
}

#[test]
fn dependent_struct_projections() {
    good(r#"
        struct Result(A: Sort) { value: A, below: value == value }
        fn make(n: Nat) -> Result(Nat) { MkResult(n, Refl()) }
        fn proof(pf: Result(Nat)) -> pf.value == pf.value { pf.below }
        theorem value: make(9).value == 9 = Refl();
        theorem computed: make(9).below == Refl(9) = Refl();
        struct Point { value: Nat }
        theorem point: MkPoint(2).value == 2 = Refl();
        fn unbox(p: Point) -> Nat { match p { MkPoint(x) => x } }
    "#);
    bad("struct P { x: Nat, x: Nat }","duplicate field");
    bad("struct P { x: Nat } fn g(p: P) -> Nat { p.g() }","unknown observation");
}

#[test]
fn stuck_path_and_squash() {
    good(r#"
        theorem path(x: Nat, p: x == x):
            J(|z: Nat, q: x == z| Nat, x, p) == J(|z: Nat, q: x == z| Nat, x, p) {
            let y = x;
            Refl(J(|z: Nat, q: x == z| Nat, y, p))
        }
        theorem packed(x: Nat, p: Squash(Nat)):
            ElimSquash(|s: Squash(Nat)| Nat, |z: Nat| MkSquash(x), p) ==
            ElimSquash(|s: Squash(Nat)| Nat, |z: Nat| MkSquash(x), p) {
            let y = x;
            Refl(ElimSquash(|s: Squash(Nat)| Nat, |z: Nat| MkSquash(y), p))
        }
    "#);
}

#[test]
fn nested_indexed_wildcard_is_unreachable() {
    let src = r#"
        inductive V: Nat -> Sort { Nil: V(0), One: V(Succ(0)) }
        inductive Box { Wrap(v: V(0)) }
        fn f(b: Box) -> Nat { match b { Wrap(Nil) => 0, Wrap(_) => 1 } }
    "#;
    let e = elaborate(src).unwrap_err();
    assert!(e.message.contains("unreachable"), "{e:?}");
    assert!(src[e.span.start as usize..].starts_with("Wrap(_)"));
    bad(&src.replace("Wrap(_)","Wrap(One)"),"unreachable");
    good(&src.replace(", Wrap(_) => 1",""));
    good(r#"
        inductive D: Nat -> Sort { Mk(i: Nat): D(i) }
        fn get(x: D(0)) -> Nat { match x { Mk(i) => i } }
    "#);
}

#[test]
fn recursive_retry_preserves_argument_error() {
    let src = "fn f(implicit k: Nat, n: Nat) -> Nat { match n { Zero => 0, Succ(i) => f(k, ()) } }";
    let e = elaborate(src).unwrap_err();
    assert!(e.message.contains("type mismatch"), "{e:?}");
    assert_eq!(&src[e.span.start as usize..e.span.end as usize], "()");
}

#[test]
fn binary_refl() {
    let binary = include_str!("../../k1-corpus/corpus/binary.hthr");
    good(&format!("{binary}
        theorem sixDigits: encode(63) == One(One(One(One(One(One(End)))))) = Refl();
        theorem decode63: value(encode(63)) == 63 = Refl();
        theorem countSix: count(63) == One(One(One(One(One(One(End)))))) = Refl();
        theorem decode127: value(encode(127)) == 127 = Refl();
        theorem agree63: encode(63) == count(63) = Refl();
        theorem agree127: encode(127) == count(127) = Refl();
        theorem agree255: encode(255) == count(255) = Refl();"));
}

#[test]
fn qualified_constructor_alias_rejects_collisions_in_both_orders() {
    bad("inductive T { C } namespace T { axiom C: Nat; }", "duplicate global");
    bad("namespace T { axiom C: Nat; } inductive T { C }", "duplicate global");
}

#[test]
fn family_namespace_allows_noncolliding_helpers() {
    good("
        inductive T { C }
        namespace T { fn helper(x: T) -> T { x } }
        fn use -> T { T::helper(T::C) }
    ");
}

#[test]
fn field_shadows_uniform_parameter() {
    heather_elab_v2::elaborate("struct R<A> { A: Nat } fn make() -> R<Nat> { MkR<Nat>(A := 1) }
        fn inferred() -> R<Nat> { MkR(A := 2) }
        theorem value: make().A == 1 = Refl();").unwrap();
}

#[test]
fn occupied_parameter_disambiguates_record_field() {
    heather_elab_v2::elaborate("struct R<A> { A: Nat }
        fn f -> R<Nat> { R<Nat> { A: 1 } }
        theorem value: f.A == 1 = Refl();
        fn alias -> Sort { R { A: Nat } }
        fn plain -> alias { f }").unwrap();
    for literal in ["R<Nat> { A: Nat }","R<Nat> { A: 1, A: 2 }","R { A: Nat }"] {
        let src = format!("struct R<A> {{ A: Nat }} fn f -> R<Nat> {{ {literal} }}");
        assert!(heather_elab_v2::elaborate(&src).is_err(),"{src}");
    }
}
