use heather_elab_v2::elaborate;
use heather_syntax_v2::{format_ast, parse_file};

#[test]
fn generic_scopes() {
    let src = r#"
        fn id<A>(x: A) -> A { x }
        fn high -> Sort { id<Sort>(Nat) }
        fn inferred -> Nat { id(0) }
        fn partial<A>({x: A}, h: x = x) -> A { x }
        fn usePartial -> Nat { partial<Nat>(x = 0, Refl()) }
        namespace Foo {
            struct Box<A> { value: A }
            inductive List<A> { nil, cons(x: A, xs: List<A>) }
            coinductive Stream<A> { head: A, tail: Stream<A> }
            fn id<A: Sort>(x: A) -> A { x }
            namespace Bar {
                fn make(x: Nat) -> Box<Nat> { MkBox(id<Nat>(x)) }
                fn list -> List<Box<Nat>> { cons(make(0), List::nil) }
            }
        }
        fn use -> Nat { Foo::Bar::make(0).value }
        fn empty -> Foo::List<Nat> { Foo::List::nil }
        fn size(xs: Foo::List<Nat>) -> Nat {
            match xs { Foo::nil => 0, Foo::List::cons(_, tail) => Succ(size(tail)) }
        }
    "#;
    for input in [src, &format_ast(&parse_file(src))] {
        let m = elaborate(input).unwrap();
        assert!(m.lookup("Foo::Bar::list").is_some());
        assert!(m.lookup("list").is_none());
        assert_eq!(
            m.env().decl(m.lookup("id").unwrap()).unwrap().univ_params,
            1
        );
    }
}

#[test]
fn goals() {
    let src = r#"
        theorem refl<A>(x: A): x = x { Refl() }
        theorem eq(x, y: Nat, h: x = y): x = y { by rw(h) }
        axiom f: Nat -> Nat;
        theorem use({x, y: Nat}, h: f(x) = y): f(x) = y { by simp(h) }
        theorem t(x: Nat): x = x {
            have h: x = x := Refl();
            let k: x = x := h;
            let z = k;
            z
        }
        theorem mixed(x: Nat): x = x = Refl();
        theorem old(x: Nat): x == x = Refl();
        theorem poly<A>(x: A): x = x { by simp }
        theorem bare(x: Nat): x = x { by simp }
    "#;
    elaborate(src).unwrap();
    elaborate(&format_ast(&parse_file(src))).unwrap();
}

#[test]
fn scopes_and_levels_are_independent() {
    let m = elaborate(
        "
        fn constrained<A>(x: A) -> Sort { A }
        fn first<A,B>(x: A, y: B) -> A { x }
        fn high -> Sort { first<Sort,Nat>(Nat,0) }
        namespace M { axiom n: Nat; }
        namespace M { namespace N { fn get -> Nat { n } } }
        namespace N { axiom n: Unit; }
    ",
    )
    .unwrap();
    for (name, n) in [("first", 2), ("constrained", 0)] {
        assert_eq!(
            m.env().decl(m.lookup(name).unwrap()).unwrap().univ_params,
            n
        );
    }
    assert!(m.lookup("n").is_none());
    assert_ne!(m.lookup("N::n"), m.lookup("M::n"));
    for src in [
        "namespace N { axiom x: Nat; } fn test -> Nat { x }",
        "namespace N { axiom x: Nat; } namespace N { axiom x: Nat; }",
        "namespace M { inductive T { c } } namespace N { inductive T { c } }
         fn test(t: M::T) -> Nat { match t { N::c => 0 } }",
        "fn f<A: Sort>(x: A) -> A { x } fn bad -> Sort { f<Sort>(Nat) }",
    ] {
        assert!(elaborate(src).is_err(), "{src}");
    }
}
