#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

fn check(src: &str) -> Module {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut m = Module::default();
    m.extend(&ast).unwrap();
    m
}

#[test]
fn deep_telescope() {
    for n in [80, 150] {
        let params = (0..n).map(|i| format!("x{i}: Nat")).collect::<Vec<_>>().join(", ");
        check(&format!("theorem deep({params}): x0 == x0 {{ Refl() }}"));
    }
}

#[test]
fn qualified_header_scope() {
    let m = check("fn A::x -> Nat { 2 } fn A::B::f -> Nat { x }
        fn B::f -> Nat { A::B::f } fn f -> Nat { B::f }");
    assert_eq!(m.lookup("A::B::f"), Some(1));
    assert_eq!(m.lookup("f"), Some(3));
}

#[test]
fn parent_evidence() {
    check("
        class ToNat<C> { toNat: C -> Nat }
        class X<C> extends ToNat<C> as base { y: C }
        fn read<C>(inst d: ToNat<C>, c: C) -> Nat { d.toNat(c) }
        fn inherited<C>(inst d: X<C>, c: C) -> Nat { read(c) }
        fn direct<C>(d: X<C>, c: C) -> Nat { d.toNat(c) }
        fn parent<C>(d: X<C>) -> ToNat<C> { d }
        instance ToNat<Nat> { toNat := λ (n: Nat) => n }
        instance X<Nat> { y := 1 }
        theorem inherited_nat: inherited(2) == 2 { Refl() }
    ");
}

#[test]
fn operator_prelude() {
    check(&format!("{}{}", heather_elab_v2_arena::OPERATOR_PRELUDE, "
        instance Not(Nat) { not := λ (n: Nat) => Succ(n) }
        instance And(Nat) { and := λ (a: Nat, b: Nat) => a }
        instance Or(Nat) { or := λ (a: Nat, b: Nat) => b }
        instance Ord(Nat) { le := λ (a: Nat, b: Nat) => a == b }
        theorem choice: ((!1 && 3) || 4) <= 4 { Refl() }
    "));
}

#[test]
fn arithmetic_dispatch() {
    check("
        theorem unique(x,y: Nat, p,q: x <= y): p == q { by le_unique() }
        theorem unique_auto(x,y: Nat, p,q: x <= y): p == q { by omega() }
        theorem cut(x,y: Nat, p: x <= y): x <= y + 2 { by cutsat(x <= y + 1) }
        inductive Int { OfNat(n: Nat), NegSucc(n: Nat) }
        fn pos(a: Int) -> Nat { match a { OfNat(n) => n, NegSucc(_) => 0 } }
        fn neg(a: Int) -> Nat { match a { OfNat(_) => 0, NegSucc(n) => Succ(n) } }
        fn Int::Le(a,b: Int) -> Sort { pos(a) + neg(b) <= pos(b) + neg(a) }
        theorem int_ring(a,b: Nat): OfNat(a*b) == OfNat(b*a) { by ring() }
        theorem trans(a,b,c: Int, p: Int::Le(a,b), q: Int::Le(b,c)): Int::Le(a,c) { by omega() }
        theorem refl(a: Int): Int::Le(a,a) { by linarith() }
    ");
}

#[test]
fn rat_dispatch() {
    check("
        inductive Int { OfNat(n: Nat), NegSucc(n: Nat) }
        fn Int::neg_of_nat(n: Nat) -> Int { match n { Zero => OfNat(0), Succ(k) => NegSucc(k) } }
        struct Rat { num: Int, denominator_index: Nat }
        theorem init(x: Nat): x * x == x * x { by ring() }
        fn cross(x,y: Rat) -> Int {
            match x.num {
                OfNat(n) => OfNat(n * Succ(y.denominator_index)),
                NegSucc(k) => Int::neg_of_nat(Succ(k) * Succ(y.denominator_index)),
            }
        }
        fn Rat::Same(x,y: Rat) -> Sort { cross(x,y) == cross(y,x) }
        theorem fraction(x: Nat): Rat::Same(Rat::mk(OfNat(x),0), Rat::mk(OfNat(x + x),1)) { by ring() }
    ");
}

#[test]
fn scale_chain() {
    let mut ps = vec!["x0: Nat".to_owned()];
    ps.extend((0..39).map(|i| format!("z{i}: Nat")));
    ps.extend((0..20).map(|i| format!("x{}: Nat,h{i}: x{i} == x{}", i+1, i+1)));
    let rules = (0..20).map(|i| format!("h{i}")).collect::<Vec<_>>();
    check(&format!("theorem big({}): x0 == x20 {{ let z0: Nat = x0; by rw({}) }}",
        ps.join(","), rules.join(",")));
}

#[test]
fn closed_kernel_depth_boundary() {
    let params = (0..160).map(|i| format!("x{i}: Nat")).collect::<Vec<_>>().join(", ");
    let src = format!("theorem deep({params}): x0 == x0 {{ Refl() }}");
    let mut m = Module::default();
    let error = m.extend(&parse_file(&src)).unwrap_err();
    assert_eq!(error.message, "K1 depth limit exceeded checking declaration");
    assert!(error.is_resource_error());
    assert!(m.is_empty());
    m.extend(&parse_file("fn recovered -> Nat { 0 }")).unwrap();
}
