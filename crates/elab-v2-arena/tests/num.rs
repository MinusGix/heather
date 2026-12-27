#![forbid(unsafe_code)]

use heather_elab_v2_arena::Module;
use heather_k1::wire;
use heather_syntax_v2::parse_file;

fn replay(src: &str) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut m = Module::default();
    let mut batch = Vec::new();
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    let bytes = wire::encode(&m.reference_batch(0, &batch).unwrap()).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
}

#[test]
fn extended_family() {
    replay("
        class ToNat<C> { toNat: C -> Nat }
        class X<C> extends ToNat<C> { Y: C -> Sort }
        class Bounded<C> extends ToNat<C> {
            fits: Nat -> Sort,
            recover: Pi(λ (n: Nat) => fits(n) -> C),
        }
        fn family<C>(d: X<C>, x: C) -> Sort { d.Y(x) }
    ");
}

#[test]
fn predecessor() {
    replay("
        fn pred(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => k } }
        theorem from_pred(n,m: Nat, h: pred(n) <= m): pred(n) <= m { by omega }
        theorem bound(n: Nat): pred(n) <= n { by omega }
    ");
}

#[test]
fn polynomial() {
    replay("
        theorem commute(x,y: Nat): x * y == y * x { by ring }
        theorem expand(x,y,z: Nat): x * (y + z) == x * y + x * z { ring() }
    ");
}

#[test]
fn linear() {
    replay("
        theorem sum(a,b,c,d: Nat,p: a <= b,q: c < d): a + c < b + d { by linarith }
        theorem scale(a,b: Nat,p: a <= b): 2 * a <= 2 * b { linarith((2,p)) }
        theorem join(a,b,c: Nat,p: a <= b,q: b < c): a < c { by linarith }
        theorem reflexive(x: Nat): x <= x { by linarith }
        theorem single(a,b: Nat,p: a <= b): a <= b { linarith() }
    ");
}

#[test]
fn reject_false_goals() {
    for src in [
        "struct Small: Sort { family: Nat -> Sort }",
        "theorem bad(x: Nat): x + 1 == x { by ring }",
        "theorem bad(x,y: Nat,p: x <= y): y <= x { by linarith }",
        "fn pred(n: Nat) -> Nat { Succ(n) } theorem bad(n: Nat): pred(n) <= n { by omega }",
        "fn pred(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => k } }
         theorem bad(n: Nat): pred(n) < n { by omega }",
    ] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}: {:?}", ast.errors);
        assert!(Module::default().extend(&ast).is_err(), "{src}");
    }
}
