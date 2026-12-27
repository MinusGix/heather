//! Which functions come with an equation `f_eq`, by their text alone.
use heather_syntax_v2::{DeclId, parse_file};

fn has_equation(source: &str) -> bool {
    let ast = parse_file(source);
    assert!(ast.errors.is_empty(), "{source}\n{:?}", ast.errors);
    let ids = (0..ast.decls.len() as u32).map(DeclId);
    ids.filter(|&id| ast.has_equation(id)).count() != 0
}

#[test]
fn a_call_on_no_part_needs_a_number() {
    for source in [
        "fn f(n: ℕ) → ℕ { if 0 < n { f(n / 2) } else { 0 } }",
        "fn f(n: ℕ) → ℕ { f(n) }",
        "fn f(n: ℕ) → ℕ decreases n { match n { 0 => 0, k + 1 => f(k) } }",
        "fn gcd(a, b: ℕ) → ℕ { if b = 0 { a } else { gcd(b, a % b) } }",
        // One call of two isn't on a part.
        "fn f(n: ℕ) → ℕ { match n { 0 => 0, Succ(k) => f(k) + f(k / 2) } }",
        // The part is put back.
        "fn f(n: ℕ) → ℕ { match n { 0 => 0, Succ(k) => f(Succ(k)) } }",
        "fn f(xs, ys: L) → L { match (xs, ys) { (Cons(a, r), z) => f(z, r), _ => ys } }",
        // By its longer name, and in a namespace.
        "fn T::f(n: ℕ) → ℕ { T::f(n - 2) }",
        "namespace T { fn f(n: ℕ) → ℕ { f(n - 2) } }",
        "namespace A::B { fn f(n: ℕ) → ℕ { A::B::f(n - 2) } }",
        "namespace A::B { fn f(n: ℕ) → ℕ { B::f(n - 2) } }",
    ] { assert!(has_equation(source), "{source}"); }
}

#[test]
fn a_call_on_a_part_needs_none() {
    for source in [
        "fn f(n: ℕ) → ℕ { n + 1 }",
        "fn f(n: ℕ) → ℕ { match n { 0 => 0, k + 1 => f(k) } }",
        "fn f(n: ℕ) → ℕ { let y := 1; y + match n { 0 => 0, Succ(k) => { let j := k; f(j) } } }",
        "fn f(n: ℕ) → ℕ { match n { Succ(Succ(k)) => f(k) + f(Succ(k)), _ => 0 } }",
        "fn f(xs, ys: L) → L { match (xs, ys) { (Cons(a, r), Cons(b, s)) => f(xs, s), _ => ys } }",
        "fn f(b: ℕ, t: T) → ℕ { match t { Node(l, r) => f(f(b, l), r), Leaf => b } }",
        // Another function, a parameter of that name, and one that is passed on.
        "fn T::f(n: ℕ) → ℕ { U::f(n / 2) }",
        "namespace A::B { fn f(n: ℕ) → ℕ { C::B::f(n / 2) } }",
        "namespace A::B { fn f(n: ℕ) → ℕ { B::A::f(n / 2) } }",
        "fn f(f: ℕ → ℕ) → ℕ { f(3) }",
        "fn f(t: T) → ℕ { sum(map(f, children(t))) }",
        // A theorem is one declaration in any case.
        "theorem f(n: ℕ): n = n decreases n { f(n / 2) }",
        "theorem f(n: ℕ): n = n { f(n / 2) }",
        // `≈` is the `Same` that was there before.
        "fn H::Same(x, y: H) → Sort { x.re ≈ y.re ∧ x.im ≈ y.im }",
    ] { assert!(!has_equation(source), "{source}"); }
}
