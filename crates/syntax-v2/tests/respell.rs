//! What `scripts/respell` writes for each old spelling. It goes away with the script, after the pass
//! (docs/library/spelling-pass.md).
#[allow(dead_code)]
#[path = "../examples/respell.rs"]
mod respell;

/// The old text, the new one, and no change the second time.
fn becomes(old: &str, new: &str) {
    let without = respell::SHORTER.map(str::to_owned);
    let write = |text: &str| respell::rewritten(text, &without, &Default::default());
    assert_eq!(write(old).trim(), new, "from {old}");
    assert_eq!(write(new).trim(), new, "a second time");
}

#[test]
fn lists_and_patterns() {
    becomes("fn f(x: List<Nat>) → List<Nat> { Cons(1, x) }", "fn f(x: List<ℕ>) → List<ℕ> { [1, ..x] }");
    becomes("fn f(x: List<Nat>) → List<Nat> { Cons(1, Cons(2, x ++ Nil)) }", "fn f(x: List<ℕ>) → List<ℕ> { [1, 2, ..x ++ []] }");
    becomes("fn f(x: ℕ) → List<List<ℕ>> { Cons(Cons(x, Nil), Nil) }", "fn f(x: ℕ) → List<List<ℕ>> { [[x]] }");
    // The type is written, so it stays.
    becomes("fn f → List<ℕ> { Nil<ℕ> }", "fn f → List<ℕ> { Nil<ℕ> }");
    becomes("fn f(x: List<ℕ>) → ℕ { match x { Nil => 0, Cons(Zero, Nil) => 1, Cons(Succ(m), Cons(_, y)) => m, Cons(_, _) => 2 } }",
        "fn f(x: List<ℕ>) → ℕ {\n    match x {\n        [] => 0,\n        [0] => 1,\n        [m + 1, _, ..y] => m,\n        [_, .._] => 2,\n    }\n}");
}

#[test]
fn tests() {
    becomes("fn f(x, y: Bool) → Bool { Bool::and(x, Bool::or(y, Bool::not(Bool::and(y, x)))) }", "fn f(x, y: Bool) → Bool { x && (y || ! (y && x)) }");
    becomes("fn f(x: Bool, m: ℕ) → Bool { Bool::or(Bool::and(x, m == 3), x) }", "fn f(x: Bool, m: ℕ) → Bool { x && m == 3 || x }");
    // A claim about a test with `&&` keeps `= true`, since `∧` is another one.
    becomes("theorem t(x, y: Bool, h: Bool::and(x, y) == true): f(x) = true { p }", "theorem t(x, y: Bool, h: (x && y) = true): f(x) { p }");
    // Another term.
    becomes("fn f(c: Bool) → ℕ { Bool::select(c, 1, 2) }", "fn f(c: Bool) → ℕ { Bool::select(c, 1, 2) }");
}

#[test]
fn iff() {
    becomes("theorem t<P>: Iff<P, P> { iff_refl() }", "theorem t<P>: P ↔ P { Iff::refl }");
    becomes("theorem t<P>: Iff::<P, P> { iff_refl<P>() }", "theorem t<P>: P ↔ P { Iff::refl<P> }");
    becomes("theorem t<P, Q>(h: Iff<P, Q>, k: Iff<Q, P>): Iff<P, P> { iff_sym(iff_trans(h, k)) }", "theorem t<P, Q>(h: P ↔ Q, k: Q ↔ P): P ↔ P { h.trans(k).symm }");
    // Nothing can be asked of a proof that waits for its goal.
    becomes("theorem t<P>(h: P ↔ P): P ↔ P { iff_trans(by simp, h) }", "theorem t<P>(h: P ↔ P): P ↔ P { Iff::trans(by simp, h) }");
}

#[test]
fn claims() {
    becomes("theorem t<A>(h: And<P, Or<Q, R>>): Pi(|x: Nat| x < 3 → g(x) == true) = |x| k;", "theorem t<A>(h: P ∧ (Q ∨ R)): ∀ x < 3, g(x) { λ x => k }");
    becomes("fn f(x: Pair<Nat, Nat>) → Sort { Exists<Nat>(|n| n == x.fst) }", "fn f(x: ℕ × ℕ) → Sort { ∃ n: ℕ, n = x.fst }");
}

/// The same for `scripts/respell --shorten`.
fn shortens(old: &str, new: &str) {
    let without = respell::SPELLING.map(str::to_owned);
    let mut known = respell::Library::default();
    known.implicit = respell::listed("# a table\na::b\tN::le_trans\tn\t9\t1\na::b\tN::le_trans\tm\n");
    let write = |text: &str| respell::rewritten(text, &without, &known);
    assert_eq!(write(old).trim(), new, "from {old}");
    assert_eq!(write(new).trim(), new, "a second time");
}

#[test]
fn names_of_implicit_parameters() {
    shortens("theorem t: P { N::le_trans(n := _, m := 3, h, k) }", "theorem t: P { N::le_trans(h, k) }");
    shortens("theorem t: P { le_trans(h, n := g(λ(x: ℕ) => x), k := 2, m := (1, (2, 3)),) }", "theorem t: P { le_trans(h, k := 2) }");
    shortens("theorem t: P { h.le_trans(n := _).symm.trans(le_trans(n := _, m := x)(k)) }", "theorem t: P { h.le_trans.symm.trans(le_trans(k)) }");
    shortens("theorem t: P { le_refl(n := 3).trans(le_trans(le_trans(n := _, h), n := _)) }", "theorem t: P { le_refl(n := 3).trans(le_trans(le_trans(h))) }");
}

#[test]
fn types_of_parameters() {
    shortens("theorem t: P { f(λ(x: ℕ) => x, λ(x, y: ℕ, z: List<ℕ>) => z, λ x (y: ℕ) => y) }", "theorem t: P { f(λ x => x, λ x y z => z, λ x y => y) }");
    // A claim says what is known here.
    shortens("theorem t: P { f(λ(x: ℕ, h: x < 3, y: ℕ) => g(h, y)) }", "theorem t: P { f(λ x (h: x < 3) y => g(h, y)) }");
    shortens("theorem t: P { f(λ(x, y: ℕ, h, k: x < y) => h) }", "theorem t: P { f(λ x y (h, k: x < y) => h) }");
    shortens("theorem t: P { f(λ(h: x = y) => h, λ { n: ℕ } (x: ℕ) => x) }", "theorem t: P { f(λ(h: x = y) => h, λ { n: ℕ } x => x) }");
    shortens("theorem t: P { J(λ(y: ℕ, e: x = y) => f(λ(e: x = y) => y), p, h) }", "theorem t: P { J(λ y e => f(λ(e: x = y) => y), p, h) }");
    // A type can have a λ and a tuple in it, which go with it.
    shortens("theorem t: P { f(λ(x: G(λ(y: ℕ) => y, (1, (2, 3))), h: x = λ(z: ℕ) => (1, (2, z))) => h) }", "theorem t: P { f(λ x (h: x = λ z => (1, 2, z)) => h) }");
    // These define something.
    shortens("fn f → ℕ → ℕ → ℕ { λ(x: ℕ) => λ(y: ℕ) => g(λ(z: ℕ) => z) }", "fn f → ℕ → ℕ → ℕ { λ(x: ℕ) => λ(y: ℕ) => g(λ z => z) }");
    shortens("theorem t: P { let f := λ(x: ℕ) => x; let g: ℕ → ℕ := λ(x: ℕ) => x; h(f, g) }",
        "theorem t: P {\n    let f := λ(x: ℕ) => x;\n    let g: ℕ → ℕ := λ x => x;\n    h(f, g)\n}");
    // Functions types and claims aren't λs.
    shortens("theorem t(f: (x: ℕ) → ℕ): ∀ x: ℕ, ∃ y: ℕ, f(x) = y { p }", "theorem t(f: (x: ℕ) → ℕ): ∀ x: ℕ, ∃ y: ℕ, f(x) = y { p }");
}

#[test]
fn a_long_function_says_its_types() {
    let long = (0..40).map(|i| format!("x{i}")).collect::<Vec<_>>().join(" + ");
    let old = format!("theorem t: P {{ f(λ(x: ℕ) => {long}) }}");
    let without = respell::SPELLING.map(str::to_owned);
    assert!(respell::rewritten(&old, &without, &Default::default()).contains("λ(x: ℕ) =>"));
}

#[test]
fn tuples() {
    shortens("fn f → ℕ { g((a, (b, (c, ()))), (a, (b, c),), ((a, b), c)) }", "fn f → ℕ { g((a, b, c, ()), (a, b, c), ((a, b), c)) }");
    shortens("fn f(x: T) → ℕ { let (a, (b, c)) := x; match x { (a, (b, (0, d))) => (a, (b)), _ => (a, h((b, (c, d)))) } }",
        "fn f(x: T) → ℕ {\n    let (a, b, c) := x;\n    match x {\n        (a, b, 0, d) => (a, (b)),\n        _ => (a, h((b, c, d))),\n    }\n}");
}
