//! What `scripts/respell` writes for each old spelling. It goes away with the script, after the pass
//! (docs/library/spelling-pass.md).
#[allow(dead_code)]
#[path = "../examples/respell.rs"]
mod respell;

/// The old text, the new one, and no change the second time.
fn becomes(old: &str, new: &str) {
    let write = |text: &str| respell::rewritten(text, &[], &Default::default());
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
    becomes("theorem t<A>(h: And<P, Or<Q, R>>): Pi(λ (x: Nat) => x < 3 → g(x) == true) { λ x => k }", "theorem t<A>(h: P ∧ (Q ∨ R)): ∀ x < 3, g(x) { λ x => k }");
    becomes("fn f(x: Pair<Nat, Nat>) → Sort { Exists<Nat>(λ n => n == x.fst) }", "fn f(x: ℕ × ℕ) → Sort { ∃ n: ℕ, n = x.fst }");
}
