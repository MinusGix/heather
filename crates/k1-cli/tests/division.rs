//! `x⁻¹`, `x / y`, `positivity`, and the proofs that a call finds by itself.
//! `docs/language/division-design.md` explains them.
mod programs;
use programs::{check, wrong_refusals};

#[test]
fn division_finds_out_that_a_number_is_apart_from_zero() {
    let (ok, text) = check("division", &[include_str!("division.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn a_refusal_says_which_number_could_be_zero() {
    wrong_refusals("zero", "import std::num::rat::field;\n", &[
        ("fn f<K: OrderedField>(x, y: K) → K { x / y }", "error: nothing here says that `y` is above or below 0\n"),
        ("theorem t<K: OrderedField>(x, y: K, h: ¬(y ≈ 0)): x / y ≈ x / y { K.refl(_) }", "nothing here says that `y` is above or below 0\n"),
        ("fn f<K: OrderedField>(a, b, c: K, ha: 0 < a, hb: 0 <= b) → K { c / (a * b) }",
            "nothing here says that `b` is above or below 0, only that it is not below 0\n"),
        // It isn't the sign of `c` that is missing.
        ("fn f<K: OrderedField>(c: K, h: 0 <= c) → K { 1 / (1 - c) }", "nothing here says that `1 - c` is above or below 0\n"),
        ("fn f<K: OrderedField>(x: K) → K { x / 0 }", "this is 0, and 0 has no inverse\n"),
        ("fn f<K: OrderedField>(n: Nat) → K { 1 / K.of_nat(n) }", "nothing here proves `0 < n`\n"),
        ("fn f<K: OrderedRing>(x: K, h: 0 < x) → K { x⁻¹ }", "no class gives `⁻¹` a meaning for `K`"),
        ("theorem t<K: OrderedField>(x, y: K, h: 0 < x, e: x < y): 0 < (x - y) / x { by positivity }", "it is the other way around: `(x - y) / x` is below 0"),
        ("theorem t<K: OrderedField>(x, y: K, h: x < y): x <= y { by positivity }", "and this is `x <= y`. Try `linarith`"),
        ("theorem t<K: OrderedField>(P: K → Sort, x: K, h, i: 0 < x, p: P(K.inv(x, K.apart_of_pos(i)))): P(x⁻¹) { p }", "expected: P(K.inv(x, @OrderedField::apart_of_pos(K, $bound of K, x, h)))"),
        ("fn f<K: Field>(x, y: K) → K { x / y }", "error: nothing here says that `y` is apart from 0\n"),
        ("fn f<K: Field>(a, b, c: K, ha: a # 0) → K { c / (a * b) }", "nothing here says that `b` is apart from 0\n"),
        ("fn f<K: Field>(x: K) → K { x / 0 }", "this is 0, and 0 has no inverse\n"),
    ]);
}

#[test]
fn a_rule_for_positivity_is_about_an_operation() {
    wrong_refusals("rules", "import std::algebra::field;\n", &[
        ("theorem worse<K: OrderedField>({ x, y: K }, h: 0 < y * x): 0 < x * y { by linarith }\nregister positivity worse;",
            "`worse` can't be a rule of `positivity`: it asks for the sign of something that isn't a part of the number it is about"),
        ("theorem less<K: OrderedField>({ x, y: K }, h: x < y): x <= y { by linarith }\nregister positivity less;", "`less` can't be a rule of `positivity`: it doesn't end in"),
        ("theorem any<K: OrderedField>({ x: K }, h: 1 < x): 0 < x { by linarith }\nregister positivity any;", "it is about any number, and not about an operation"),
    ]);
}

/// `x⁻¹` contains a proof about `x`, so `rw` needs one about the new number.
#[test]
fn rw_says_which_proof_it_lacks() {
    wrong_refusals("inside", "import std::algebra::field;\nimport std::num;\n", &[
        ("theorem t<K: OrderedField>({ x, y, z: K }, h: 0 < x, same: x = y): z / x ≈ z / x { rw(same); K.refl(_) }", "rw can't change `x` to `y`: nothing here says that `y` is above or below 0"),
        ("theorem t<K: OrderedField>({ x, y: K }, f: K → K, hf: 0 < f(x), same: f(x) = y): (f(x))⁻¹ = 1 { rw(same); K.refl(_) }",
            "rw can't change `f(x)` to `y` here: `hf` in the goal is about `f(x)`. With a new proof the value is only `≈` the old one"),
        ("fn get(n, i: Nat, h: i < n) → Nat { n }\ntheorem t(n, i, j: Nat, same: i = j, h: i < n, hj: j < n): get(n, i, h) = n { rw(same); Refl() }",
            "rw can't change `i` to `j` here: `h` in the goal is about `i`, and would have to change too"),
        // A proof that a tactic made is called by what it proves.
        ("fn get(n, i: Nat, h: i < n) → Nat { i }\nfn far(n: Nat) → Nat { n + 7 }\ntheorem t(n, j: Nat, same: far(n) = j, h: far(n) < n, k: get(n, far(n), by omega) = 0): j = 0 { rw(same) in k; k }",
            "rw can't change `far(n)` to `j` here: the proof of `far(n) < n` in the goal is about `far(n)`, and would have to change too"),
    ]);
}

/// The oldest proof is used, unless another would give another value.
#[test]
fn a_proof_that_decides_a_value_is_written() {
    wrong_refusals("which", "import std::algebra::field;\nfn between<K: OrderedField>(x: K, { y: K }, h: x < y) → K { y - x }\nfn above<K: OrderedField>(x: K, h: ∃ y: K, x < y) → K { x }\n", &[
        ("fn f<K: OrderedField>(x, y, z: K, h: x < y, g: x < z) → K { between(x, _) }", "both `h` and `g` fit `_`, and they say different things, which changes this value. Write the one that you mean"),
        ("fn f<K: OrderedField>(x: K, h: ∃ y: K, x < y) → K { above(x, _) }", "needs a proof of `∃ y: K, x < y`, and that contains an answer, so the value depends on which proof it is. Write it"),
    ]);
}

/// What a class can say about its operator.
#[test]
fn a_class_names_the_tactic_for_its_operator() {
    let part = "class Halves<A> { size: A → Nat, part as ⁻¹(x: A, h: 0 < size(x) := by omega): A }";
    wrong_refusals("bare", "", &[(part, "needs the arithmetic library. Add `import std::num;`")]);
    wrong_refusals("class", "import std::num;\n", &[
        ("class Halves<A> { part as ⁻¹(x: A, n: Nat, h: 0 < n := by nothing): A }", "unknown tactic `nothing`"),
        ("class Halves<A> { part as ⁻¹(x: A, n: Nat, h: 0 < n := by omega): A }", "this field takes a different number of values than the operator"),
        ("class Halves<A> { part as ⁻¹(x: A, h: 0 < 1 := Refl()): A }", "Write its name alone, as in `by omega`"),
    ]);
}
