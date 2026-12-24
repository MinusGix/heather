//! `ℕ` has one product. It computes, and every solver reads it.
mod programs;
use programs::{check, wrong_refusals};

#[test]
fn a_product_of_numbers_computes() {
    let (ok, text) = check("products", &[include_str!("products.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn a_wrong_product_is_refused() {
    wrong_refusals("product", "import std::num;\nfn zero(n: ℕ) → Bool { match n { 0 => true, _ + 1 => false } }\n", &[
        ("theorem t: 2 * 3 = 7 { Refl() }", " goal: 2 * 3 == 7\n left: 6\nright: 7\n"),
        ("theorem t(a, b: ℕ): a * b = b * a { Refl() }", "goal: a * b == b * a\n"),
        ("theorem t(x: ℕ): 1000 * x = 1001 * x { by omega }", "omega: counterexample to "),
        // Beside a rule that can't be used, each theorem still has its own message.
        ("theorem a(n: ℕ, h: true = false): 0 < 0 { by grind }\ntheorem b(n: ℕ, h: zero(n) = false): 0 < 0 { by grind }", ":4:46: error: grind could not close goal"),
    ]);
}
