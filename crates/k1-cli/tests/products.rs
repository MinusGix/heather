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

/// The numbers in a counterexample have to be one. `omega` once took `2^64` for
/// an unknown number, and showed `i.toNat() = 16` for the third.
#[test]
fn a_counterexample_is_one() {
    wrong_refusals("counterexample", "import std::word;\n", &[
        ("theorem t(n: ℕ): 3 * n < 15000000000 { by omega }", "omega: counterexample to 3 * n < 15000000000 [n = 5000000000]"),
        ("theorem t(x: u64): x < x + 1 { by omega }", "x.toNat() = 18446744073709551615]"),
        ("theorem t(i: u64): (i * 32).toNat() = i.toNat() * 32 { by omega }", "[i.toNat() = 576460752303423488, (i * 32).toNat() = 0]"),
        ("theorem t(i, j: ℕ, h: 1 <= i): j <= i * j { by omega }", "omega: unproved: j <= i * j. It can't work out i * j from the other numbers"),
        ("theorem t(n, k, m: ℕ, h: n * k + n <= m): n * Succ(k) <= m { by omega }", "It can't work out n * Succ(k) from the other numbers"),
        ("theorem t: 18446744073709551616 < 4096 { by omega }", "omega: unproved: 18446744073709551616 < 4096"),
    ]);
}
