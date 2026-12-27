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

/// `omega` knows that a number is made of its quotient and remainder, without
/// an import for it.
#[test]
fn quotient_and_remainder_make_up_the_number() {
    let (ok, text) = check("remainder", &["import std::core;
theorem zero(x: ℕ, h: x / 2 = 0, g: x % 2 = 0): x = 0 { by omega }
theorem rest(i, j: ℕ, h: j < 64): (64 * i + j) % 64 = j { by omega }
theorem parts(x: ℕ): 64 * (x / 64) + x % 64 = x { by omega }
theorem same(x, y: ℕ, h: x / 64 = y / 64, g: x % 64 = y % 64): x = y { by omega }
theorem twice(x: ℕ): x % 64 % 64 = x % 64 { by omega }
theorem deep(x: ℕ, h: x < 4096): x / 64 % 64 = x / 64 { by omega }
".to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// The numbers in a counterexample have to be one. `omega` once took `2^64` for
/// an unknown number, and showed `i.to_nat() = 16` for the third.
#[test]
fn a_counterexample_is_one() {
    wrong_refusals("counterexample", "import std::word;\n", &[
        ("theorem t(n: ℕ): 3 * n < 15000000000 { by omega }", "omega: counterexample to 3 * n < 15000000000 [n = 5000000000]"),
        ("theorem t(x: u64): x < x + 1 { by omega }", "x.to_nat() = 18446744073709551615]"),
        ("theorem t(i: u64): (i * 32).to_nat() = i.to_nat() * 32 { by omega }", "[i.to_nat() = 576460752303423488, (i * 32).to_nat() = 0]"),
        ("theorem t(i, j: ℕ, h: 1 <= i): j <= i * j { by omega }", "omega: unproved: j <= i * j. It can't work out i * j from the other numbers"),
        ("theorem t(n, k, m: ℕ, h: n * k + n <= m): n * Succ(k) <= m { by omega }", "It can't work out n * Succ(k) from the other numbers"),
        ("theorem t: 18446744073709551616 < 4096 { by omega }", "omega: unproved: 18446744073709551616 < 4096"),
    ]);
}
