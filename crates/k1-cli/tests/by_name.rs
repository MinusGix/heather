//! `by name` for any theorem, and refusals that say what the library computes.
mod programs;
use programs::{check, wrong_refusals};

const TACTICS: &str = include_str!("by_name.hthr");

#[test]
fn a_theorem_can_be_a_tactic() {
    let (ok, text) = check("by-name", &[TACTICS.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn a_tactic_says_what_it_computed() {
    wrong_refusals("by-name-says", TACTICS, &[
        ("theorem t<A>(f: List<A> → List<A>, x, y: List<A>): x ++ f(x ++ y) = f(x ++ y) ++ x { by lists }",
            "error: `lists` refuses this: x on the left stands where the right side has f(x ++ y)\n"),
        ("theorem t<A>(x, y: List<A>): x ++ y = x ++ (y ++ x) { by lists }", "error: `lists` refuses this: the right side has x more\n"),
        ("theorem t<K: CommRing>(f: K → K, x, y: K): f(x + y) * y ≈ y * f(x + y) + 2 * x ^ 3 * f(x) - 3 { by equal_sums }",
            "error: `equal_sums` refuses this: the two sides differ by 3 - 2 * x ^ 3 * f(x)\n"),
        ("theorem t(x, y: Int): (x + y) * (x + y) = x * x + 3 * x * y + y * y { by equal_sums }", "refuses this: the two sides differ by -x * y\n"),
        ("theorem t(x, y: Rat): (x + y) * (x + y) ≈ x * x + 3 * x * y + y * y { by equal_sums }", "refuses this: the two sides differ by -x * y\n"),
        // `ring` finds the same.
        ("theorem t<K: CommRing>(f: K → K, x, y: K): f(x + y) * y ≈ y * f(x + y) + 2 * x ^ 3 * f(x) - 3 { by ring }",
            "error: ring failed: the two sides differ by -2 * x * x * x * f(x) + 3\n"),
        ("theorem t(x, y: Nat): x + y = y + x { by equal_sums }", "error: there is no instance of `CommRing<Nat>`\n"),
    ]);
}

#[test]
fn a_function_can_say_what_it_needs() {
    let half = "import std::num;\nimport std::tactic::say;\nimport std::text::string;\n\
        fn half(n: Nat, h: OrSay(n % 2 = 0, (n, \" has to be even\")) := by compute) → Nat { n / 2 }\n\
        fn at(n: Nat, h: OrSay(n < 10, [\"use fewer than \", \"10 rows\"]) := by omega) → Nat { n }\n\
        fn three → Nat { half(6) + at(7) }\n\
        fn given(k: Nat, small: k < 5, h: 3 * k % 2 = 0) → Nat { half(3 * k) + at(k) }\n\
        theorem used(n, m: Nat, h: OrSay(n < 10, \"small\") ∧ OrSay((n = m), (\"not \", (m, \"!\")))): m < 20 { by omega }\n";
    wrong_refusals("says", half, &[
        ("fn t → Nat { half(7) }", ":9:14: error: `half` refuses this: 7 has to be even\n"),
        ("fn t(n: Nat) → Nat { half(2 * n) }", "error: `half` refuses this: (2 * n) has to be even\n"),
        ("fn t(n: Nat) → Nat { at(n) }", "error: `at` refuses this: use fewer than 10 rows\n"),
        ("theorem t: OrSay(1 = 2, \"one is less\") { by compute }", "error: one is less\n"),
        ("theorem t: OrSay(1 = 2, \"one is less\") { Refl() }", "error: one is less\n"),
    ]);
}

#[test]
fn by_says_what_it_cant_use() {
    let laws = "import std::num;\nnamespace Law { theorem comm(a, b: Nat): a + b = b + a { by omega } }\n";
    wrong_refusals("by-refusals", laws, &[
        ("theorem t(a, b: Nat): a + b = a { by Law::comm }", "error: type mismatch\n"),
        ("theorem t(a, b: Nat): a + b = a { by Law::comm(a, b) }", "expected: a + b == a\n   found: a + b == b + a\n"),
        ("theorem t(a: Nat): a = a { by lost }", "error: unknown tactic `lost`\n"),
        ("theorem t(a: Nat): a = a { by Law::lost }", "error: unknown name `Law::lost`\n"),
        ("theorem omega(a: Nat): a = a { Refl() } theorem t(a: Nat): a = a { by omega }",
            "`omega` is a tactic, and here it is a theorem too. Give the theorem another name, or use it without `by`\n"),
        ("theorem t: 2 + 2 = 5 { by compute }", "error: `by compute` proves an equality only when both sides compute to the same value\n"),
        ("theorem t: 2 + 2 = 5 { by compute }", "\n left: 4\nright: 5\n"),
        ("theorem t: 1 < 2 { by compute }", "error: `by compute` proves that two things have the same value, and this is `1 < 2`\n"),
        ("theorem t: 1 = 1 { by compute(1) }", "error: compute takes no arguments\n"),
    ]);
}
