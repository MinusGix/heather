//! A test where a proposition is expected says that it is true: `h: p(1)` is
//! `h: p(1) = true`, and goals show it that way.
mod programs;
use programs::check;

#[test]
fn a_test_can_be_a_statement() {
    let (ok, text) = check("claims", &[include_str!("claims.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    ("theorem t(p: ℕ → Bool, a, b: Bool, h: a, g: p(1), k: ¬p(2)): (∀ n: ℕ, p(n)) ∧ p(3) = b { ?goal }",
        &["\ngoal: ((n: Nat) -> p(n)) ∧ p(3) == b\n", "\n  h: a == true\n", "\n  g: p(1)\n", "\n  k: ¬p(2)"]),
    // It is written out where `p(1)` would be the test itself, or where a sign for tests would come first.
    ("theorem t(p: ℕ → Bool, h: (p(1) = true) = (2 = 2), g: (p(1) && p(2)) = true, k: p(1) = false): 1 = 2 { ?goal }",
        &["\n  h: (p(1) == true) == (2 == 2)\n", "\n  g: (p(1) && p(2)) == true\n", "\n  k: p(1) == false"]),
    ("theorem t(xs: List<ℕ>, s: FinSet<ℕ>, h: s.has(1)): s.has(2) = false { h }", &["\nexpected: FinSet::has(s, 2) == false\n   found: FinSet::has(s, 1) == true"]),
    // There is one way to say "both", "one of them" and "not".
    ("theorem t(p: ℕ → Bool, h: p(1) && p(2)): p(1) { h.left }", &["a proposition is expected here, and `&&` is for tests. Write `∧`\n"]),
    ("theorem t(p: ℕ → Bool): 1 = 1 ∧ (p(1) || p(2)) { ?goal }", &["a proposition is expected here, and `||` is for tests. Write `∨`\n"]),
    ("theorem t(p: ℕ → Bool): ∃ n: ℕ, !p(n) { ?goal }", &["a proposition is expected here, and `!` is for tests. Write `¬`\n"]),
    ("fn f(a, b: Bool) → Bool { a ∧ b }", &["a test is expected here, and `∧` is for propositions. Write `&&`\n"]),
    ("fn f(a, b: Bool) → Bool { (a ∨ b) }", &["a test is expected here, and `∨` is for propositions. Write `||`\n"]),
    // `f(a = b)` gives the parameter `a` a value. An equation has its own parentheses.
    ("fn holds(P: Sort) → Sort { P }\nfn f(a, b: ℕ) → Sort { holds(a = b) }",
        &["no parameter here is named `a`. An equation as an argument has its own parentheses, as in `f((a = b))`\n"]),
    // Other values are still no propositions.
    ("theorem t(n: ℕ): n + 1 { ?goal }", &["expected type\n"]),
    ("theorem t(n: ℕ): 1 = 1 ∧ n { ?goal }", &["`∧` joins propositions, and this is a `Nat`\n"]),
];

#[test]
fn signs_for_tests_are_refused_in_statements() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::finite;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_claims", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}
