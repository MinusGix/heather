//! `A × B`, the type of a pair, and longer tuples.
mod programs;
use programs::check;

#[test]
fn the_type_of_a_pair_has_a_sign() {
    let (ok, text) = check("pair_type", &[include_str!("pair_type.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    ("theorem t<A, B>(p: (A × B) × List<A × B>, f: A → B × A, g: (A → B) × A, s: Pair<A, Pair<B, A>>): ∃ q: A × B, p.fst = q { ?goal }",
        &["\ngoal: ∃ q: A × B, p.fst == q\n", "\n  p: (A × B) × List<A × B>\n", "\n  f: A -> B × A\n", "\n  g: (A -> B) × A\n", "\n  s: A × B × A"]),
    ("fn t(a: ℕ) → ℕ { let b := a × 4; 0 }", &["`×` joins two types to the type of a pair, and this is a `Nat`. A product of numbers is written with `*`\n"]),
    ("fn t(a: ℕ) → ℕ × ℕ { (a, a, a) }", &["`(a, b, c)` is `(a, (b, c))`, and here the last 2 parts have to make one `Nat`\n"]),
    ("fn t(a: ℕ) → ℕ × ℕ × Bool { (a, true) }", &["type mismatch\n", "\nexpected: Nat × Bool\n   found: Bool"]),
];

#[test]
fn what_it_refuses_and_how_goals_show_it() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::num;\nimport std::core;\nimport std::data::list::list;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_pair_type", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}

/// It needs the library's `Pair`, and says so.
#[test]
fn without_the_library_it_says_what_it_needs() {
    let (ok, text) = check("pair_type_alone", &["fn t(p: Nat × Nat) → Nat { 0 }\n".to_owned()]).remove(0);
    assert!(!ok && text.contains("`×` needs `Pair` from `std::core::pair`"), "{text}");
}
