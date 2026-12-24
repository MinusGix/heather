//! Signs for the kinds of numbers: `struct Rat as ℚ { … }`.
mod programs;
use programs::check;

#[test]
fn types_have_signs() {
    let (ok, text) = check("kinds", &[include_str!("kinds.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    ("fn f(x: ℝ) → Nat { 1 }", &["`ℝ` has no meaning here: no type that is imported has this sign\n"]),
    ("struct A as ℚ { a: Nat }\nstruct B as ℚ { b: Nat }\nfn f(x: ℚ) → Nat { 1 }", &["`ℚ` has more than one meaning here: `A` and `B`\n"]),
    ("struct A as Alpha { a: Nat }", &["a type can't be written as `Alpha`. Every type has one name, and the signs for kinds of numbers are `ℤ`, `ℚ`, `ℝ` and `ℂ`\n"]),
    ("struct A as ℕ { a: Nat }", &["`ℕ` is `Nat` already\n"]),
    ("struct A as ℤ<T> { a: T }", &["`ℤ` stands for one type, and `A` has parameters\n"]),
];

#[test]
fn other_signs_are_refused() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::core;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_kinds", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}
