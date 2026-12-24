//! A symbol for a parameter: `op as ⋄: A → A → A`.
mod programs;
use programs::check;

#[test]
fn parameters_have_symbols() {
    let (ok, text) = check("symbols", &[include_str!("symbols.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // Goals print the symbol.
    ("theorem t<A>(op as ⋄: A → A → A, x, y: A): x ⋄ y ⋄ x = x ⋄ (y ⋄ x) { ?goal }",
        &["goal: x ⋄ y ⋄ x == x ⋄ (y ⋄ x)\n", "\n  op as ⋄: A -> A -> A\n"]),
    ("theorem t<A>(neg as -: A → A, x: A): -(-x) = x { ?goal }", &["goal: --x == x\n", "\n  neg as -: A -> A\n"]),
    ("fn f(x, y: Nat) → Nat { x ⋄ y }", &["`⋄` has no meaning here. It is the symbol of a parameter, as in `op as ⋄: A → A → A`\n"]),
    // It belongs to one declaration.
    ("fn f(op as ⋄: Nat → Nat → Nat) → Nat { 1 ⋄ 2 }\nfn g(op: Nat → Nat → Nat) → Nat { 1 ⋄ 2 }", &[":3:37: error: `⋄` has no meaning here"]),
    ("fn f(op as ⋄: Nat → Nat) → Nat { op(1) }", &["`⋄` stands between two values, and `op` takes 1\n"]),
    ("fn f(op as +: Nat → Nat) → Nat { op(1) }", &["`+` takes 2 values, and `op` takes 1\n"]),
    ("fn f(op as +: Nat → Bool → Nat) → Nat { op(1, true) }", &["`+` joins two values of one type, and those of `op` have two. Write `as ⋄`\n"]),
    ("fn f(op as ^: Nat → Nat → Nat) → Nat { op(1, 2) }", &["a parameter can't be written `^`. It can be `⋄`, or an operator such as `+` or `<`\n"]),
    ("fn f as ⋄(x, y: Nat) → Nat { x }", &["a function can't be written as `⋄`"]),
    ("fn f(op as ⋄: Nat → Nat → Nat, x: Bool) → Nat { x ⋄ 1 }", &["type mismatch\n", "expected: Nat\n   found: Bool\n"]),
];

#[test]
fn other_symbols_are_refused() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::core;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_symbols", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}
