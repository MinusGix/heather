//! Tuples whose parts have names: `(out: a, errors: b)`, and the state of a loop.
mod programs;
use programs::check;

#[test]
fn parts_have_names() {
    let (ok, text) = check("named", &[include_str!("named.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // Goals use the names, also inside of a plain pair and after a loop.
    ("theorem t(t: (a: ℕ, b: ℕ, c: ℕ)): t.a = t.c { ?goal }", &["\ngoal: t.a == t.c\n", "\n  t: (a: Nat, b: Nat, c: Nat)"]),
    ("theorem t(t: ℕ × (lo: ℕ, hi: ℕ)): t.snd.hi = 3 { ?goal }", &["\ngoal: t.snd.hi == 3\n", "\n  t: Nat × (lo: Nat, hi: Nat)"]),
    ("fn f(n: ℕ) → ℕ {\n    let mut lo := 0;\n    let mut hi := n;\n    while lo < hi { lo := lo + 1; hi := hi - 1; }\n    lo\n}\ntheorem t(n: ℕ): f(n) = 0 { rw(f); ?goal }",
        &["\ngoal: Loop::run(f::loop, (0, n)).lo == 0\n"]),
    ("fn f(n: ℕ) → ℕ {\n    let mut a := 0;\n    let mut b := n;\n    if n = 3 { a := 1; b := 2; }\n    b\n}\ntheorem t(n: ℕ): f(n) = 0 { rw(f); ?goal }",
        &["\ngoal: (if n == 3 { (1, 2) } else { (0, n) }).b == 0\n"]),
    // After an `if` that changes both variables, a goal has the whole state once.
    ("fn P(now: (lo: ℕ, hi: ℕ)) → Sort { now.lo <= now.hi }
fn f(n: ℕ) → ℕ {
    let mut lo := 0;
    let mut hi := n;
    while lo < n { if lo = 3 { lo := lo + 1; } else { hi := hi + 1; lo := lo + 2; } }
    hi
}
theorem t(n: ℕ): f(n) = 0 { Loop::keeps(f::loop(n), λ now => P(now), (0, n), Q = λ end => end.hi = 0, start = ?start, round = λ now more low => ?round, end = ?end) }",
        &["\ngoal: P(if now.lo == 3 { (now.lo + 1, now.hi) } else { (now.lo + 2, now.hi + 1) })\n", "\n  now: (lo: Nat, hi: Nat)\n"]),
    ("fn f(t: (a: ℕ, b: ℕ)) → (b: ℕ, a: ℕ) { t }",
        &["the parts of this tuple are called `a, b`, and here they have to be `b, a`. Write a tuple with those names, or without any\n"]),
    ("fn f(x: ℕ) → (b: ℕ, a: ℕ) { (a: x, b: x) }",
        &["the parts of this tuple are called `a, b`, and here they have to be `b, a`. Write a tuple with those names, or without any\n"]),
    ("fn f(t: (a: ℕ, b: ℕ)) → ℕ { t.c }", &["this tuple has no part `c`. It has `a`, `b`\n"]),
    ("fn f(t: (a: ℕ, b: ℕ)) → ℕ { let (a: x, c: y) := t; x }", &["this tuple has no part `c`. It has `a`, `b`\n"]),
    ("fn f(t: (a: ℕ, b: ℕ)) → ℕ { match t { (a: x, c: y) => x } }", &["this tuple has no part `c`. It has `a`, `b`\n"]),
    ("fn f(x: ℕ) → ℕ { (x: x, x: x).x }", &["two parts of this tuple are called `x`\n"]),
    ("fn f(x: ℕ) → ℕ { let (p: y, q: z) := (x, x); y }", &["the parts of this tuple have no names. Write their patterns in order, as `(x, y)`\n"]),
    ("fn f(x: ℕ) → ℕ { (out: x) }", &["`(out: …)` gives the type of `out`, and this isn't a type. A tuple has two parts or more\n"]),
];

#[test]
fn names_are_checked_and_shown() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::core;\nimport std::core::keeps;\nimport std::num;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_names", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}
