//! `h: a = b` where `b = a` is expected.
mod programs;
use programs::check;

#[test]
fn an_equation_fits_both_ways() {
    let (ok, text) = check("turned", &[include_str!("turned.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // The error is the one of the equation as it was given.
    ("theorem t(x, y, z: ℕ, h: x = y): z = x { h }", "expected: z == x\n   found: x == y"),
    // One side is open, so it isn't turned.
    ("theorem t(x, y: ℕ, h: x = y): ∃ n: ℕ, y = n ∧ n = n { ⟨_, h, Refl()⟩ }", "   found: x == y"),
    // The goal says first what `_` is, for a theorem in this file and for an imported one.
    ("theorem here(a, b: ℕ, h: same(a, b) = true): a = b { same_sound(_, _, h) }\ntheorem t(x, y: ℕ, h: same(x, y) = true): y = x { here(_, _, h) }", "expected: same(y, x) == true\n   found: same(x, y) == true"),
    ("theorem t(x, y: ℕ, h: same(x, y) = true): y = x { same_sound(_, _, h) }", "expected: same(y, x) == true\n   found: same(x, y) == true"),
    // `rw` and other relations have a direction.
    ("theorem t(x, y: ℕ, h: x = y): y = 1 { rw(h); ?goal }", "rw found no `x` in the goal"),
    ("theorem t(x, y: ℕ, h: x < y): y < x { h }", "expected: y < x\n   found: x < y"),
    // Only a whole equation is turned, not one inside of what is expected.
    ("theorem t(x, y: ℕ, h: x = 0 → x = y): x = 0 → y = x { h }", "expected: x == 0 -> y == x"),
];

#[test]
fn only_a_whole_equation_is_turned() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::num;\n{text}\n")).collect();
    for ((source, reason), (ok, text)) in REFUSED.iter().zip(check("refused_turned", &sources)) {
        assert!(!ok, "accepted: {source}");
        assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}");
    }
}
