//! `↑x`, the same number in a larger type.
mod programs;
use programs::check;

const IMPORTS: &str = "import std::algebra;\n\
    import std::core;\n\
    import std::data::bitvec;\n\
    import std::float::dyadic;\n\
    import std::num;\n\
    import std::num::creal::field;\n\
    import std::num::natural;\n\
    import std::num::rat::field;\n\
    import std::number::modular;\n\
    import std::tactic;\n";

#[test]
fn numbers_go_up() {
    let (ok, text) = check("casts", &[include_str!("casts.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // The message for a missing `↑` shows it.
    ("fn f(n: Nat, i: Int) → Int { i + n }", &["expected: Int\n   found: Nat\n`↑n` is the same number in `Int`\n"]),
    ("fn f(n: Nat, i: Int) → Int { n + i }", &["`↑n` is the same number in `Int`\n"]),
    ("fn f(n: Nat, q: Rat) → Rat { q * (n + 1) }", &["With `↑` before it, as in `↑(…)`, it is the same number in `Rat`\n"]),
    // It never loses anything.
    ("fn f(i: Int) → Nat { ↑i }", &["`↑` goes from `Nat` to `Int`, and not back: that could lose something. Write the function that you mean\n"]),
    ("fn f(q: Rat) → Int { ↑q }", &["`↑` goes from `Int` to `Rat`, and not back"]),
    ("fn f(n: Nat) → u64 { ↑n }", &["`u64` has a largest number, so not every `Nat` is one", "such as `BitVec::of_nat`"]),
    ("fn f(x: u64) → u32 { ↑x }", &["`↑` needs `64 <= 32`. Nothing in scope proves it, nor does `by omega`"]),
    ("fn f(xs: List<Nat>) → Int { ↑xs }", &["`↑` knows no way from `List<Nat>` to `Int`\n"]),
    // It has something to do, and one is enough.
    ("fn f(i: Int) → Int { ↑i }", &["this has the type `Int` already, so there is nothing for `↑` to do\n"]),
    ("fn f() → Int { ↑3 }", &["a number takes its type from its place already, without `↑`\n"]),
    ("fn f(n: Nat) → Rat { ↑↑n }", &["one `↑` is enough: it takes as many steps as it needs\n"]),
    ("theorem t(m, n: Nat): ↑m = ↑n { ?goal }", &["nothing says which type `↑m` should have. Write it, as in `(↑m: Int)`\n"]),
    ("fn f(n: Nat) → Int { let m := ↑n; m * 2 }", &["nothing says which type `↑n` should have"]),
];

/// Each goal, and how it is shown.
const SHOWN: &[(&str, &str)] = &[
    ("({ n: Nat }, a, k: Nat): (↑a: Mod(n)) ^ k = ↑(a ^ k)", "(↑a ^ k: Mod(n)) == ↑(a ^ k)"),
    ("(m, n: Nat): (↑(m + n): Int) = ↑m + ↑n", "(↑(m + n): Int) == ↑m + ↑n"),
    ("(m, n: Nat, i: Int, q: Rat): ↑(m + n) * q + ↑i ≈ (↑m + ↑n) * q", "↑(m + n) * q + ↑i ≈ (↑m + ↑n) * q"),
    ("(i: Int): (↑(↑i: Dyadic): Rat) ≈ ↑i", "(↑(↑i: Dyadic): Rat) ≈ ↑i"),
    ("<K: OrderedRing>(m, n: Nat, i: Int, x: K): x * ↑(m + n) + ↑i < ↑m ^ 2 - ↑n", "x * ↑(m + n) + ↑i < ↑m ^ 2 - ↑n"),
];

fn told(name: &str, cases: Vec<(String, &[&str])>) {
    let sources: Vec<_> = cases.iter().map(|(text, _)| format!("{IMPORTS}{text}\n")).collect();
    for ((source, reasons), (ok, text)) in cases.iter().zip(check(name, &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}

#[test]
fn what_could_lose_something_is_refused() {
    told("refused_casts", REFUSED.iter().map(|(text, reasons)| (text.to_string(), *reasons)).collect());
}

#[test]
fn goals_show_the_arrow() {
    let goals: Vec<_> = SHOWN.iter().map(|(_, goal)| [format!("goal: {goal}\n")]).collect();
    let goals: Vec<Vec<&str>> = goals.iter().map(|g| vec![&*g[0]]).collect();
    told("shown_casts", SHOWN.iter().zip(&goals).map(|((text, _), goal)| (format!("theorem t{text} {{ ?goal }}"), &**goal)).collect());
}
