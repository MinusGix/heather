//! Declarations that call themselves, and what is said where nothing shows that this ends.
mod programs;
use programs::{check, check_files, wrong_refusals};

#[test]
fn a_function_calls_itself_wherever_that_ends() {
    let (ok, text) = check("recursion", &[include_str!("recursion.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

const LIBRARY: &str = "import std::core; import std::num; import std::data;\n";
const NOT_SHOWN: &str = "is the function that is being declared here, and nothing shows that the recursion ends.";

/// Each source, and what its message has to say.
#[test]
fn recursion_that_may_not_end_is_refused() {
    wrong_refusals("recursion-refused", LIBRARY, &[
        ("fn f(n: ℕ) → ℕ { if n = 7 { 0 } else { f(n - 1) } }",
            &format!(":2:40: error: `f` {NOT_SHOWN} `n` doesn't get smaller at each call (omega: counterexample to n - 1 < n [n = 0]). \
                If another number does, write it after the type, as in `decreases n`\n")),
        ("fn f(n, m: ℕ) → ℕ { if n < m { f(n + 1, m + 1) } else { 0 } }",
            &format!("`f` {NOT_SHOWN} None of these gets smaller at each call: `n`, `m`, ")),
        ("fn f(xs: List<ℕ>) → ℕ { Succ(match xs { Nil => 0, Cons(x, r) => f(Cons(0, r)) }) }",
            &format!("`f` {NOT_SHOWN} `len(xs)` doesn't get smaller at each call")),
        // Without a call there is nothing to look for.
        ("fn f(n: ℕ) → ℕ { let g := f; 3 }",
            &format!(":2:27: error: `f` {NOT_SHOWN} It does if each call is on a part of a parameter")),
        // The equation would have a name that is there already.
        ("theorem f_eq: 1 = 1 { Refl() } fn f(n: ℕ) → ℕ { if n = 0 { 0 } else { f(n / 2) } }",
            ":2:35: error: the recursion of `f` ends because a number gets smaller, and such a function comes with the equation `f_eq`. This module already declares that name\n"),
        // One that is written down is the only one that is tried.
        ("fn f(n, m: ℕ) → ℕ decreases m { if 0 < n { f(n - 1, m) } else { 0 } }",
            "decreases proof failed for `f`: omega: counterexample to m < m [m = 0"),
        ("theorem t(n: ℕ): n = n decreases n { t(n) }",
            "decreases proof failed for `t`: omega: counterexample to n < n [n = 0]\n"),
        // The other values keep what is known about the ones that are matched.
        ("fn f(xs, ys: List<ℕ>) → ℕ decreases len(xs) { match (xs, ys) { (Cons(_, _), Cons(_, r)) => f(xs, ys), _ => 0 } }",
            "decreases proof failed for `f`: omega: counterexample to"),
        // Errors in the body are told once, though it is read once per constructor.
        ("fn f(n: ℕ) → ℕ { let z := 1; match n { 0 => 0, 0 => 1, k + 1 => f(k) } }",
            ":2:53: error: duplicate arm or unreachable pattern\n"),
        ("fn f(n: ℕ) → ℕ { let z := 1; match n { 0 => 0, k + 1 => f(k) + missing } }",
            ":2:64: error: unknown name `missing`\n"),
    ]);
}

/// A message leaves out the proof that comes with each call.
#[test]
fn a_call_is_shown_as_it_is_written() {
    wrong_refusals("recursion-shown", LIBRARY, &[
        ("fn half(n: ℕ) → ℕ { if h: 1 < n { have k: half(n - 2) ≤ 3 := by omega; 1 } else { 0 } }",
            "error: omega: counterexample to half(n - 2) <= 3 [half(n - 2) = 4, n = 2]\n"),
        ("fn half(n: ℕ) → ℕ { if h: 1 < n { have k: half(n - 2) ≤ 3 := ?goal; 1 } else { 0 } }",
            ":2:62: error: unsolved hole `?goal`\n"),
        ("fn half(n: ℕ) → ℕ { if h: 1 < n { have k: half(n - 2) ≤ 3 := ?goal; 1 } else { 0 } }",
            "\ngoal: half(n - 2) <= 3\n"),
        ("fn f(n: ℕ) → ℕ { let y := 3; match n { 0 => 0, k + 1 => ?goal } }",
            "error: unsolved hole `?goal`\n"),
    ]);
}

/// Another module sees the function and its equation, also when the first one
/// comes from the cache.
#[test]
fn a_measure_that_was_found_is_there_for_others() {
    let sources = [
        "import std::core; import std::num; fn thirds(n: ℕ) → ℕ { if 2 < n { thirds(n - 3) + 1 } else { 0 } }
            theorem small(n: ℕ): thirds(n) ≤ n { rw(thirds_eq(n)); if 2 < n { have h := small(n - 3); by omega } else { by omega } }".to_owned(),
        "import std::core; import std::num; import a; theorem ten: thirds(10) = 3 { Refl() }
            theorem step(n: ℕ, h: 2 < n): thirds(n) = thirds(n - 3) + 1 { rw(thirds_eq(n)); if 2 < n { Refl() } else { by omega } }
            theorem least(n: ℕ): thirds(n) ≤ n + 1 { have h := small(n); by omega }".to_owned(),
    ];
    for _ in 0..2 {
        let (ok, text) = check_files("recursion-others", &sources);
        assert!(ok, "{text}");
    }
}
