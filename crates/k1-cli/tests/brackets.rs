//! A function that is called has its `()`, a proof and a field have none.
mod programs;
use programs::{check, check_files};

#[test]
fn what_is_written_as_agreed_has_no_warning() {
    let (ok, text) = check("brackets", &[include_str!("brackets.hthr").to_owned()]).remove(0);
    assert!(ok && !text.contains("warning"), "{text}");
}

const BEFORE: &str = "import std::std;
struct Two { left: ℕ, right: ℕ }
fn origin → Two { Two { left: 0, right: 0 } }
fn Point → Type { Two }
fn start() → ℕ { 3 }
fn nothing<A>() → List<A> { [] }
fn Two::sum(t: Two) → ℕ { t.left + t.right }
theorem Two::sum_is(t: Two): t.sum() = t.left + t.right { Refl() }
theorem small: 1 < 2 { by omega }
class Sized<A> { size(a: A): ℕ }
";

/// Each source, and all that it is warned about.
const WARNED: &[(&str, &[&str])] = &[
    ("fn f(t: Two) → ℕ { t.sum }", &["`sum` is a function: write `t.sum()`"]),
    ("fn f(t: Two) → ℕ { start + origin.sum }", &["`start` is a function: write `start()`", "`sum` is a function: write `origin.sum()`"]),
    ("fn f → List<ℕ> { nothing<ℕ> }", &["`nothing` is a function: write `nothing<ℕ>()`"]),
    ("fn f<A: Sized>(a: A) → ℕ { a.size }", &["`size` is a function: write `a.size()`"]),
    ("theorem f(t: Two): t.sum = t.left + t.right { t.sum_is }", &["`sum` is a function: write `t.sum()`"]),
    ("theorem f(t: Two): t.sum() = t.left + t.right { t.sum_is() }", &["`sum_is` is a theorem, and a proof isn't computed: write `t.sum_is`"]),
    ("theorem f: 1 < 2 { small() }", &["`small` is a theorem, and a proof isn't computed: write `small`"]),
    ("fn f(t: Point()) → ℕ { t.left }", &["`Point` is a value and takes nothing: write `Point`"]),
    ("fn f → ℕ { origin().left }", &["`origin` is a value and takes nothing: write `origin`"]),
    ("fn f(t: Two) → ℕ { t.left() }", &["`left` is a field: write `t.left`"]),
    // In its own definition.
    ("fn List::total(xs: List<ℕ>) → ℕ { match xs { [] => 0, [x, ..xs] => x + xs.total } }", &["`total` is a function: write `xs.total()`"]),
    ("fn Nat::halves(n: ℕ) → ℕ decreases n { if h: n < 2 { 0 } else { (n - 2).halves + 1 } }", &["`halves` is a function: write `(n - 2).halves()`"]),
    ("theorem List::fine(xs: List<ℕ>): xs = xs { match xs { [] => Refl(), [x, ..xs] => cong(λ xs => [x, ..xs], _, _, xs.fine()) } }",
        &["`fine` is a theorem, and a proof isn't computed: write `xs.fine`"]),
    // The parameters of a namespace belong to each declaration in it, and are told once.
    ("namespace Two(t: Point()) { fn first → ℕ { 1 } fn second → ℕ { 2 } }", &["`Point` is a value and takes nothing: write `Point`"]),
    // A place that is looked at twice is told once.
    ("theorem f(t: Two): t.sum = t.sum { by simp }", &["`sum` is a function: write `t.sum()`", "`sum` is a function: write `t.sum()`"]),
];

#[test]
fn what_is_written_differently_is_told() {
    let sources: Vec<_> = WARNED.iter().map(|(text, _)| format!("{BEFORE}{text}\n")).collect();
    // The second time, the results are in the cache.
    for round in ["warned", "warned_again"] {
        for ((source, expected), (ok, text)) in WARNED.iter().zip(check(round, &sources)) {
            assert!(ok, "{source}\n{text}");
            let found: Vec<_> = text.lines().filter_map(|line| Some(line.split_once(": warning: ")?.1)).collect();
            assert_eq!(&found, expected, "{source}\n{text}");
        }
    }
}

#[test]
fn a_warning_says_where_and_many_are_counted() {
    let source = format!("{BEFORE}fn f(t: Two) → ℕ {{ {} }}\n", ["t.sum"; 14].join(" + "));
    let (ok, text) = check("many_warnings", &[source]).remove(0);
    assert!(ok, "{text}");
    assert!(text.contains(".hthr:11:22: warning: `sum`"), "{text}");
    assert_eq!(text.matches(": warning: ").count(), 10, "{text}");
    assert!(text.contains("and 4 more of these warnings"), "{text}");
}

/// What a goal shows can be written as it is.
#[test]
fn a_goal_has_the_brackets_too() {
    let source = format!("{BEFORE}theorem f(t: Two, h: t.sum() = start()): start() = origin.left {{ ?left }}\n");
    let (ok, text) = check("goal_brackets", &[source]).remove(0);
    assert!(!ok && text.contains("start() = origin.left") && text.contains("t.sum() = start()"), "{text}");
}

/// A caller has the same text as before, but the function that it calls has its `()` now.
#[test]
fn callers_are_looked_at_again_when_the_declaration_changes() {
    let warned = |declared: &str| {
        let (ok, text) = check_files("changed_brackets", &[format!("fn {declared} -> Nat {{ 3 }}\n"), "import a;\nfn f(n: Nat) -> Nat { start }\n".to_owned()]);
        assert!(ok, "{text}");
        text.contains("`start` is a function: write `start()`")
    };
    assert_eq!(["start", "start()", "start"].map(warned), [false, true, false]);
}
