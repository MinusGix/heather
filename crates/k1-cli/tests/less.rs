//! `if a < b` and `if a <= b` for every type with a `Compare`.
mod programs;
use programs::{check, wrong_refusals};

const LESS: &str = include_str!("less.hthr");

#[test]
fn whatever_can_be_compared_can_be_tested() {
    let (ok, text) = check("less", &[LESS.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// The test for `<` is only for what is the `<` of the type.
#[test]
fn another_relation_has_no_test() {
    let relations = "import std::core;\nimport std::num;\nimport std::finite::orders;\n\
        fn Shorter(a, b: List<Nat>) → Sort { match (a, b) { (Nil, Cons(_, _)) => Unit, _ => Empty } }\n";
    wrong_refusals("less-refused", relations, &[
        ("fn t(a, b: List<Nat>) → Nat { if Shorter(a, b) { 1 } else { 2 } }", "error: this proposition has no `Decide` instance, so it can't be tested: Shorter(a, b)\n"),
        ("theorem t: ([1, 2]: List<Nat>) < [1, 2] { by decide }", "error: this is false: List::Lt([1, 2], [1, 2])\n"),
        ("theorem t: ([2]: List<Nat>) <= [1, 2] { by decide }", "error: this is false: [2] <= [1, 2]\n"),
    ]);
}
