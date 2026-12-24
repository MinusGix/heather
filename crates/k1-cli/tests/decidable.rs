//! `Decidable(<)`: a function says in its signature which relations it tests.
mod programs;
use programs::check;

const IMPORTS: &str = "import std::std;\n\
    import std::algebra::order;\n\
    import std::finite::compare;\n\
    import std::num::creal::field;\n\
    fn larger<A: Order + Decidable(<)>(x, y: A) → A { if x < y { y } else { x } }\n";

#[test]
fn a_signature_says_what_is_tested() {
    let (ok, text) = check("decidable", &[include_str!("decidable.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    ("fn f<A: Order>(x, y: A) → A { if x < y { y } else { x } }",
        &["this tests `x < y`, and nothing says that one can. Add `Decidable(<)` to `A`, or write `A: Compare`\n"]),
    ("fn f<A: Order>(x, y: A) → ℕ { if 1 = 1 ∧ x <= y { 1 } else { 2 } }", &["Add `Decidable(<=)` to `A`, or write `A: Compare`\n"]),
    ("fn f<A>(x, y: A) → A { if x = y { y } else { x } }", &["Add `Decidable(=)` to `A`, or write `A: DecEq`\n"]),
    // A caller says it too.
    ("fn f<A: Order>(x, y: A) → A { larger(x, y) }", &["there is no instance of `Decidable<A>(<)`. Add `Decidable(<)` to `A`, or write `A: Compare`\n"]),
    // A test for `<` doesn't say what `<` is.
    ("fn f<A: Decidable(<)>(x: A) → A { x }", &["`<` has no meaning on `A`. Add `Order` to `A`\n"]),
    // Nobody can find out which of two real numbers is larger.
    ("fn f(x, y: ℝ) → ℝ { larger(x, y) }", &["there is no instance of `Decidable<", ">(<)`. Nothing decides `<` on `"]),
    ("inst fn f → Decidable<ℕ>(<) { λ x y => Nat::le_decide }", &["`inst fn f({ x, y: T }) → Decide<R(x, y)>`"]),
    // A claim about something else than two values of `A`.
    ("fn f(p: ℕ → Sort) → ℕ { if p(3) { 1 } else { 2 } }", &["this proposition has no `Decide` instance, so it can't be tested: p(3)\n"]),
];

#[test]
fn it_has_to_be_imported() {
    let sources = ["import std::algebra::ring;\nfn f<A: CommRing + Decidable(≈)>(x: A) → A { x }\n".to_owned(),
        "import std::algebra::order;\nfn f<A: Order + Decidable(<)>(x, y: A) → A { if x < y { y } else { x } }\n".to_owned()];
    let found = check("decidable_imports", &sources);
    assert!(found[0].1.contains("name `Decidable` is private or not exported here. Its full path is `std::core::bool::Decidable`"), "{}", found[0].1);
    assert!(found[1].0, "{}", found[1].1);
}

#[test]
fn what_is_missing_is_named() {
    let sources: Vec<_> = REFUSED.iter().map(|(source, _)| format!("{IMPORTS}{source}\n")).collect();
    for ((source, parts), (ok, text)) in REFUSED.iter().zip(check("decidable_refused", &sources)) {
        assert!(!ok, "accepted: {source}");
        for part in *parts { assert!(text.contains(part), "{source}\nexpected: {part}\n{text}"); }
    }
}
