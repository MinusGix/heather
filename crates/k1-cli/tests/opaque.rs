//! `out: &mut impl Write`: a type of its own that has no name, as `<W: Write>` gives it one.
mod programs;
use programs::check;

const IMPORTS: &str = "import std::std;\nimport std::algebra::order;\n";

#[test]
fn it_is_a_parameter_without_a_name() {
    let (ok, text) = check("opaque", &[include_str!("opaque.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    ("fn f → List<impl Order> { [] }", &["expected a result without `impl`: whoever calls this wouldn't learn which type it is", "`fn f<R: Read>(…) → R`"]),
    ("struct S { x: impl Order }", &["`impl` stands only in the type of a parameter of a `fn` or `theorem`", "`<W: Write>`"]),
    ("theorem t: ∀ x: impl Order, x <= x { by linarith }", &["`impl` stands only in the type of a parameter"]),
    ("fn f(h: ∀ x: impl Order, x <= x) → ℕ { 1 }", &["`impl` stands only in the type of a parameter"]),
    ("fn f(n: ℕ := impl Order) → ℕ { n }", &["`impl` stands only in the type of a parameter"]),
    ("namespace N(x: impl Order) { fn f → ℕ { 1 } }", &["`impl` stands only in the type of a parameter"]),
    ("fn f(x: impl Nope) → ℕ { 1 }", &["unknown name `Nope`"]),
    // A goal has the type at the parameter, and not once more as a name with an instance.
    ("theorem t(x: impl Order): x <= x { ?goal }", &["goal: x <= x\ncontext:\n  x: impl Order\n"]),
    ("fn f(x: impl Order) → ℕ { x }", &["expected: Nat\n   found: impl Order\n"]),
    ("fn same<A>(x, y: A) → ℕ { 1 }\nfn f(x: impl Order, y: impl Order) → ℕ { same(x, y) }",
        &["expected: impl Order\n   found: impl Order\neach `impl` is a type of its own. If both are the same type, give it a name, as in `<A: Order>`\n"]),
    ("fn f(x, y: impl Type) → ℕ { if x = y { 1 } else { 0 } }", &["Add `Decidable(=)` to `impl Type`, or write `impl DecEq`\n"]),
    ("fn f(x, y: impl Order) → ℕ { if x < y { 1 } else { 0 } }", &["Add `Decidable(<)` to `impl Order`, or write `impl Compare`\n"]),
];

#[test]
fn what_is_refused_says_why() {
    let sources: Vec<_> = REFUSED.iter().map(|(source, _)| format!("{IMPORTS}{source}\n")).collect();
    for ((source, parts), (ok, text)) in REFUSED.iter().zip(check("opaque_refused", &sources)) {
        assert!(!ok, "accepted: {source}");
        for part in *parts { assert!(text.contains(part), "{source}\nexpected: {part}\n{text}"); }
    }
}
