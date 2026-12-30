//! Comparing the values of one's own types, and what is said where that isn't possible.
mod programs;
use programs::{check, check_files, wrong_refusals};

#[test]
fn own_types_are_compared() {
    let (ok, text) = check("equality", &[include_str!("equality.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// `f(k, p)` and `f(k, q)` are one term if `p` and `q` prove the same `∥P∥`.
#[test]
fn two_proofs_in_bars_are_one() {
    let (ok, text) = check("bars", &[include_str!("bars.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Nothing else is taken for the same: not a proof without bars, nor one of
/// something else, nor a value.
#[test]
fn other_arguments_still_differ() {
    wrong_refusals("bars-refused", "import std::num;\n", &[
        ("theorem t(n: ℕ, P: n < 3 → Sort, p, q: n < 3, h: P(p)): P(q) { h }", "error: type mismatch\n"),
        ("theorem t(n: ℕ, f: (k: ℕ) → ∥k < n∥ → ℕ, i, j: ℕ, p: ∥i < n∥, q: ∥j < n∥, h: f(i, p) = 0): f(j, q) = 0 { h }", "error: type mismatch\n"),
        ("theorem t(P: ∥0 < 1∥ → Sort, p: ∥0 < 1∥, q: ∥0 < 2∥, h: P(p)): P(q) { h }", "error: type mismatch\n"),
        // A term is shown without the proof, unless that has a name.
        ("fn f(k, n: ℕ, h: ∥k < n∥) → ℕ { k + n } theorem t(k, n: ℕ, h: k + 1 < n): f(k, n, by omega) = 1 { by omega }", "counterexample to f(k, n, _) == 1"),
        ("fn f(k, n: ℕ, h: ∥k < n∥) → ℕ { k + n } theorem t(k, n: ℕ, h: ∥k < n∥): f(k, n, h) = 1 { by omega }", "counterexample to f(k, n, h) == 1"),
        ("import std::data; theorem t(xs: List<ℕ>, i: ℕ, h: i + 1 < xs.len()): xs[i] < 2 { by omega }", "counterexample to xs[i] < 2"),
        // Only what can be tested gets out of its bars.
        ("theorem t(P: Sort, h: ∥P∥): P { h }", "error: type mismatch\n"),
        ("theorem t(P, Q: Sort, h: ∥P ∧ Q∥): P { h.left }", "expected: P\n   found: Squash(P)\n"),
        ("theorem t(P: ℕ → Sort, h: ∥∃ i: ℕ, P(i)∥): ∥∃ i: ℕ, P(i)∥ { h.proof }", "the type of `proof` mentions the value that is in bars"),
        ("fn f(k, n: ℕ, h: ∥k < n∥) → ℕ { if k < n { k } else { 0 } } theorem small(k, n: ℕ, h: k < n): f(k, n, h) <= n { by omega } register omega small;",
            "Take it in bars too, as `h: ∥i < n∥`"),
        ("theorem t(f: ℕ → ℕ → ℕ, k, p, q: ℕ, h: f(k, p) = 0): f(k, q) = 0 { by omega }", "error: omega: counterexample to f(k, q) == 0"),
    ]);
}

/// The test is an ordinary function, so there is machine code for it.
#[test]
fn a_comparison_has_machine_code() {
    let (ok, text) = check("equality-native", &["import std::word;
import native::native;
import native::forms;
inductive Color { Red, Green }
generate decidable_eq(Color);
struct Point { x: u64, y: u64 }
generate decidable_eq(Point);
fn color(x: u64) → Color { if x == 0 { Red } else { Green } }
fn colors(x, y: u64) → u64 { if color(x) = color(y) { 1 } else { 2 } }
fn colors::native → Native(colors) { by read }
fn turned(x, y: u64) → Bool { Point::mk(x, y) == Point::mk(y, x) }
fn turned::native → Native(turned) { by read }
".to_owned()]).remove(0);
    assert!(ok, "{text}");
}

const TYPES: &str = "import std::core; import std::num; import std::data;
inductive Color { Red, Green }
generate decidable_eq(Color);
inductive Tree<A> { Leaf, Node(left: Tree<A>, value: A, right: Tree<A>) }
generate decidable_eq(Tree);
struct F { color: Color, f: ℕ → ℕ }
";

/// Each source, after the types above, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    ("generate decidable_eq(F);",
        "f0.hthr:7:1: error: `decidable_eq` can't be generated for this type: the field `f` of `F` is a function\n"),
    ("struct G { color: Color, f: F } generate decidable_eq(G);",
        ":33: error: the field `f` of `G` can't be compared: there is no instance of `DecEq<F>`\n"),
    ("inductive H<A> { None1, Some1(first: A, rest: List<F>) } generate decidable_eq(H);",
        "error: the field `rest` of `Some1` can't be compared: there is no instance of `DecEq<List<F>>`\n"),
    ("struct D { n: ℕ, h: n = 3 } generate decidable_eq(D);",
        "error: `decidable_eq` can't be generated for this type: the type of the field `h` of `D` mentions another field\n"),
    ("inductive V(n: ℕ) { V1 } generate decidable_eq(V);",
        "error: `decidable_eq` can't be generated for this type: `V` has a parameter that isn't a type, or more than 8\n"),
    ("generate decidable_eq(G); struct G { x: ℕ }",
        "f5.hthr:7:1: error: there is no type `G` before this line\n"),
    ("generate equality(Color); fn wrong → ℕ { missing }",
        ".hthr:7:1: error: there is no generator `equality`. There are `decidable_eq`, `show` and `ext`\n"),
    ("generate equality(Color); fn wrong → ℕ { missing }",
        ".hthr:7:42: error: unknown name `missing`\n"),
    // Without an instance for the parameter there is none for the tree.
    ("fn same<A>(a, b: Tree<A>) → Bool { a == b }",
        "this proposition has no `Decide` instance, so it can't be tested: a == b\n"),
    ("theorem t: Node(Leaf, Red, Leaf) = Node(Leaf, Green, Leaf) { by decide }",
        "error: this is false: Node(Leaf<Color>, Red, Leaf) == Node(Leaf, Green, Leaf)\n"),
    ("theorem t: 3 < 4 ∧ (Red = Red ∨ (∃ x: ℕ, x < 0)) { by decide }",
        "error: this proposition has no `Decide` instance, so it can't be tested: ∃ x: Nat, x < 0\n"),
    ("theorem t: 40 < 7 { by decide }",
        "error: this is false: 40 < 7\n"),
    ("theorem t(c: Color): Red = c { by decide }",
        "error: `decide` has to compute whether this is true, and that depends on something unknown: Red == c\n"),
    ("theorem t(f, g: ℕ → ℕ): f = g { by decide }",
        "error: this proposition has no `Decide` instance, so it can't be tested: f == g\n"),
    // The name of an argument, or an equation.
    ("theorem t(x: ℕ, h: x = 3): 0 = 0 { have both: And(x = 3, 0 = 0) := ⟨h, Refl()⟩; Refl() }",
        "error: there is no parameter `x` here. If this argument is an equation, write it in parentheses: `(x = …)`\n"),
];

#[test]
fn what_can_not_be_compared_is_told() { wrong_refusals("equality-refused", TYPES, REFUSED) }

/// The instance is there for whoever imports the type.
#[test]
fn the_instance_comes_with_the_type() {
    let (ok, text) = check_files("equality", &[
        "import std::core; inductive Color { Red, Green } generate decidable_eq(Color);".to_owned(),
        "import std::core; import a; struct Two { a: Color, b: Color } generate decidable_eq(Two);".to_owned(),
        "import std::core; import a; import b; fn same(x, y: Two) → Bool { x == y } theorem t: same(⟨Red, Red⟩, ⟨Red, Green⟩) = false { Refl() }".to_owned(),
    ]);
    assert!(ok, "{text}");
}

#[test]
fn refl_fills_default_proofs_before_checking() {
    let src = "\
        import std::core;\n\
        import std::num;\n\
        import std::tactic::ground;\n\
        fn halvings(n: ℕ) → ℕ decreases n { if n < 2 { 0 } else { halvings(n - 2) + 1 } }\n\
        fn positive(n: ℕ, pos: 0 < n := by omega) → ℕ { n }\n\
        theorem found: halvings(positive(5)) = 2 { Refl() }\n\
        theorem local_found: 0 = 0 {\n\
            have h: halvings(positive(5)) = 2 := Refl();\n\
            Refl()\n\
        }\n".to_owned();
    let (ok, text) = check("refl_default_proof", &[src]).remove(0);
    assert!(ok, "{text}");
}

