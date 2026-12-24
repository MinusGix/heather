//! `a ∈ s`, `s ∪ t`, `s ∩ t`, `s ∖ t`, `s ⊆ t`, `∑ x ∈ s, f(x)`, and `[1, 2]` where a
//! set is expected, for a type that a program declares itself.
mod programs;
use programs::check;

const SETS: &str = include_str!("sets.hthr");

#[test]
fn a_type_can_have_the_signs_of_sets() {
    let (ok, text) = check("sets", &[SETS.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // Goals show the signs, with brackets only where they are needed.
    ("theorem t(s, t, u: Set<ℕ>, h: 2 ∈ s ∪ (t ∩ (u ∖ s)), g: 3 ∉ s): s ∪ (t ∪ u) ⊆ (s ∪ t) ∩ u { ?goal }",
        &["\ngoal: s ∪ (t ∪ u) ⊆ (s ∪ t) ∩ u\n", "\n  h: 2 ∈ s ∪ t ∩ (u ∖ s)\n", "\n  g: 3 ∉ s"]),
    ("theorem t(xs: List<ℕ>, s: FinSet<ℕ>, f: ℕ → ℕ): ∑ x ∈ xs, (f(x) + 1) * 2 = (∑ x ∈ s, ∑ y ∈ xs, x * y) + xs.sum(f) { ?goal }",
        &["\ngoal: (∑ x ∈ xs, (f(x) + 1) * 2) == (∑ x ∈ s, (∑ y ∈ xs, x * y)) + List::sum(xs, f)\n"]),
    ("theorem t(s: Bag<ℕ>, xs: List<ℕ>, h: 1 ∈ s, g: 2 ∉ s): 3 ∈ s ∨ 4 ∈ xs { ?goal }", &["\ngoal: 3 ∈ s ∨ 4 ∈ xs\n", "\n  h: 1 ∈ s\n", "\n  g: 2 ∉ s"]),
    // They show such a literal as it was written, with its type where nothing else says it. A set of a
    // list that isn't written out is the call that it is.
    ("theorem t(r: Row<Row<ℕ, 1>, 2>, s: FinSet<ℕ>, xs: List<ℕ>, h: s = FinSet::of(xs)): r = [[1], [2]] ∧ s ∪ [1, 2] = [] ∧ Row::width<ℕ>([7]) = 1 ∧ 3 ∈ FinSet::of([1, 2]) { ?goal }",
        &["\ngoal: r == [[1], [2]] ∧ s ∪ [1, 2] == [] ∧ Row::width(([7]: Row<Nat>(1))) == 1 ∧ 3 ∈ ([1, 2]: FinSet<Nat>)\n", "\n  h: s == FinSet::of(xs)"]),
    // The set says what the value is, and the first set what the second is.
    ("theorem t(s: Set<ℕ>, x: Bool): x ∈ s { ?goal }", &["type mismatch\n", "\nexpected: Nat\n   found: Bool"]),
    ("theorem t(s: Set<ℕ>, t: Set<Bool>): s ⊆ t { ?goal }", &["type mismatch\n", "\nexpected: Set<Nat>\n   found: Set<Bool>"]),
    ("fn f() → Set<ℕ> { [1, true] }", &["type mismatch\n", "\nexpected: Nat\n   found: Bool"]),
    // Where nothing says that a set is meant, and where it can't be made.
    ("theorem t: [1, 2] ⊆ [1] { ?goal }", &["nothing here says what `⊆` joins, since `[…]` can be a list or a set. Write the type of one, as in `([1, 2]: FinSet<ℕ>)`"]),
    ("theorem t: [1, 2] ∪ [1] = [1, 2] { ?goal }", &["nothing here says what `∪` joins"]),
    ("fn f() → ℕ × ℕ { [1, 2] }", &["type mismatch\n", "\nexpected: Nat × Nat"]),
    // The other operand and the expected type say what the literal is, so they have to fit.
    ("theorem t(p: Pile<ℕ>): [true] + p = p { ?goal }", &["type mismatch\n", "\nexpected: Nat\n   found: Bool"]),
    ("fn f(n: ℕ) → Option<Pile<ℕ>> { match n { 0 => None, _ + 1 => Some([true]) } }", &["type mismatch\n", "\nexpected: Nat\n   found: Bool"]),
    ("fn f → Option<ℕ> { Some([1]) }", &["type mismatch\n", "\nexpected: Nat\n   found: List"]),
    // A list of the wrong length, here and in a row of rows, and one whose length isn't known.
    ("fn f → Row<ℕ, 3> { [1, 2] }", &[":20: error: this list has 2 items, and `Row<Nat>(3)` takes 3\n"]),
    ("fn f → Row<Row<ℕ, 2>, 2> { [[1, 2], [3]] }", &[":37: error: this list has 1 item, and `Row<Nat>(2)` takes 2\n"]),
    ("fn f(xs: List<ℕ>) → Row<ℕ, 5> { [0, ..xs] }", &["nothing here shows that this list fits `Row<Nat>(5)`: counterexample to len(Cons(0, xs)) == 5"]),
    // Types without such a function, and sets without a test or a sum.
    ("theorem t(n: ℕ): 1 ∈ n { ?goal }", &["`∈` has no meaning on `Nat`. A function about that type can have it, as `fn name as ∈(…)`"]),
    ("fn f(s: Set<ℕ>) → ℕ { if 1 ∈ s { 1 } else { 0 } }", &["this proposition has no `Decide` instance, so it can't be tested: 1 ∈ s"]),
    ("theorem t(s: Set<ℕ>): ∑ x ∈ s, x = 0 { ?goal }", &["unknown field or method `sum` on `Set`"]),
    // Which functions can have a sign.
    ("fn Other as ∈(a, b: ℕ) → Sort { a = b }", &["a function is written `∈` for the type that one of its values names, and this one names none"]),
    ("fn other as ∪(a: ℕ, s: Set<ℕ>) → Set<ℕ> { s }", &["a function is written `∪` for the type that its first value names, and this one names none"]),
    ("fn other as ∪(s: Set<ℕ>) → Set<ℕ> { s }", &["`∪` takes two values, and this function takes 1"]),
    ("fn other as ∪(s, t: Set<ℕ>) → Set<ℕ> { s }\ntheorem t(s: Set<ℕ>): s ∪ s = s { ?goal }", &["`∪` has two meanings here, `Set::union` and `other`"]),
    ("theorem t(n: ℕ): ∑ i = n, i = 0 { ?goal }", &["expected `<`, `<=` or `∈` after the name, found `=`"]),
];

#[test]
fn what_the_signs_refuse() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("{SETS}\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_sets", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
    let (ok, text) = check("no_sets", &["theorem t(s, a: Nat): a ∈ s { ?goal }".to_owned()]).remove(0);
    assert!(!ok && text.contains("`∈` has no meaning here: nothing that is imported declares it, as `fn name as ∈(…)` would. `import std::finite;` has the one on finite sets"), "{text}");
}
