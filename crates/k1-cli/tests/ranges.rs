//! `∀ i < n, P`, `∃ i <= n, P` and `∀ x ∈ s, P`.
mod programs;
use programs::check;

const IMPORTS: &str = "import std::data::list::annotate;\nimport std::algebra::bound;\nimport std::word;\n";

#[test]
fn a_bound_variable_can_have_a_range() {
    let (ok, text) = check("ranges", &[include_str!("ranges.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// `∑` hands the proof to the terms if the function behind it is declared that way.
#[test]
fn the_terms_of_a_sum_can_get_the_proof() {
    let library = include_str!("sums_that_know.hthr");
    let with = |text: &str| format!("{library}\n{text}\n");
    let refused: [(&str, &[&str]); 3] = [
        ("theorem t(xs: List<ℕ>): ∑ i < xs.len(), xs[i + 1] = 0 { ?goal }", &["nothing here shows that this position is in range: counterexample to i + 1 < xs.len()"]),
        ("theorem t(xs: List<ℕ>, f: (i: ℕ) → i < xs.len() → ℕ): ∑ i < xs.len(), ∑ j < i, xs[j] = ∑ i < 3, i + ∑ j < xs.len(), f(j, _) { ?goal }",
            &["\ngoal: (∑ i < xs.len(), (∑ j < i, xs[j])) == (∑ i < 3, i + (∑ j < xs.len(), f(j, _)))\n"]),
        ("fn t(n: ℕ, F: ℕ → Sort, f: (i: ℕ) → F(i)) → ℕ { ∑ i < n, f(i) }", &["the terms of `∑` have one type, and this one has the type `F(i)`, which depends on `i`"]),
    ];
    let sources: Vec<_> = std::iter::once(library.to_owned()).chain(refused.iter().map(|x| with(x.0))).collect();
    let mut found = check("sums_that_know", &sources);
    let (ok, text) = found.remove(0);
    assert!(ok, "{text}");
    for ((source, reasons), (ok, text)) in refused.iter().zip(found) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}

/// Only what the sign itself needs is there.
#[test]
fn it_loads_what_it_stands_for() {
    let sources = ["theorem t(n: ℕ): ∃ i < n + 1, i = 0 { ⟨0, by omega, Refl()⟩ }", "theorem t(xs: List<ℕ>, h: ∃ x ∈ xs, x = 0): ∃ x ∈ xs, x = 0 { h }"];
    for (source, (ok, text)) in sources.iter().zip(check("ranges_alone", &sources.map(|s| format!("import std::data::list::annotate;\n{s}\n")))) {
        assert!(ok, "{source}\n{text}");
    }
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    ("theorem t<K: OrderedField>(xs: List<K>, x: K, h: ∀ i < xs.len(), ∃ j <= i, xs[i] ≈ x): ∀ y ∈ xs, ∃ e < x, e < y { ?goal }",
        &["\ngoal: ∀ y ∈ xs, ∃ e < x, e < y\n", "\n  h: ∀ i < xs.len(), ∃ j <= i, xs[i] ≈ x"]),
    // A function that gives a value, a proof that is an argument, and a bound that doesn't say the type.
    ("theorem t<K: OrderedField>(f: ∀ i: ℕ, i < 3 → ℕ, g: ∀ i: ℕ, ∀ h: i < 3, f(i, h) = 0, k: ∀ x: K, x < 3 → x < 4): 1 = 2 { ?goal }",
        &["\n  f: (i: Nat) -> i < 3 -> Nat\n", "\n  g: ∀ i < 3, f(i, _) == 0\n", "\n  k: (x: K) -> x < 3 -> x < 4"]),
    ("theorem t(n: ℕ): ∀ i, j < n, i = j { ?goal }", &["expected `:`, or one name before the range, as in `∀ i < n, ∀ j < n, …`, found `<`\n"]),
    ("theorem t(n: ℕ): ∀ x ∈ n, x = x { ?goal }", &["`∈` has no meaning on `Nat`"]),
    ("theorem t(b: Bool): ∀ x < b, x = x { ?goal }", &["`<` has no meaning on `Bool`"]),
    // Goals show both kinds of `∃` as they were written, and `_` for a proof that has no name.
    ("theorem t(xs: List<ℕ>, n: ℕ): ∃ i < xs.len(), ∃ j <= i, ∀ k < j, ∃ l < n, xs[k] = xs[j] ∧ l = i { ?goal }",
        &["\ngoal: ∃ i < xs.len(), ∃ j <= i, ∀ k < j, ∃ l < n, xs[k] == xs[j] ∧ l == i\n"]),
    ("theorem t(n: ℕ, f: (i: ℕ) → i < n → ℕ): ∃ i < n, f(i, _) = 1 { ?goal }", &["\ngoal: ∃ i < n, f(i, _) == 1\n", "\n  f: (i: Nat) -> i < n -> Nat"]),
    ("theorem t(xs: List<ℕ>): ∃ i < xs.len(), xs[i + 1] = 1 { ?goal }", &["nothing here shows that this position is in range: counterexample to i + 1 < xs.len()"]),
];

#[test]
fn what_the_ranges_refuse_and_how_goals_show_them() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("{IMPORTS}{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_ranges", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}
