//! What an arm of a `match` or an `if` knows about the value, and what it
//! doesn't. The part of `docs/proof-guide.md` on `match` has the rule.
mod programs;
use programs::check;

#[test]
fn an_arm_knows_what_the_value_is() {
    let (ok, text) = check("matches", &[include_str!("matches.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // Both facts and the goal say what the value is.
    ("theorem t(n: ℕ, h: 0 < n): n - 2 < n { match n { 0 => ?g, k + 1 => by omega } }", &["unsolved hole `?g`\n", "\ngoal: 0 - 2 < 0\n", "\n  h: 0 < 0"]),
    ("theorem t(n: ℕ, P: Bool → Sort, h: P(zero(n))): P(zero(n)) ∧ 3 = 4 { match zero(n) { true => ?g, false => ?f } }", &["\ngoal: P(false) ∧ 3 == 4\n", "\n  h: P(false)"]),
    // A name for the value doesn't change the facts.
    ("theorem t(n: ℕ, P: Bool → Sort, h: P(zero(n))): P(zero(n)) ∧ 3 = 4 { match e: zero(n) { true => ?g, false => ?f } }", &["\ngoal: P(false) ∧ 3 == 4\n", "\n  h: P(false)", "\n  e: zero(n) == false"]),
    // A call goes on with calls, and not with what those do.
    ("theorem t(k: ℕ, p: ℕ → Bool): count(Succ(k), p) <= k { match p(k) { true => ?g, false => ?f } }", &["\ngoal: count(k, p) <= k\n"]),
    // Nothing is known about another value, nor about a claim that is wrong.
    ("theorem t(n, m: ℕ, h: 0 < m): 0 < n { match n { 0 => by omega, k + 1 => by omega } }", &["omega: counterexample to 0 < 0"]),
    ("theorem t(a, b: ℕ): most(a, b) <= a { if h: a <= b { by omega } else { by omega } }", &["omega: counterexample to b <= a"]),
    ("theorem t(c: Bool, P: Sort, no: c = false → P): P { match h: c { true => no(h), false => no(h) } }", &["type mismatch\n", "\nexpected: true == false\n   found: true == true"]),
    ("theorem t(n: ℕ, P: Sort, no: zero(n) = false → P): P { match h: zero(n) { true => no(h), false => no(h) } }", &["type mismatch\n", "\nexpected: true == false\n   found: zero(n) == true"]),
    // A fact that comes later takes the steps of the arm, and is still wrong.
    ("theorem t(a, b, c: ℕ, h: c < most(a, b)): a <= b ∨ c < b { if first: a <= b { Inl(first) } else { Inr(h) } }", &["type mismatch\n", "\n   found: ?6 ∨ c < most(a, b)"]),
    ("theorem t(a, b: ℕ): a <= b ∨ most(a, b) = b { if first: a <= b { Inl(first) } else { Inr(Refl()) } }", &["`Refl()`"]),
    // The rest of a call has its name, also if it passes on something else.
    ("fn up(n, a, b: ℕ) → ℕ { match n generalizing (b) { 0 => 0, _ + 1 with (more) => if a <= b { 1 } else { more(b + 1) } } }\n\
      theorem t(n, a, b: ℕ): up(Succ(Succ(n)), a, b) = 1 { if a <= b { Refl() } else { ?g } }", &["\ngoal: up(Succ(n), a, b + 1) == 1\n"]),
    // Only the call that chooses takes a step, also in the second `if`.
    ("fn pick(a, b, c: ℕ) → ℕ { if a = 0 { c } else { if b = 0 { most(a, c) } else { a } } }\n\
      theorem t(a, b, c: ℕ, h: zero(c) = false): zero(pick(a, b, c)) = false { if a = 0 { h } else { if b = 0 { ?f } else { ?h } } }",
        &["\ngoal: zero(most(a, c)) == false\n"]),
    // Where the name of an equation makes no sense.
    ("fn f(a, b: ℕ) → ℕ { match h: (a, b) { (0, _) => 1, (_, _) => 2 } }", &["`match h: …` takes one value. Match on the others inside the arms\n"]),
    ("fn f(n: ℕ) → ℕ { match n: λ (k: ℕ) => ℕ { _ => 0 } }", &["Write `as` before a type for its result"]),
    // The name of the value would mean the one from outside, also where the recursive result is made. Every arm counts.
    ("inductive T { leaf, one(t: T) }\nfn f(t: T) → T { match t { one(_) with (ih) => ih, _ => t } }",
        &[":57: error: `t` is the value from outside this `match`, also in the recursive result `ih`. \
            If you mean that one, name it before the `match`: `let whole := t;`. \
            If you mean the value at this point, call `f` itself instead of using `with (ih)`\n"]),
    ("fn f(n: ℕ) → ℕ { match n { 0 => 0, _ + 1 with (less) => less + n } }", &["`n` is the value from outside this `match`, also in the recursive result `less`."]),
    // Not in the function's own `match`, and for a name that `let` gives.
    ("fn f(n: ℕ) → ℕ { let m := n + 1; match m { 0 => 0, _ + 1 with (ih) => ih + m } }",
        &["`m` is the value from outside", "If you mean the value at this point, make this a function that calls itself, instead of using `with (ih)`\n"]),
    // The other meaning ends with its arm.
    ("fn f(n: ℕ) → ℕ { match n { 0 => n, n + 1 with (ih) => ih + n } }", &[":33: error: `n` is the value from outside"]),
    // The case that is missing, as a pattern.
    ("fn f(x: Option<Option<ℕ>>) → ℕ { match x { Some(Some(x)) => x, None => 0 } }", &["missing arm for `Some(None)`\n"]),
    ("fn f(xs, ys: List<ℕ>) → ℕ { match (xs, ys) { ([], _) => 0, ([a, .._], [b, .._]) => 1 } }", &["missing arm for `([_, .._], [])`\n"]),
    ("fn f(n: ℕ, m: Bool) → ℕ decreases n { match (n, m) { (0, _) => 0, (a + 1, true) => f(a, false) } }", &["missing arm for `(_ + 1, false)`\n"]),
    ("fn f(n: ℕ) → ℕ { match n { 0 => 0, 1 => 1, k + 3 => f(k) } }", &["missing arm for `2`\n"]),
    // `let` and `λ` have room for one case.
    ("fn f(xs: List<Option<ℕ>>) → List<ℕ> { xs.map(λ Some(x) => x) }", &["this pattern doesn't fit `None`. Use a `match`, with an arm for each case\n"]),
    ("theorem t(P, Q: Type, h: ∃ x: ℕ, P ∨ Q): ℕ { let ⟨x, Inl(p)⟩ := h; x }", &["this pattern doesn't fit `⟨_, Inr(_)⟩`. Use a `match`"]),
    ("fn f(xs: List<Pair<ℕ, Option<ℕ>>>) → List<ℕ> { xs.map(λ (a, b) => match b { None => a }) }", &["missing arm for `Some(_)`\n"]),
    ("fn f(xs: List<Pair<ℕ, ℕ>>) → List<ℕ> { xs.map(λ (a, b, c) => a) }", &["takes a type with one constructor apart, and `Nat` isn't one\n"]),
    // What was taken apart has no name of its own.
    ("theorem t(P: ℕ → Type): (∃ x: ℕ, P(x)) → ∃ x: ℕ, P(x) { λ ⟨x, p⟩ => ?g }", &["\ncontext:\n  P: Nat -> Type\n  x: Nat\n  p: P(x)\n"]),
    ("theorem t(a: ℕ): a = a { match a: a = a { 0 => Refl(), _ + 1 => Refl() } }", &["expected {, found `=`"]),
];

#[test]
fn an_arm_knows_no_more() {
    let start = "import std::core;\nimport std::num::nat;\nfn zero(n: ℕ) → Bool { match n { 0 => true, _ + 1 => false } }\nfn most(a, b: ℕ) → ℕ { if a <= b { b } else { a } }\n\
        fn count(n: ℕ, p: ℕ → Bool) → ℕ { match n { 0 => 0, k + 1 => match p(k) { true => count(k, p) + 1, false => count(k, p) } } }\n";
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("{start}{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused_matches", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}

/// An arm adds what it knows to what is in scope, and there is no limit to that.
#[test]
fn a_long_proof_can_have_any_number_of_names() {
    let names: Vec<_> = (0..80).map(|i| format!("x{i}")).collect();
    let source = format!("import std::core;\nimport std::num;\nfn small(n: ℕ) → ℕ {{ if n < 5 {{ 0 }} else {{ n }} }}\n\
        theorem t(x, m: ℕ, h: small(x) = m): {}0 = m ∨ x = m {{ λ {} => if x < 5 {{ Inl(h) }} else {{ Inr(h) }} }}\n", "ℕ → ".repeat(80), names.join(" "));
    let (ok, text) = check("many_names", &[source]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn match_keeps_setoid_relation_intact() {
    // [[match-computes-the-goal-too-far]]: `match k` keeps `≈` intact instead of unfolding Matrix/Rat setoid.
    let goals = "import std::linear;\n\
        theorem by_match<K: Semiring>(A: Matrix<K, 2, 2>, k: ℕ): A ^ k ≈ A ^ k {\n\
            match k { 0 => ?a, j + 1 => ?b }\n\
        }\n".to_owned();
    let (ok, text) = check("match_setoid_goal", &[goals]).remove(0);
    assert!(!ok && text.contains("goal: A ^ 0 ≈ A ^ 0") && text.contains("≈ A ^"), "{text}");

    let rat = "import std::num::rat;\n\
        theorem rat_pow(x: Rat, k: ℕ): x ^ k ≈ x ^ k {\n\
            match k { 0 => ?a, j + 1 => ?b }\n\
        }\n".to_owned();
    let (ok, text) = check("match_rat_goal", &[rat]).remove(0);
    assert!(!ok && text.contains("goal: x ^ 0 ≈ x ^ 0") && !text.contains("cross("), "{text}");
}

