//! `h.f(…)` where the type of `h` is a name for something else, and `f * g` for
//! functions. `docs/language/calls-and-bundles-design.md` explains them.
mod programs;
use programs::{check, wrong_refusals};

const BELOW: &str = "import std::algebra::field;
import std::core;
fn Below<K: OrderedField>(f, g: K → K) → Sort { ∀ x: K, f(x) < g(x) }
theorem Below::add<K: OrderedField>({ f, g, p, q: K → K }, h: Below(f, g), i: Below(p, q)): Below(f + p, g + q) { λ x => by linarith(h(x), i(x)) }
theorem Below::shift<K: OrderedField>({ f: K → K }, c: K, pos: 0 < c): Below(f, f + c) { λ x => by linarith }
theorem Below::scale<K: OrderedField>({ f, g: K → K }, h: Below(f, g), c: K, pos: 0 < c, big: f(0) < c): Below(f, g) { h }
theorem level<K: OrderedField>(c: K): Below(λ _ => c, λ _ => c + 1) { λ x => by linarith }
";

#[test]
fn methods_and_operators_on_functions() {
    let (ok, text) = check("calls", &[include_str!("calls.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn a_method_that_is_not_there() {
    let on = |goal: &str, proof: &str| format!("theorem t<K: OrderedField>(f, g, p, q: K → K, c, x: K, h: Below(f, g), i: Below(p, q), pos: 0 < x): {goal} {{ {proof} }}");
    let refused = [
        (on("Below(f, g)", "h.foo(i)"), "error: `Below(f, g)` has no `foo`, and there is no `Below::foo`\n"),
        (on("Below(f, g)", "h.shift(c)"), "error: `Below::shift` takes no `Below`, so it can't follow a dot. Write `Below::shift(…)`\n"),
        (on("0 <= x", "pos.le_of_lt"), "error: `0 < x` has no `le_of_lt`. It is a law of the class: `K.le_of_lt(pos)`\n"),
        (on("0 <= x", "pos.foo"), "error: `0 < x` has no `foo`\n"),
        (on("0 <= x", "K.thrice(x)"), "error: no class of `K` has `thrice`\n"),
        // The order is the one of the statement, and it is shown as it was written.
        (on("Below(f + p, g + q)", "i.add(h)"), "expected: Below(f + p, g + q)\n   found: Below(p + f, q + g)\n"),
        // What is left out before a dot has to be in scope.
        (on("Below(f + p, g + q)", "h.scale(c).add(i)"), "error: `h.scale` needs these, and nothing in scope proves them:\n"),
        // A number before the dot is read without the goal.
        (on("Below(λ _ => 1 + f(0), λ _ => 2 + g(0))", "level(1).add(λ _ => h(0))"),
            "error: there is no instance of `OrderedField<Nat>`. Nothing says which type `1` has here, so it is a `Nat`. Write the type, as in `(1: T)`\n"),
    ];
    wrong_refusals("methods", BELOW, &refused.each_ref().map(|(source, why)| (source.as_str(), *why)));
}

/// `CommMonoid<u64>(?op)` is asked for in the same call as the loop with `?op`. The loop comes first,
/// or every loop on `u64` would be taken for a sum.
#[test]
fn a_loop_says_which_operation_needs_laws() {
    let (ok, text) = check("lanes", &[include_str!("lanes.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
    let hash = "import std::data::lanes;\nfn mixed(h, x: u64) → u64 { (h ⊕ x) * 31 }\nfn hash(xs: List<u64>) → u64 { let mut h = 0; for x in xs { h := mixed(h, x); } h }\n";
    wrong_refusals("lanes-hash", hash, &[
        ("theorem t(xs: List<u64>, fits: xs.len() < pow(2, 64)): ∃ fast: u64, hash(xs) = fast { ⟨_, Loop::each_in_lanes(4, by omega, xs, 0, fits)⟩ }",
            "error: there is no instance of `CommMonoid<u64>(mixed)`\n"),
        // Said out loud, it's the same sentence.
        ("theorem t(xs: List<u64>, fits: xs.len() < pow(2, 64)): ∃ fast: u64, hash(xs) = fast { ⟨_, Loop::each_in_lanes(4, by omega, op := mixed, xs, 0, fits)⟩ }",
            "error: there is no instance of `CommMonoid<u64>(mixed)`\n"),
    ]);
}

/// An instance about a function that is left out: `Block(n, m, λ i h => ?f(?x(i, h)))` for
/// `at(xs, i, h).resize(64)`. What `?f` can't see is what it takes.
#[test]
fn the_parts_of_a_loop_are_instances() {
    let all = include_str!("rounds.hthr");
    let (ok, text) = check("rounds", &[all.to_owned()]).remove(0);
    assert!(ok, "{text}");
    let parts = all.split("// ## ").next().unwrap();
    let loops = "fn mixed(h, x: u64) → u64 { (h ⊕ x) * 31 }\nfn hash(xs: List<u64>) → u64 { let mut h = 0; for x in xs { h := mixed(h, x); } h }\n\
        fn sums(xs: List<u64>) → u64 { let mut total = 0; let mut sums = 0; for x in xs { total := total + x; sums := sums + total; } sums }\n\
        fn turned(m: Nat, out: Buffer(u64, m)) → Buffer(u64, m) { let mut out = out; for i in m { out[i] := out[m - 1 - i]; } out }\n";
    let found = |what: &str, ty: &str| format!("theorem t(xs: List<u64>, fits: xs.len() < pow(2, 64)): ∃ fast: {ty}, {what} = fast {{ ⟨_, each_rounds(4, by omega, xs, fits)⟩ }}");
    wrong_refusals("rounds-refused", &format!("{parts}{loops}"), &[
        (&found("hash(xs)", "u64"), "error: there is no instance of `Lanes::Round<u64>(4, xs.len(), |n, x, h| mixed(x, xs[n]), 0)`\n"),
        // The second total adds up the first.
        (&found("Loop::run(sums::loop, (xs, (0, 0)))", "(total: u64, sums: u64)"), "(x.total + xs[n], x.sums + (x.total + xs[n])), (0, 0))`\n"),
        // It looks at a place that the same round may have written.
        ("theorem t(m: Nat, out: Buffer(u64, m), fits: m < pow(2, 64)): ∃ fast: Buffer(u64, m), turned(m, out) = fast { ⟨_, count_rounds(4, m, by omega, fits)⟩ }",
            "Buffer::set(m, x, n, x[m - 1 - n], _), out)`\n"),
    ]);
}

#[test]
fn a_receiver_that_changes_is_a_variable() {
    wrong_refusals("lent", "import std::core;\nstruct Log { count: Nat }\nfn Log::write(n: Nat, to: &mut Log) { to = Log(count := n); }\n", &[
        ("fn f(log: Log) → Log { log.write(3); log }", "error: `log` can't be lent, since it isn't `mut`."),
        ("fn f(log: Log) → Log { Log(count := 1).write(3); log }", "error: `write` changes the value before the dot, so that has to be a variable or a field of one\n"),
    ]);
}

#[test]
fn an_operator_with_no_meaning_for_functions() {
    let on = |goal: &str| format!("theorem t<K: OrderedField>(f, g: K → K, u: Nat → K → K, n: Nat → Nat): {goal} {{ ?goal }}");
    let refused = [
        // Written out this is clear, and guessing hides mistakes.
        (on("u * f = u"), "error: type mismatch\n"),
        (on("(f + n) = f"), "expected: K -> K\n   found: Nat -> Nat\n"),
        (on("(f ∘ n) = f"), "expected: K\n   found: Nat\n"),
        (on("f <= g"), "error: `<=` has no meaning on `K -> K`."),
        (on("f ≈ g"), "error: no class gives `≈` a meaning for `K -> K`\n"),
        (on("(f / g) = f"), "error: nothing here says that `g(x)` is above or below 0\n"),
    ];
    wrong_refusals("pointwise", BELOW, &refused.each_ref().map(|(source, why)| (source.as_str(), *why)));
}

/// `f * g` for a function made of operators on functions, also if a lambda was
/// written, and values where a function is applied.
#[test]
fn goals_show_operators_on_functions() {
    let on = |goal: &str| format!("theorem t<K: OrderedField>(f, g: K → K, c, y: K, pos: 0 < c, P: (K → K) → Sort): {goal} {{ ?goal }}");
    let refused = [
        (on("P(f ^ 2 * g - 3 * f)"), "\ngoal: P(f ^ 2 * g - 3 * f)\n"),
        (on("P(-(f - g) / c + 1)"), "\ngoal: P(-(f - g) / c + 1)\n"),
        (on("P(λ x => f(x) * (g(x) + c))"), "\ngoal: P(f * (g + c))\n"),
        // This uses its argument in another way.
        (on("P(λ x => f(x) * x)"), "\ngoal: P(|x| f(x) * x)\n"),
        (on("0 < (f * g - f)(y)"), "\ngoal: 0 < f(y) * g(y) - f(y)\n"),
    ];
    wrong_refusals("shown", "import std::algebra::field;\n", &refused.each_ref().map(|(source, why)| (source.as_str(), *why)));
}
