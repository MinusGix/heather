//! What a user of `ground` sees when it can't prove a goal.
//! `lib/std/tactic/ground/tests.hthr` has the goals that it proves.
use std::{fs, path::PathBuf, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const HEAD: &str = "import std::tactic::ground;\nimport std::num::nat;\n";

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

/// Check these sources, and give the output for each.
fn check(name: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-ground-{}-{name}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let out = sources.iter().enumerate().map(|(i, source)| {
        let file = dir.join(format!("goal{i}.hthr"));
        fs::write(&file, source).unwrap();
        let out = Command::new(binary()).args(["check", "--root"]).arg(format!("{ROOT}/lib"))
            .arg("--cache").arg(dir.join("cache")).arg(&file).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }).collect();
    fs::remove_dir_all(&dir).unwrap();
    out
}

fn refused(name: &str, goals: &[(&str, &[&str])]) {
    let sources: Vec<_> = goals.iter().map(|(goal, _)| format!("{HEAD}{goal}\n")).collect();
    for ((goal, wanted), (ok, text)) in goals.iter().zip(check(name, &sources)) {
        assert!(!ok, "{goal}: {text}");
        for part in *wanted { assert!(text.contains(part), "{goal}: no `{part}` in\n{text}") }
    }
}

#[test]
fn a_recursive_arm_uses_its_own_arguments() {
    let prefix = "fn pick(n: ℕ) → ℕ → ℕ → ℕ {
        match n { 0 => λ a _ => a, _ + 1 with (ih) => λ a b => ih(b, a) }
    }";
    let sources = ["y", "x"].map(|result| format!(
        "{HEAD}{prefix}\ntheorem t(x, y: ℕ): pick(3, x, y) = {result} {{ by ground(pick) }}\n"
    ));
    let results = check("pick", &sources);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground: can't prove"), "{}", results[1].1);

    // The same arm is entered twice. Only the unused arguments may
    // differ when taking the result of a previous substitution.
    let sources = ["y, x", "x, y"].map(|args| format!(
        "{HEAD}{prefix}\ntheorem t(x, y: ℕ, R: ℕ → ℕ → Type, h: R(x, y)): R(pick(2, x, y), pick(2, {args})) {{ by ground(pick) }}\n"
    ));
    let results = check("repeat", &sources);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground: can't prove `R(x, x)`"), "{}", results[1].1);
}

#[test]
fn a_conjunction_can_finish_a_rewrite_that_ran_out_of_fuel() {
    // Computing up(4096) uses the allowance for trying the equations
    // alone. The pair and e suffice, without computing up(1000000).
    let sources = [("y = z", "1000000"), ("x = x", "0")].map(|(last, n)| format!(
        "{HEAD}
        fn up(n: ℕ) → ℕ {{ match n {{ 0 => 0, k + 1 => Succ(up(k)) }} }}
        fn one_less(n: ℕ) → ℕ {{ match n {{ 0 => 0, Succ(k) => k }} }}
        theorem t(x, y, z, w: ℕ, e: one_less(x) = up(4096),
            pair: up(4096) = y ∧ {last}, around: up({n}) = w): one_less(x) = z {{
            by ground(up, e, pair)
        }}\n"
    ));
    let results = check("conjunction", &sources);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground: can't prove"), "{}", results[1].1);
}

#[test]
fn a_path_through_nested_conjunctions_leaves_its_endpoints_alone() {
    let source = format!("{HEAD}
        fn up(n: ℕ) → ℕ {{ match n {{ 0 => 0, k + 1 => up(k) + 1 }} }}
        fn one_less(n: ℕ) → ℕ {{ match n {{ 0 => 0, Succ(k) => k }} }}
        theorem t(x, y, z, w: ℕ, e: one_less(x) = up(1000000),
            pair: up(1000000) = y ∧ (y = up(1000000) ∧ y = z), around: up(1000000) = w): one_less(x) = z {{
            by ground(up, e, pair)
        }}\n");
    let results = check("nested_conjunction", &[source]);
    assert!(results[0].0, "{}", results[0].1);
}

#[test]
fn equality_paths_use_only_connected_endpoints() {
    // A cycle, edges in both directions and two common applications.
    // Dropping the bridge leaves the endpoints in different components.
    let sources = [", cd: c = d", ""].map(|bridge| format!(
        "{HEAD}theorem t<A>(f, g: A → A, a, b, c, d, e: A, ab: a = b, cb: c = b, ac: a = c, ed: e = d{bridge}):
            g(f(a)) = g(f(e)) {{ by ground }}\n"
    ));
    let results = check("path", &sources);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground: can't prove"), "{}", results[1].1);
}

#[test]
fn a_late_equation_wakes_earlier_facts_across_blocks() {
    // Learn all the calls first. Removing and requeuing one of them
    // changes the positions of the rest, including the one we need.
    let mut binders = String::new();
    let mut names = Vec::new();
    for i in 0..80 {
        binders.push_str(&format!(", h{i}: f(x({i})) = y({i})"));
        names.push(format!("h{i}"));
    }
    for i in [3, 70, 0, 65, 79, 15, 20, 40, 51, 8, 9, 63, 64] {
        binders.push_str(&format!(", e{i}: x({i}) = {i}"));
        names.push(format!("e{i}"));
    }
    let names = names.join(", ");
    let sources = [79, 70].map(|n| format!(
        "{HEAD}theorem t(f, x, y: Nat → Nat{binders}): f(79) = y({n}) {{ by ground({names}) }}\n"
    ));
    let results = check("wake", &sources);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground:"), "{}", results[1].1);
}

#[test]
fn a_derived_negation_needs_its_guard() {
    let sources = ["true", "false"].map(|guard| format!(
        "{HEAD}theorem t(a, b, c: Bool, h: c = true → ((if b {{ a }} else {{ false }}) = true → Empty),
            p: c = {guard}, q: a = true): b = false {{ by ground(h, p, q) }}\n"
    ));
    let results = check("negation", &sources);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground:"), "{}", results[1].1);
}

#[test]
fn postponed_proofs_keep_the_final_goal_and_context() {
    let prelude = "fn twice(n: Nat) → Nat { n + n }
theorem use_it(n, r: Nat, p: twice(n) = r): r = twice(n) { by ground(p) }";
    let sources = ["by ground", "by ground()", "by { ground }"].map(|tactic| format!(
        "{HEAD}{prelude}\ntheorem t(n: Nat, h: n < 3): Unit {{ let e := use_it(n, _, {tactic}); () }}\n"
    ));
    for (ok, text) in check("postponed", &sources) {
        assert!(!ok && text.contains("ground: the goal isn't known in full: twice(n) == ?")
            && text.contains("h: n < 3"), "{text}");
    }
}

#[test]
fn what_is_left_is_shown() {
    refused("left", &[
        // The case that fails, with what is known in it.
        ("theorem a(f: Nat → Nat, b: Bool, h: f(0) == 3): (if b { f(0) } else { 4 }) == 3 { by ground() }", &["ground: can't prove `Empty`", "b := false", "f(0) := 3"]),
        // Nothing in scope has the type `f.kept(i)`, which can be a claim or data. This left a hole for the kernel to find.
        ("struct Way(b: Nat) { kept: Nat → Sort, back: ∀ i: Nat, kept(i) → b = i }\ntheorem moved({ b: Nat }, i: Nat, f: Way(b), kept: f.kept(i)): b = i { f.back(i, kept) }\ntheorem a({ b: Nat }, i: Nat, f: Way(b)): b = i { by ground(moved(i, f)) }", &["ground: can't prove `b == i`"]),
        ("theorem b(m, n: Nat, h: m < n): m + 2 ≤ n { by ground() }", &["ground: can't prove `m + 2 <= n`", "m < n"]),
    ]);
}

/// A condition with `¬` in it isn't known because a part of it is.
#[test]
fn half_a_condition_is_not_enough() {
    let goals = [("P ∧ ¬Q", "p: P"), ("P ∧ ¬Q", "n: ¬Q"), ("¬(P ∧ Q)", "p: P"), ("¬(P ∨ Q)", "n: ¬Q"), ("¬¬P", "q: Q"), ("¬(P ∧ ¬Q)", "p: P")]
        .map(|(condition, known)| format!("theorem a(P, Q, U: Sort, h: {condition} → U, {known}): U {{ by ground() }}"));
    refused("half", &goals.each_ref().map(|goal| (&**goal, &["ground: can't prove `U`"][..])));
}

/// A witness that only one part of the goal speaks for is a wrong guess, and the message doesn't show what
/// is left of it. If there is just one, it does.
#[test]
fn a_wrong_witness_proves_nothing() {
    let left: &[&str] = &["ground: can't prove `∃"];
    refused("witness", &[
        ("theorem a(P, Q: Nat → Type, h: P(3), k: Q(4)): ∃ x: Nat, P(x) ∧ Q(x) { by ground }", &["ground: can't prove `Q(3)`"]),
        ("theorem a(P: Nat → Type): ∃ x: Nat, P(x) { by ground }", left),
        ("theorem a(P: Nat → Nat → Type, h: ∃ x: Nat, P(x, x)): ∃ x: Nat, P(x, 0) { by ground }", left),
        ("theorem a(u, v, w: Nat, R: Nat → Type, h: R(u), k: R(v)): ∃ x, y: Nat, w = x + y ∧ R(x) ∧ R(y) { by ground }", left),
        // The rule goes from left to right, and `Q` says nothing of `P`.
        ("theorem a(P, Q: Nat → Type, h: ∀ n: Nat, P(n) ↔ Q(n), k: Q(3)): ∃ x: Nat, P(x) ∧ x = 4 { by ground(h) }", &["ground: can't prove `Q(4)`"]),
    ]);
}

/// What `w` is known to be stays closed, and in the goal the branches of `wide` are open. It's the same value.
/// This is here and not in the library, since the small kernel takes long to compute it.
#[test]
fn a_witness_is_found_behind_a_branch() {
    let source = "import std::std;\nimport std::word;
fn wide(c: u32) → List<u8> { if c < 10 { [c.truncate()] } else if c < 20 { [(c / 10).truncate(), c.truncate()] } else { [c.truncate(), c.truncate(), c.truncate()] } }
theorem same(P, Q: ℕ → Type, h: ∀ c: ℕ, P(c) ↔ Q(c)): ∀ w: List<ℕ>, (∃ c: ℕ, w = (wide(BitVec::of_nat(c)) ++ []).map(λ b => b.to_nat()) ∧ P(c)) ↔ ∃ c: ℕ, w = (wide(BitVec::of_nat(c)) ++ []).map(λ b => b.to_nat()) ∧ Q(c) { λ _ => by ground(h) }\n";
    let (ok, text) = &check("branch", &[source.into()])[0];
    assert!(ok, "{text}");
}

#[test]
fn a_rule_that_fits_nowhere_is_named() {
    refused("rules", &[
        ("theorem a(f: Nat → Nat, x, y: Nat, h: f(x) == y, p: y == 0): f(y) == 0 { by ground(h, then = p) }", &["ground: no rule fits a part of `f(y) == 0`"]),
    ]);
    let missing = check("import", &["theorem a(n: Nat): n == n { by ground() }\n".into()]);
    assert!(!missing[0].0 && missing[0].1.contains("std::tactic::ground"), "{}", missing[0].1);
}

// This used to overflow the stack, and `heather` ended without saying where.
#[test]
fn a_computation_that_goes_too_deep_is_refused() {
    refused("deep", &[
        ("fn up(n: Nat) → Nat { match n { 0 => 0, k + 1 => up(k) + 1 } }\n\ntheorem a: up(1000000) == 1000000 { by ground }", &["error: elaboration exceeded its limit (depth)", "by ground"]),
    ]);
}

/// `ground(e, then = ...)` and `ground(e, at = ...)` respect dependent types and proofs in bars.
#[test]
fn then_and_at_respect_dependent_types_and_bars() {
    let ok_sources = [
        // Dependent type: `b: Boxed(n)` fixes `f(n, b)`, while the RHS `n` is rewritten to `m`.
        format!("{HEAD}struct Boxed(n: Nat) {{ x: Nat }}\ntheorem dep_then(n, m: Nat, b: Boxed(n), f: ∀ k: Nat, Boxed(k) → Nat, e: n == m, p: f(n, b) == m): f(n, b) == n {{ by ground(e, then = p) }}\n"),
        // Same via `at =` on a hypothesis.
        format!("{HEAD}struct Boxed(n: Nat) {{ x: Nat }}\ntheorem dep_at(n, m: Nat, b: Boxed(n), f: ∀ k: Nat, Boxed(k) → Nat, e: n == m, p: f(n, b) == n): f(n, b) == m {{ by ground(e, at = p) }}\n"),
        // Proof in bars: `get(xs, i, |h|)` transports its squashed proof along `e: i == j`.
        format!("{HEAD}import std::data::list::buffer;\nimport std::word;\ntheorem bars_then(xs: Buffer(u64, 8), i, j: u64, h: i.to_nat() < 8, k: j.to_nat() < 8, e: i == j, p: xs[j] == 0): xs[i] == 0 {{ by ground(e, then = p) }}\n"),
    ];
    for (source, (ok, text)) in ok_sources.iter().zip(check("dep_ok", &ok_sources)) {
        assert!(ok, "{source}\n{text}");
    }
    // When `n` only occurs inside a fixed dependent application, `ground(e, then = ...)` refuses cleanly instead of emitting an ill-typed `J`.
    refused("dep_fixed", &[
        ("struct Boxed(n: Nat) { x: Nat }\ntheorem a(n, m: Nat, b: Boxed(n), P: Nat → Sort, f: ∀ k: Nat, Boxed(k) → Nat, e: n == m, p: P(f(n, b))): P(f(n, b)) { by ground(e, then = p) }", &["ground: no rule fits a part of `P(f(n, b))`"]),
    ]);
}

#[test]
fn a_shared_sum_still_counts_both_addends() {
    let sum = |x, n| format!("{}{x}{}", "twice(".repeat(n), ")".repeat(n));
    let src = |a, b| format!(
        "{HEAD}fn twice(x: ℕ) → ℕ {{ x + x }}\n\
         theorem t(x: ℕ): {a} ≤ {b} {{ by ground(twice) }}\n"
    );
    let results = check("sums", &[src(sum("x", 8), sum("x + 1", 8)), src(sum("x", 5), sum("x", 4))]);
    assert!(results[0].0, "{}", results[0].1);
    assert!(!results[1].0 && results[1].1.contains("ground: can't prove"), "{}", results[1].1);
}

#[test]
fn the_step_for_repeated_calls_must_hold_for_arbitrary_inputs() {
    let prefix = "fn twice(x: ℕ) → ℕ { x + x }
        fn stop(x: ℕ) → ℕ { 0 }";
    let src = |goal| format!("{HEAD}{prefix}\ntheorem t(x, y: ℕ): {goal} {{ by ground(twice, stop) }}\n");
    let results = check("repeated", &[
        src("twice(twice(x)) < twice(twice(x + 1))"),
        src("x ≤ twice(twice(x))"),
        src("(twice(twice(twice(x))) + twice(twice(twice(y))) + 3) % 4 = 3"),
        // The base comparison is false. Opening the calls can still prove the goal.
        src("stop(stop(x + 1)) ≤ stop(stop(x))"),
        format!("{HEAD}{prefix}\ntheorem t(x, y: ℕ, h: x < y): twice(twice(x)) < twice(twice(y)) {{ by ground(h, twice) }}\n"),
        src("stop(stop(x)) < stop(stop(x + 1))"),
        src("x ≤ stop(stop(x))"),
        src("(twice(twice(twice(x))) + 1) % 4 = 2"),
    ]);
    for (ok, text) in &results[..5] { assert!(*ok, "{text}") }
    for (ok, text) in &results[5..] { assert!(!ok && text.contains("ground: can't prove"), "{text}") }
}

/// Failing `linear(..., more = false)` must not poison `linear(..., more = true)` in `ground`.
#[test]
fn numbers_more_false_does_not_poison_more_true() {
    let source = format!("{HEAD}import std::word;\ntheorem byte_overflow(w: u8, P: Sort, h1: 256 <= w.to_nat(), h2: 255 <= w.to_nat()): P {{ by ground() }}\n");
    let (ok, text) = &check("more_cache", &[source])[0];
    assert!(ok, "{text}");
}

/// Cyclic `register omega` assumptions must not stack-overflow, and `Or` elimination in `omega`
/// must work for `Sort(1)` and universe-polymorphic goals.
#[test]
fn omega_facts_cycle_guard_and_higher_sort_or() {
    let sources = [
        "import std::num::nat;\ntheorem id_le(a, b: Nat, h: a <= b): a <= b { h }\nregister omega id_le;\ntheorem uses_cycle(a, b: Nat, h: a <= b): a <= b + 1 { by omega }\n".into(),
        "import std::num::nat;\nimport std::core::logic;\ntheorem or_poly.[u](n: Nat, h: (n < 0) ∨ (n < 0)): Empty.[u] { by omega }\ntheorem or_sort1(n: Nat, h: (n < 0) ∨ (n < 0)): Empty.[1] { by omega }\n".into(),
    ];
    for (source, (ok, text)) in sources.iter().zip(check("omega_facts", &sources)) {
        assert!(ok, "{source}\n{text}");
    }
}

/// Generic function instantiations can build guards without panicking.
#[test]
fn guard_supports_generic_instantiations() {
    let source = "import std::word;\nimport native::native;\nimport native::forms;\nimport native::guard;\nfn keep<A>(x: A, n: u64, small: n < 10) → A { x }\nfn keep_u64::native → Native(keep<u64>) { by read }\nfn keep_u64::guard → Guard(keep_u64::native) { by read }\nfn keep_u8::native → Native(keep<u8>) { by read }\nfn keep_u8::guard → Guard(keep_u8::native) { by read }\n".into();
    let (ok, text) = &check("generic_guard", &[source])[0];
    assert!(ok, "{text}");
}
