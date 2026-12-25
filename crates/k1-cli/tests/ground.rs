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
        let out = Command::new(binary()).args(["check", "--deny-axioms", "--root"]).arg(format!("{ROOT}/lib"))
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
theorem same(P, Q: ℕ → Type, h: ∀ c: ℕ, P(c) ↔ Q(c)): ∀ w: List<ℕ>, (∃ c: ℕ, w = (wide(BitVec::ofNat(c)) ++ []).map(λ b => b.toNat()) ∧ P(c)) ↔ ∃ c: ℕ, w = (wide(BitVec::ofNat(c)) ++ []).map(λ b => b.toNat()) ∧ Q(c) { λ _ => by ground(h) }\n";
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
