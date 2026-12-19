//! Concrete counterexamples on failing automation (`crates/elab/src/counterexample.rs`,
//! issues/tactics-differential-counterexample-diagnostics.md): a refused
//! `omega`, `bv_omega` or `by` tactic names the values under which every
//! hypothesis holds and the goal is false. The Heather-level corpus is
//! `lib/_tests/std/tactic/counterexample_tests.hthr` (`grind`, `cs_grind`);
//! this file pins what only Rust can see: the exact lines, that a true goal
//! gets none, and that a passing proof runs no search at all.
//!
//! The axes of docs/testing-generated-terms.md: an arithmetic goal found by
//! small values and one only a model reaches, word arithmetic, data goals
//! (`List`, `Option`, an enum, a record) reached through a tactic's failure,
//! and negative controls (a true goal, passing proofs whose searches fail
//! inside).

use std::sync::OnceLock;

use heather_elab::{ElabError, Elaborator, SemanticImage};

use crate::support;

const MODULES: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
    ("option", include_str!("../../../lib/std/core/option.hthr")),
    ("pair", include_str!("../../../lib/std/core/pair.hthr")),
    ("list", include_str!("../../../lib/std/data/list.hthr")),
    ("relation", include_str!("../../../lib/std/relation/relation.hthr")),
    ("relation_props", include_str!("../../../lib/std/relation/relation_props.hthr")),
    ("algebra_rel", include_str!("../../../lib/std/algebra/algebra_rel.hthr")),
    ("algebra", include_str!("../../../lib/std/algebra/algebra.hthr")),
    ("morphism", include_str!("../../../lib/std/algebra/morphism.hthr")),
    ("int", include_str!("../../../lib/std/num/int.hthr")),
    ("omega", include_str!("../../../lib/std/tactic/omega.hthr")),
    ("char", include_str!("../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../lib/std/text/string.hthr")),
    ("tactic", include_str!("../../../lib/std/tactic/tactic.hthr")),
    ("solver_laws", include_str!("../../../lib/std/tactic/solver_laws.hthr")),
    ("reflect_kit", include_str!("../../../lib/std/tactic/reflect_kit.hthr")),
    ("when", include_str!("../../../lib/std/core/when.hthr")),
    ("collection_api", include_str!("../../../lib/std/data/collection_api.hthr")),
    ("nat_map", include_str!("../../../lib/std/data/nat_map.hthr")),
    ("bitvec", include_str!("../../../lib/std/bitvec/bitvec.hthr")),
    ("bitvec_nat", include_str!("../../../lib/std/bitvec/bitvec_nat.hthr")),
    ("bitvec_resize", include_str!("../../../lib/std/bitvec/bitvec_resize.hthr")),
    ("bitvec_shift_nat", include_str!("../../../lib/std/bitvec/bitvec_shift_nat.hthr")),
    ("cutsat_cert", include_str!("../../../lib/std/tactic/cutsat_cert.hthr")),
    ("cutsat_solver", include_str!("../../../lib/std/tactic/cutsat_solver.hthr")),
    ("cutsat_refs", include_str!("../../../lib/std/tactic/cutsat_refs.hthr")),
    ("cutsat_reify", include_str!("../../../lib/std/tactic/cutsat_reify.hthr")),
    ("cutsat_diag", include_str!("../../../lib/std/tactic/cutsat_diag.hthr")),
    ("cutsat", include_str!("../../../lib/std/tactic/cutsat.hthr")),
    ("bitvec_omega", include_str!("../../../lib/std/tactic/bitvec_omega.hthr")),
];

const PREFIX: &str = "import logic;\nimport bool;\nimport nat;\nimport int;\nimport list;\nimport option;\n\
import omega;\nimport bitvec;\nimport bitvec_nat;\nimport bitvec_omega;\nimport tactic;\n";

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn elaborator() -> Elaborator {
    BASE.get_or_init(|| support::semantic_test_base(MODULES).semantic_image()).elaborator()
}

fn message(error: ElabError) -> String {
    match error {
        ElabError::Elab { msg, .. } => msg,
        other => other.to_string(),
    }
}

fn refused(what: &str, body: &str) -> String {
    let source = format!("{PREFIX}\n{body}\n");
    message(elaborator().elab_module_source("probe", &source).expect_err(what))
}

fn checks(what: &str, body: &str) {
    let source = format!("{PREFIX}\n{body}\n");
    elaborator()
        .elab_module_source("probe", &source)
        .unwrap_or_else(|error| panic!("{what} did not check: {}", message(error)));
}

/// The `counterexample: …` line and the lines indented under it.
fn counterexample(msg: &str) -> Option<String> {
    let start = msg.find("\ncounterexample: ").or_else(|| msg.find("\npossible counterexample: "))?;
    Some(msg[start + 1..].to_string())
}

fn expect_counterexample(what: &str, body: &str, lines: &[&str]) {
    let before = heather_elab::counterexample::searches();
    let msg = refused(what, body);
    let found = counterexample(&msg).unwrap_or_else(|| panic!("{what}: no counterexample in:\n{msg}"));
    for line in lines {
        assert!(found.contains(line), "{what}: expected `{line}` in the counterexample:\n{found}");
    }
    assert_eq!(heather_elab::counterexample::searches(), before + 1, "{what}: one failure, one search");
}

#[test]
fn counterexample_suite() {
    missing_nat_bound();
    bound_only_a_model_reaches();
    missing_int_premise();
    word_overflow();
    tactic_failures_on_data();
    no_counterexample_for_a_true_goal();
    passing_proofs_run_no_search();
}

#[test]
fn budget_is_local_to_a_module_pass() {
    let mut elab = elaborator();
    let before = heather_elab::counterexample::searches();
    let mut many = String::from("import omega;\n");
    for i in 0..257 {
        many.push_str(&format!("theorem bad{i}(n: Nat): n = 1 {{ omega }}\n"));
    }
    let errors = elab.check_module_source("many", &many);
    assert_eq!(errors.len(), 257);
    assert_eq!(heather_elab::counterexample::searches(), before + 256);
    assert!(counterexample(&message(errors.into_iter().last().unwrap())).is_none());

    let mut errors = elab.check_module_source("next", "import omega;\ntheorem other(n: Nat): n = 1 { omega }");
    assert_eq!(errors.len(), 1);
    assert!(message(errors.pop().unwrap()).contains("counterexample: n = 0"));
    assert_eq!(heather_elab::counterexample::searches(), before + 257);
}

#[test]
fn isolated_proof_edits_get_independent_counterexample_budgets() {
    use heather_elab::decl_record::{DeclRecord, DeclReplayProvider, ProofPrefix};
    use heather_elab::LintProfile::Default;
    use std::collections::BTreeMap;

    // Check the same two declarations over one immutable base. Replay
    // only the first, so the second can be edited in isolation.
    struct Replay(Vec<DeclRecord>, Option<ProofPrefix>);
    impl DeclReplayProvider for Replay {
        fn lookup(&mut self, _: &Elaborator, _: &str, _: &str)
            -> Option<(&DeclRecord, BTreeMap<usize, usize>)> { None }
        fn proof_edit(&self) -> Option<(&[DeclRecord], usize, isize)> { Some((&self.0, 1, 0)) }
        fn proof_prefix(&mut self) -> Option<&mut Option<ProofPrefix>> { Some(&mut self.1) }
        fn lookup_ordered(&mut self, _: &Elaborator, i: usize)
            -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
            assert_eq!(i, 0);
            let r = &self.0[i];
            Some((r, r.dep_positions.iter().map(|&a| (a, a)).collect()))
        }
    }

    let initial = elaborator();
    let original = "import omega;\ntheorem needs(n: Nat, h: n = 1): 7 = 7 { refl }\n\
        theorem chosen(n: Nat): 7 = 7 { needs(1, refl) }";
    let first = initial.fork().elab_modules_on_demand(
        &[("m", original, Default)], &[0], None, true,
    ).unwrap();
    let mut replay = Replay(first.records, None);
    let edited = original.replace("needs(1, refl)", "needs( 1,refl)");
    let checked = initial.fork().elab_modules_on_demand(
        &[("m", &edited, Default)], &[0], Some(&mut replay), true,
    ).unwrap();
    let mut prefix = replay.1.unwrap();
    let broken = original.replace("needs(1, refl)", "needs(n, omega)");
    for attempt in 1..=257 {
        let result = prefix.recheck_opaque(&initial, &[("m", &broken, Default)], 0, &checked.records[1])
            .expect("an edit with no new demands");
        let error = message(result.err().expect("incorrect proof"));
        assert!(error.contains("counterexample: n = 0"), "edit {attempt}: {error}");
    }
}

/// The motivating failure: `l < na + nd` from `l <= na + nd`.
fn missing_nat_bound() {
    expect_counterexample(
        "a missing strict bound",
        "theorem t(na, nd, l: Nat, h: l <= na + nd): l < na + nd { omega }",
        &[
            "counterexample: na = 0, nd = 0, l = 0",
            "hypothesis holds: h: `l <= na + nd` is `0 <= 0`",
            "the goal is false there: `l < na + nd` is `0 < 0`",
        ],
    );
}

/// `l = 50` is past every small value: only CutSat's model, confirmed by
/// evaluation, finds it.
fn bound_only_a_model_reaches() {
    expect_counterexample(
        "a far bound",
        "theorem t(l: Nat, h: l <= 100): l < 50 { omega }",
        &["counterexample: l = 50", "`l < 50` is `50 < 50`", "found by an integer model"],
    );
}

fn missing_int_premise() {
    expect_counterexample(
        "an integer strictness",
        "theorem t(a, b: Int, h: a <= b, k: 0 <= a): a < b { omega }",
        &["counterexample: a = 0, b = 0", "hypothesis holds: k: `0 <= a` is `0 <= 0`"],
    );
}

/// `u64` addition that wraps: the values, the two sides, and where the
/// modular sum leaves the mathematical one.
fn word_overflow() {
    expect_counterexample(
        "a u64 sum without a no-overflow premise",
        "theorem t(a, b: BitVec(64)): (a.add(b)).toNat() = a.toNat() + b.toNat() { bv_omega }",
        &[
            "counterexample: a = 18446744073709551615 (2^64 - 1), b = 1",
            "is `0 = 18446744073709551616`",
            "overflow: `a + b` wraps around: 18446744073709551615 (2^64 - 1) + 1 = 18446744073709551616 in Nat, but 0 in BitVec(64)",
        ],
    );
}

/// Any `by` tactic's final failure is searched, whatever the tactic: here
/// one that always fails, over data the evaluator computes.
fn tactic_failures_on_data() {
    expect_counterexample(
        "a list equation",
        "theorem t(xs: List<Nat>): xs.append(Cons(0, Nil)) = Cons(0, xs) { by fail(\"stuck\", []) }",
        &["counterexample: xs = [1]", "LHS `xs ++ [0]` = [1, 0], RHS `Cons(0, xs)` = [0, 1]"],
    );
    expect_counterexample(
        "an option default",
        "theorem t(o: Option<Nat>, n: Nat): o.unwrap_or(n) = n { by fail(\"stuck\", []) }",
        &["counterexample: o = Some(0), n = 1", "`unwrap_or(o, n) = n` is `0 = 1`"],
    );
    expect_counterexample(
        "an enum",
        "inductive Dir { North, South }\n\
         fn Dir::flip(d: Dir) → Dir { match d { North => South, South => North } }\n\
         theorem t(d: Dir): d.flip() = d { by fail(\"stuck\", []) }",
        &["counterexample: d = North", "= South, RHS `d` = North"],
    );
    expect_counterexample(
        "a record with a hypothesis",
        "record Span2 { base: Nat, len: Nat }\n\
         theorem t(s: Span2, i: Nat, h: s.base <= i): i < s.base + s.len { by fail(\"stuck\", []) }",
        &["counterexample: s = Span2(0, 0), i = 0", "hypothesis holds: h"],
    );
}

/// A true goal the tactic cannot prove: the search runs and says nothing,
/// never "no counterexample" as if that were a proof.
fn no_counterexample_for_a_true_goal() {
    let before = heather_elab::counterexample::searches();
    for body in [
        "theorem t(xs: List<Nat>): xs.append(Nil) = xs { by fail(\"stuck\", []) }",
        "theorem t(a, b: Nat, h: a < b): a + 1 <= b { by fail(\"stuck\", []) }",
    ] {
        let msg = refused("a true goal", body);
        assert!(!msg.contains("counterexample"), "a true goal got a counterexample:\n{msg}");
    }
    assert_eq!(heather_elab::counterexample::searches(), before + 2);
}

/// Passing proofs whose searches fail on the way (a tactic's alternatives,
/// an argument's default, `omega` on several goals, a branch equation
/// derived from a passing `fn` whose `omega` needs the branch's test) run
/// no search: it happens only once a refusal leaves the item being checked.
fn passing_proofs_run_no_search() {
    let before = heather_elab::counterexample::searches();
    checks(
        "passing proofs",
        "theorem a(na, nd, l: Nat, h: l < na + nd): l < na + nd { omega }\n\
         theorem b(x: Nat, h: x <= 3): x < 4 { omega }\n\
         theorem c(xs: List<Nat>): xs = xs { by first_of([fail(\"first\", []), reflexivity()]) }\n\
         theorem d(a, b: BitVec(64), h: a.toNat() + b.toNat() < 18446744073709551616): (a.add(b)).toNat() = a.toNat() + b.toNat() { bv_omega }\n\
         fn pick(x: Nat, h: x < 5 := omega) → Nat { x }\n\
         fn below_bool(x, n: Nat) → Bool { if 0 < n { let below: (x % n < n) = omega; True } else { False } }\n\
         theorem e(): pick(3) = 3 { refl }",
    );
    assert_eq!(heather_elab::counterexample::searches(), before, "a passing proof ran a counterexample search");
}
