//! Cost rail for pending match equations under a nest of matches
//! (docs/language/matching/dependent-match-compiler-design.md §4.3,
//! issues/omega-not-and-and-bv-omega-induct-shadow.md item 4).
//!
//! A match is elaborated first without its equation, and again with it when a
//! reader (`omega`) asked for it. A reader asks for every pending equation in
//! scope, so in a tower of `n` matches over one `omega` every level used to
//! retry the arms below it again: 2^n runs of the reader, and a 16-deep `Nat`
//! match took 17s (a 64-arm one did not finish). Now a match whose reader also
//! asked for an enclosing match's equation leaves the retry to that match,
//! which binds every equation below it at once.
//!
//! The measure is how many `omega` attempts were exhausted
//! (`take_omega_failure_reports`), so the rail is exact rather than timed.
//! Behaviour is `lib/_tests/std/tactic/omega_tests.hthr` ("Deep match nests").

use std::sync::OnceLock;

use heather_elab::{Elaborator, SemanticImage};

use crate::support;

/// The same prefix, in the same order, as `omega_only_scaling.rs`, so the
/// on-disk image keys are shared.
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
];

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn base() -> Elaborator {
    BASE.get_or_init(|| support::semantic_test_base(MODULES).semantic_image()).elaborator()
}

/// `depth` nested `Nat` matches peeling `n0`, with an `omega` at the bottom
/// that needs every one of their equations (`n0 < depth` and `n0` has
/// `depth` successors).
fn tower(depth: usize) -> String {
    let mut body = String::new();
    for i in 0..depth {
        body.push_str(&format!("match n{i} {{ Zero => refl, Succ(n{}) =>\n", i + 1));
    }
    body.push_str("    { let f: False = omega; false_elim(f) }\n");
    for _ in 0..depth {
        body.push_str("}\n");
    }
    format!(
        "import logic;\nimport bool;\nimport nat;\nimport int;\nimport omega;\n\
         theorem tower(n0: Nat, lt: n0 < {depth}): n0 * 0 = 0 {{\n{body}}}\n"
    )
}

/// How many `omega` runs were exhausted elaborating `src`, which checks.
fn failed_runs(src: &str) -> usize {
    let mut e = base();
    e.take_omega_failure_reports();
    e.elab_module_source("m", src).unwrap_or_else(|err| panic!("expected this to check, got: {err}\n{src}"));
    e.take_omega_failure_reports().len()
}

#[test]
fn a_tower_of_matches_runs_its_reader_a_bounded_number_of_times() {
    let shallow = failed_runs(&tower(4));
    let deep = failed_runs(&tower(12));
    // Before: 2^depth - 1 failed runs (15 at depth 4, 4095 at depth 12).
    assert!(deep <= 4, "a 12-deep tower exhausted `omega` {deep} times (4-deep: {shallow})");
    assert_eq!(shallow, deep, "the failed runs grow with the depth of the tower: {shallow} at 4, {deep} at 12");
}

/// Negative control: the reader at the bottom really needs the equations,
/// so it did fail before they were bound.
#[test]
fn the_reader_needed_the_equations() {
    assert!(failed_runs(&tower(4)) >= 1, "the `omega` at the bottom of the tower never failed");
}
