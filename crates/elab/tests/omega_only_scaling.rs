//! Cost rail for `omega_only(h…)` (issues/omega-listed-facts-only.md): a
//! narrowed call reads the facts it lists and what its own certificate
//! binds, so what it reads of the context is the same whether the context
//! holds no unrelated facts or forty. `omega(h…)` beside it reads all of
//! them, which is the control that the unrelated facts are there to read.
//!
//! The measure is `OmegaPhases::locals_read`, a count of the locals the
//! reconstruction resolved and read as candidate facts (each case split
//! reads the context again), so the rail is exact rather than timed. The
//! unrelated facts are `Int` inequalities over products and conjunctions of
//! them, the shape of the `Rat` facts that made a `creal` call three times
//! dearer (docs/library/creal.md, "Cost"). Behaviour, including the
//! negative controls, is `lib/_tests/std/tactic/omega_only_tests.hthr`.

use std::sync::OnceLock;

use heather_elab::{Elaborator, OmegaReport, SemanticImage};

use crate::support;

/// The same prefix, in the same order, as `omega_fact_arguments.rs`, so the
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

/// A theorem whose goal needs `h` (and, for the split, `k`), with `noise`
/// unrelated facts in scope: half parameters, half block `let`s, each over
/// products of `Int`s and some of them conjunctions.
fn source(noise: usize, call: &str) -> String {
    let mut params = String::from("x, y: Nat, a, b, c, d: Int, h: x <= y, k: x ≠ y");
    let mut lets = String::new();
    for i in 0..noise {
        let fact = if i % 3 == 0 {
            format!("a * b + OfNat({i}) <= c * d ∧ c * a < d * b + OfNat({i})")
        } else {
            format!("a * c + OfNat({i}) <= b * d")
        };
        if i % 2 == 0 {
            params.push_str(&format!(", u{i}: {fact}"));
        } else {
            params.push_str(&format!(", p{i}: {fact}"));
            lets.push_str(&format!("    let v{i}: ({fact}) = p{i};\n"));
        }
    }
    format!(
        "import logic;\nimport bool;\nimport nat;\nimport int;\nimport omega;\n\
         theorem t({params}): x < y {{\n{lets}    {call}\n}}\n"
    )
}

/// What one written call cost, over its whole certificate: the locals read
/// by every call in it (a goal's negation and each split's branch are calls
/// of their own, each with its report), and the outermost call's report.
struct Cost {
    locals_read: u64,
    assumptions: usize,
    atoms: usize,
    calls: usize,
}

fn cost(src: &str) -> Cost {
    let mut e = base();
    e.take_omega_reports();
    e.elab_module_source("m", src).unwrap_or_else(|err| panic!("expected this to check, got: {err}\n{src}"));
    let reports: Vec<OmegaReport> = e.take_omega_reports();
    assert_eq!(reports.iter().filter(|r| r.phases.depth == 0).count(), 1, "one written call");
    Cost {
        locals_read: reports.iter().map(|r| r.phases.locals_read).sum(),
        assumptions: reports.iter().map(|r| r.assumptions).sum(),
        atoms: reports.iter().map(|r| r.atoms).sum(),
        calls: reports.len(),
    }
}

#[test]
fn a_narrowed_call_reads_the_same_whatever_else_is_in_scope() {
    let quiet = cost(&source(0, "omega_only(h, k)"));
    let noisy = cost(&source(40, "omega_only(h, k)"));
    assert_eq!(
        quiet.locals_read, noisy.locals_read,
        "omega_only read {} locals with no noise and {} with forty unrelated facts",
        quiet.locals_read, noisy.locals_read,
    );
    assert_eq!(quiet.assumptions, noisy.assumptions);
    assert_eq!(quiet.atoms, noisy.atoms);
    assert_eq!(quiet.calls, noisy.calls);
    // The goal is a disequality's split: the narrowed call still reads its
    // own branches' assumptions, so it reads something.
    assert!(quiet.locals_read > 0);
}

#[test]
fn the_unnarrowed_call_reads_the_noise() {
    // The control: the same goal through `omega(h, k)` reads every local,
    // so the forty facts are there to be skipped.
    let quiet = cost(&source(0, "omega(h, k)"));
    let noisy = cost(&source(40, "omega(h, k)"));
    assert!(
        noisy.locals_read >= quiet.locals_read + 40,
        "omega read {} locals with no noise and {} with forty unrelated facts",
        quiet.locals_read, noisy.locals_read,
    );
    let narrowed = cost(&source(40, "omega_only(h, k)"));
    assert!(narrowed.locals_read < noisy.locals_read);
}
