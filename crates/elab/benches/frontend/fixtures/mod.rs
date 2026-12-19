//! The fixture families, and the two ways a fixture runs a source file.
//!
//! Both ways are real user latency, and which one a family uses is a
//! statement about what it measures:
//!
//! - [`fresh_closure_runner`] builds a **new prelude'd elaborator per run**
//!   and feeds it a whole import closure, which is exactly what
//!   `heather check <file>` does per root file (`crates/cli/src/main.rs`).
//!   The corpus uses it, because the corpus number is meant to be the number
//!   a user waits for. A one-file corpus entry is a one-module closure.
//! - [`cloned_runner`] clones a prelude'd elaborator instead. Measured
//!   2026-08-04: building the prelude is ~100 µs, cloning one is ~104 ns —
//!   a thousandfold, and both numbers are in the report (`corpus/prelude`
//!   has a case for each). 100 µs is nothing against `ir_v1.hthr` and
//!   everything against a generated fixture at its smallest size, and a
//!   fixed cost under a log-log fit does not merely add noise, it
//!   *flattens the exponent* — which is the number this suite reports.
//!   Generated families use it, and their times are therefore "against a
//!   warm prelude".
//!
//! Both are repeatable, which the harness requires: `check_source` mutates
//! the elaborator, so a timed closure may never reuse one.

use std::cell::{Cell, RefCell};
use heather_kernel::rc::Rc;
use std::time::Instant;

use heather_elab::{Elaborator, IndexedRoute, SemanticImage, stats};
use heather_syntax::parse_file;

use crate::harness::{Family, Phases};

pub mod corpus;
pub mod forded;
pub mod indexed;
pub mod intricate;
pub mod meta;
pub mod rewriting;
pub mod scale;
pub mod survey;

/// Listing and filtering a family must be cheap even when constructing it
/// validates a whole library closure. The CLI and smoke test share this list
/// of constructors in report order.
pub const FAMILIES: &[(&str, &str, fn() -> Family)] = &[
    ("corpus/prelude", "the per-file fixed cost the CLI pays", corpus::prelude_family),
    ("corpus/module-replay", "one real stdlib closure from source versus safe replay", corpus::module_replay_family),
    ("corpus/parse", "the parser alone over lib/*.hthr", corpus::parse_family),
    ("corpus/check-file", "lib/*.hthr end to end, with the phase split", corpus::check_file),
    ("scale/declarations", "n independent fn+theorem pairs", scale::declarations),
    ("scale/image-first-ordinary", "first suffix declaration over an n-declaration image", scale::image_first_ordinary),
    ("scale/image-first-inductive", "first inductive over an n-type image", scale::image_first_inductive),
    ("scale/wide-inductive", "an inductive with n constructors and its n-arm match", scale::wide_inductive),
    ("scale/certified-dispatch", "an n-row certified lookup and its proofs", scale::certified_dispatch),
    ("forded/computed-arms", "route 2b with n constructors — §14.2's μ multiplier", forded::computed_arms),
    ("forded/occurrences", "n uses of one forded family — the per-use cost", forded::occurrences),
    ("forded/declared-index-tags", "form A swept along the index type — §14.9", forded::declared_index_tags),
    ("forded/declared-index-branching", "the same at a branching index — §14.9's cliff", forded::declared_index_branching),
    ("indexed/arms", "route 1 with n constructors — §10.3's per-occurrence family", indexed::arms),
    ("inductive/isa-declaration", "an n-form instruction type with operand fields, declared", intricate::isa_declaration),
    ("inductive/isa-constructor-use", "four constructor values of an n-form instruction type", intricate::isa_constructor_use),
    ("inductive/isa-opcode-match", "an n-arm match from an instruction type into Nat", intricate::isa_opcode_match),
    ("inductive/isa-roundtrip", "an n-arm rebuild and its identity theorem", intricate::isa_roundtrip),
    ("inductive/wide-lemma", "an n-former syntax and a lemma by cases with one recursive arm per former", intricate::wide_lemma),
    ("inductive/enum-equality", "n²-arm decidable equality on an n-constructor enum", intricate::enum_equality),
    ("inductive/record-fields", "a k-field record: literal, projection, rebuild, frame", intricate::record_fields),
    ("inductive/mutual-declaration", "a group of m mutual sorts, declared", intricate::mutual_declaration),
    ("inductive/mutual-recursion", "structural recursion over an m-member mutual group", intricate::mutual_recursion),
    ("inductive/typed-syntax", "intrinsically typed terms with n constructors", intricate::typed_syntax),
    ("inductive/function-fields", "an IWf-on-W family with n function-field constructors", intricate::function_fields),
    ("meta/nested-inference", "d nested implicit instantiations", meta::nested_inference),
    ("rewrite/fa", "g(f^n(a)) = g(a) by n rewrites — mengine rewrite_fa", rewriting::rewrite_fa),
    ("rewrite/repeat-mod", "(…(b mod p)…) mod p by n−1 rewrites — mengine repeat_mod", rewriting::rewrite_repeat_mod),
    ("rewrite/let-addr0", "every + 0 out of a k-let chain — mengine addr0_let_in", rewriting::rewrite_let_addr0),
    ("rewrite/let-nary", "3 lets of arity n rewritten away — mengine rewrite_nm", rewriting::rewrite_let_nary),
    ("rewrite/setoid-let-addr0", "a k-let chain along a relation, rewritten once at its bottom", rewriting::rewrite_setoid_let_addr0),
    ("let/fan", "k lets each using the last twice", rewriting::let_fan),
    ("let/dep", "fan with an unused refl proof let per link", rewriting::let_dep),
    ("let/under", "fan with a λ between every link", rewriting::let_under),
    ("let/stmt", "a k-let chain equal to itself by refl", rewriting::let_stmt),
    ("match/arm-checks", "k fallback checks inside a plain match's arm (control: match/plain-checks)", survey::match_arm_checks),
    ("match/plain-checks", "the same k fallback checks outside any match (the control)", survey::match_plain_checks),
    ("match/arm-type-size", "32 fallback checks in a plain match's arm, over types of size s", survey::match_arm_type_size),
    ("loops/word-body", "k word-field assignments in a `for` over words", survey::loops_word_body),
];

/// The smoke test forks one checked prelude for the generated families.
/// Corpus cases that measure fresh construction call `with_prelude` directly.
pub fn prelude() -> Elaborator {
    let build = || Elaborator::with_prelude().expect("the prelude must check");
    if crate::harness::smoke() {
        static IMAGE: std::sync::OnceLock<SemanticImage> = std::sync::OnceLock::new();
        return IMAGE.get_or_init(|| build().semantic_image()).elaborator();
    }
    build()
}

/// An ordered library prefix used as untimed setup. Only the smoke test
/// shares the test suite's images. The generated source is checked afresh.
fn library_base(modules: &[(&str, &str)]) -> Elaborator {
    if let Some(load) = crate::harness::smoke_base() {
        return load(modules);
    }
    let mut e = prelude();
    for &(name, src) in modules {
        e.elab_module_source(name, src)
            .unwrap_or_else(|err| panic!("benchmark base module `{name}`: {}", err.render(src)));
    }
    e
}

/// Panic unless `src` checks cleanly against a fresh elaborator — the
/// fixture-validation rule, run at setup. A fixture that stopped doing its
/// work gets *faster*, so an unvalidated benchmark reports a win for a bug.
pub fn validate(what: &str, src: &str) -> Elaborator {
    let mut e = prelude();
    let errs = e.check_source(src);
    assert!(
        errs.is_empty(),
        "fixture `{what}` does not check ({} error(s)); first:\n{}",
        errs.len(),
        errs[0].render(src)
    );
    e
}

/// Validate a route-sensitive fixture and assert the declaration took the
/// lowering the fixture claims to measure.
pub fn validate_route(
    what: &str,
    src: &str,
    declaration: &str,
    expected: IndexedRoute,
) -> Elaborator {
    let e = validate(what, src);
    assert_eq!(
        e.indexed_route(declaration),
        Some(expected),
        "fixture `{what}` does not exercise its claimed indexed route"
    );
    e
}

/// Attribute this run's phases — **only on the harness's probe run**, never
/// on a sampled one.
///
/// The parse has to be timed on its own pass: it is a pure function of the
/// source, so a second parse measures the same work the run did, and
/// instrumenting `check_source` from inside would put a branch in the
/// elaborator for the benchmark's benefit. That extra pass costs time, which
/// is precisely why it must not happen inside a sampled round —
/// `crate::harness::probing` is the flag that keeps the two apart.
fn measure_phases(src: &str, cell: &Rc<Cell<Phases>>, total_ns: u64) {
    if !crate::harness::probing() {
        return;
    }
    let t = Instant::now();
    let parsed = parse_file(src);
    let parse_ns = t.elapsed().as_nanos() as u64;
    assert!(parsed.is_ok(), "a fixture that does not parse");
    cell.set(Phases { parse_ns, kernel_ns: stats::kernel_ns(), total_ns });
}

/// A run over a whole **import closure**, in the order the CLI's loader
/// produces (docs/language/modules-design.md §3.2): dependencies first, root last, one
/// shared elaborator. `ir_v1.hthr` became multi-file when the Nat kit
/// moved to `lib/std/num/nat.hthr`, so the number a user waits for is the closure
/// and not the root — timing the root alone would time a file that no longer
/// checks, and a fixture that stops working gets *faster*.
///
/// The checksum is the number of **Ψ bindings** the closure leaves behind —
/// a count of work *done*, not of errors. An error count is a poor checksum
/// for a corpus case: it is zero both when the closure checks and when a
/// declaration quietly stops being elaborated at all, and a fixture doing
/// less work gets faster. A failed declaration registers nothing (globals and
/// Ψ are touched only after the kernel gate), so any lost declaration moves
/// this number.
/// A checksum is still only a *count*, though, and a count is a poor bug
/// report. The runner therefore also records the first diagnostic it saw,
/// rendered against the module it came from, and
/// [`crate::harness::Case::with_diagnosis`] hands it to the checksum
/// assertion. Diagnosing the stale closure of
/// issues/frontend-bench-ir-closure-stale.md cost a detour that this one line
/// would have saved.
pub fn fresh_closure_runner(
    modules: Vec<Vec<heather_cli::loader::Module>>,
) -> (impl Fn() -> u64, Rc<Cell<Phases>>, Diagnosis) {
    let cell = Rc::new(Cell::new(Phases::default()));
    let out = cell.clone();
    let first: Diagnosis = Rc::new(RefCell::new(None));
    let seen = first.clone();
    // The phase split is attributed against the root's source, which is the
    // file the split is a statement about.
    let root = modules.last().expect("a closure has a root")[0].src.clone();
    let run = move || {
        stats::reset_kernel_ns();
        let t = Instant::now();
        let mut e = Elaborator::with_prelude().expect("prelude");
        if let Err(error) = check_closure(&mut e, &modules)
            && seen.borrow().is_none()
        {
            *seen.borrow_mut() = Some(error);
        }
        let done = e.psi().bindings.len() as u64;
        let total_ns = t.elapsed().as_nanos() as u64;
        measure_phases(&root, &out, total_ns);
        done
    };
    (run, cell, first)
}

/// The first diagnostic a runner saw, if any — written by the run, read by
/// the checksum assertion.
pub type Diagnosis = Rc<RefCell<Option<String>>>;

/// [`validate`] for a closure: every module must check, in order. Returns the
/// closure's Ψ-binding count — the checksum the timed runs must reproduce.
///
/// The heavy corpus cases used to skip this, because validating one meant
/// checking `ir_v1.hthr` and that was ~90 s. It is seconds now (the
/// kernel-side rounds of early August), so the suite's own fixture rule — *a
/// fixture validates before it is timed* — is affordable again, and the
/// exception that let issues/frontend-bench-ir-closure-stale.md's closure fail
/// for a day is gone.
pub fn validate_closure(what: &str, modules: &[Vec<heather_cli::loader::Module>]) -> u64 {
    let mut e = prelude();
    check_closure(&mut e, modules).unwrap_or_else(|err| panic!("fixture `{what}`: {err}"));
    e.psi().bindings.len() as u64
}

fn check_closure(e: &mut Elaborator, modules: &[Vec<heather_cli::loader::Module>]) -> Result<(), String> {
    for group in modules {
        if let [m] = group.as_slice() {
            if let Some(err) = e.check_module_source(&m.name, &m.src).first() {
                return Err(format!("module `{}`: {}", m.name, err.render(&m.src)));
            }
        } else {
            let specs: Vec<_> = group.iter().map(|m| (m.name.as_str(), m.src.as_str())).collect();
            e.elab_cyclic_modules(&specs).map_err(|(i, err)| {
                format!("module `{}`: {}", group[i].name, err.render(&group[i].src))
            })?;
        }
    }
    Ok(())
}

/// A run against a warm prelude: the clone is inside the timing, because it
/// is the price of making the run repeatable and it is microseconds.
pub fn cloned_runner(base: Elaborator, src: String) -> (impl Fn() -> u64, Rc<Cell<Phases>>) {
    let cell = Rc::new(Cell::new(Phases::default()));
    let out = cell.clone();
    let run = move || {
        stats::reset_kernel_ns();
        let t = Instant::now();
        let mut e = base.clone();
        let errs = e.check_source(&src);
        let total_ns = t.elapsed().as_nanos() as u64;
        measure_phases(&src, &out, total_ns);
        errs.len() as u64
    };
    (run, cell)
}

/// A run in a fresh suffix over a captured semantic image. Unlike
/// [`cloned_runner`], this seals module-sized registry deltas before timing,
/// so growth in the imported prefix can expose first-write detachment.
pub fn image_runner(image: SemanticImage, src: String) -> (impl Fn() -> u64, Rc<Cell<Phases>>) {
    let cell = Rc::new(Cell::new(Phases::default()));
    let out = cell.clone();
    let run = move || {
        stats::reset_kernel_ns();
        let t = Instant::now();
        let mut e = image.elaborator();
        let errs = e.check_source(&src);
        let total_ns = t.elapsed().as_nanos() as u64;
        measure_phases(&src, &out, total_ns);
        errs.len() as u64
    };
    (run, cell)
}
