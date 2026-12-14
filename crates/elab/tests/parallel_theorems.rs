//! Stage 3 integration tests: parallel elaboration of ordinary proposition
//! leaf theorem bodies (`docs/language/package-order-independence-design.md`
//! §7.3, §9 Stage 3).
//!
//! Verifies:
//! 1. Exact equivalence between `theorem_workers = 1` and `theorem_workers = 4`
//!    (identical Ψ bindings, warnings, errors, and transitive axiom provenance).
//! 2. Soundness: self-referential and mutually circular bogus theorems remain
//!    refused under parallel leaf checking.
//! 3. Real proof & induction leaf theorems running concurrently in both a
//!    single module and a mutually-importing cyclic SCC (`elab_cyclic_modules`).
//! 4. `carries_data` theorems (`record` witness / `Sigma` / `Decidable`),
//!    `evidence theorem`s, and `csimp theorem`s are NOT deferred past items
//!    that unseal or search them.
//! 5. Multiple failing leaf theorems report diagnostics in exact canonical
//!    order regardless of worker completion order, without leaking failed
//!    bindings into Ψ or `Names`.
//! 6. `DeclRecord` capture & replay (`elab_cyclic_modules_cached` +
//!    `replay_scc_records`) and `slice_replay` (`check_module_delta_from`)
//!    with `theorem_workers = 4` match serial output identically.

use std::collections::BTreeMap;

use heather_elab::{
    Elaborator, LintProfile, ModuleDependencyIdentity, SliceReport,
};

use crate::support::{NAT_SUITE, psi_hash};

fn elab_with(workers: usize) -> Elaborator {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_kernel_workers(1);
    e.set_theorem_workers(workers);
    e
}

fn warnings_summary(e: &mut Elaborator) -> Vec<(String, usize, usize)> {
    warnings_of(&e.take_warnings())
}

fn warnings_of(ws: &[heather_elab::Warning]) -> Vec<(String, usize, usize)> {
    ws.iter()
        .map(|w| (w.msg.clone(), w.span.start, w.span.end))
        .collect()
}

/// Many ordinary proposition leaf theorems (induction, equality rewriting,
/// lemmas citing earlier theorems, interleaved with `fn`s) elaborate to
/// identical Ψ bindings, warnings, and hash at width 1 and width 4.
#[test]
fn single_module_equivalence_between_1_and_4_workers() {
    let src = format!(
        "{NAT_SUITE}\n\
         fn double(n: Nat) -> Nat {{ add(n, n) }}\n\
         theorem double_zero(): double(0) = 0 {{ refl }}\n\
         theorem double_one(): double(1) = 2 {{ refl }}\n\
         theorem double_two(): double(2) = 4 {{ refl }}\n\
         theorem add_zero_left(n: Nat): add(0, n) = n {{ refl }}\n\
         theorem add_comm_double(n: Nat): add(n, 0) = add(0, n) {{ add_zero(n) }}\n\
         theorem double_succ(n: Nat): double(Succ(n)) = Succ(Succ(double(n))) {{\n\
             @Nat::cong_succ(add(n, Succ(n)), Succ(add(n, n)), add_succ(n, n))\n\
         }}\n\
         fn triple(n: Nat) -> Nat {{ add(n, double(n)) }}\n\
         theorem triple_zero(): triple(0) = 0 {{ refl }}\n\
         theorem triple_one(): triple(1) = 3 {{ refl }}\n\
         theorem triple_two(): triple(2) = 6 {{ refl }}\n\
         theorem add_assoc_zero(a: Nat, b: Nat): add(add(a, b), 0) = add(a, add(b, 0)) {{\n\
             add_assoc(a, b, 0)\n\
         }}\n"
    );

    let mut e1 = elab_with(1);
    e1.elab_module_source("m", &src).expect("serial check");
    let w1 = warnings_summary(&mut e1);

    for _round in 0..4 {
        let mut e4 = elab_with(4);
        assert_eq!(e4.theorem_workers(), 4);
        e4.elab_module_source("m", &src).expect("parallel check");
        let w4 = warnings_summary(&mut e4);
        assert_eq!(e4.psi(), e1.psi(), "Ψ must match exactly between 1 and 4 theorem workers");
        assert_eq!(psi_hash(e4.psi()), psi_hash(e1.psi()), "exact Ψ hash must match");
        assert_eq!(w4, w1, "warnings must match in exact canonical order");
    }
}

/// Warnings raised inside deferred leaf theorems AND interleaved `fn`s must
/// appear in the exact canonical serial order.
#[test]
fn warnings_from_parallel_leaf_theorems_preserve_canonical_order() {
    let src = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem t1(n: Nat): add(n, 0) = n {
    match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }
}
fn mid(x: Nat) -> Nat {
    let unused_mid = x;
    x
}
theorem t2(n: Nat): n = n {
    let unused_t2 = n;
    refl
}
theorem t3(n: Nat): add(0, n) = n {
    let unused_t3 = n;
    refl
}
fn after(y: Nat) -> Nat {
    let unused_after = y;
    y
}
theorem t4(n: Nat): add(n, 0) = n {
    let unused_t4 = n;
    t1(n)
}
";
    let mut e1 = elab_with(1);
    e1.elab_module_source("m", src).expect("serial");
    let w1 = warnings_summary(&mut e1);

    let mut e4 = elab_with(4);
    e4.elab_module_source("m", src).expect("parallel");
    let w4 = warnings_summary(&mut e4);

    assert_eq!(e4.psi(), e1.psi());
    assert_eq!(w4, w1, "warnings must stay in exact canonical order");
}

/// Axiom provenance — including transitive chains crossing deferred leaf
/// theorems into later deferred leaf theorems AND later `fn`s — must match
/// serial elaboration 100% (`--deny-axioms` soundness).
#[test]
fn transitive_axiom_provenance_matches_serial() {
    let src = "\
inductive Void {}
axiom magic(): Void;
theorem leaf_direct(): Void { magic() }
theorem leaf_indirect(): Void { leaf_direct() }
theorem leaf_clean(n: Nat): n = n { refl }
theorem leaf_via_indirect(): Void { leaf_indirect() }
fn fn_using_leaf() -> Void { leaf_indirect() }
theorem leaf_via_fn(): Void { fn_using_leaf() }
";
    let mut e1 = elab_with(1);
    e1.elab_module_source("m", src).expect("serial");

    let mut e4 = elab_with(4);
    e4.elab_module_source("m", src).expect("parallel");

    assert_eq!(e4.psi(), e1.psi());
    assert_eq!(e4.axiom_violations(), e1.axiom_violations());
    for name in [
        "leaf_direct",
        "leaf_indirect",
        "leaf_clean",
        "leaf_via_indirect",
        "fn_using_leaf",
        "leaf_via_fn",
    ] {
        assert_eq!(
            e4.axiom_report(name),
            e1.axiom_report(name),
            "axiom report for `{name}` must match serial"
        );
    }
    let r = e4.axiom_report("fn_using_leaf").unwrap();
    assert_eq!(
        r.axioms[0].path,
        ["m::fn_using_leaf", "m::leaf_indirect", "m::leaf_direct", "m::magic"]
    );
    assert!(e4.axiom_report("leaf_clean").unwrap().axioms.is_empty());
}

/// Soundness: deferring opaque theorem bindings in Phase A must NEVER allow a
/// theorem to cite itself or form a mutual proof cycle with a later theorem.
#[test]
fn soundness_refuses_self_and_mutual_circular_theorems() {
    let self_cycle = "\
inductive Void {}
theorem ok1(): 0 = 0 { refl }
theorem bogus(): Void { bogus() }
theorem ok2(): 1 = 1 { refl }
";
    let mut e4 = elab_with(4);
    assert!(
        e4.elab_module_source("m", self_cycle).is_err(),
        "self-referential bogus theorem must be refused"
    );

    let mutual_cycle = "\
inductive Void {}
theorem ok1(): 0 = 0 { refl }
theorem a(): Void { b() }
theorem b(): Void { a() }
theorem ok2(): 1 = 1 { refl }
";
    let mut e4 = elab_with(4);
    assert!(
        e4.elab_module_source("m", mutual_cycle).is_err(),
        "mutually circular bogus theorems must be refused"
    );
    let mut e4_chk = elab_with(4);
    let errs = e4_chk.check_module_source("m", mutual_cycle);
    assert!(!errs.is_empty(), "check_module_source must reject circular theorems");
    assert!(!e4_chk.has_global("m::a"), "failed theorem `a` must not remain committed");
    assert!(!e4_chk.has_global("m::b"), "failed theorem `b` must not remain committed");
}

/// `carries_data` theorems (witness records, `Decidable`/`Sigma`), `evidence
/// theorem`s, and `csimp theorem`s must NOT be deferred past items that need
/// to unseal or search them.
#[test]
fn carries_data_evidence_and_csimp_are_not_deferred_past_users() {
    let src = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
fn add_fast(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
record Wit { n: Nat, ok: n = 2 }
theorem wit(): Wit { Wit(n := 2, ok := refl) }
theorem wit_two(): wit().n = 2 { refl }
theorem leaf_after_wit(): add(wit().n, 0) = 2 { refl }

inductive IsGood(n: Nat) { MkGood }
evidence theorem IsGood::zero(): IsGood(0) { MkGood }
fn needs_good(n: Nat, h: IsGood(n) := infer) -> Nat { n }
theorem use_ev1(): needs_good(0) = 0 { refl }
theorem use_ev2(): add(needs_good(0), 1) = 1 { refl }

csimp theorem add_eq_fast(m: Nat, n: Nat): add(m, n) = add_fast(m, n) {
    match m as λ z => add(z, n) = add_fast(z, n) {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, n), add_fast(k, n), ih),
    }
}
theorem after_csimp(n: Nat): add(0, n) = n { refl }
";
    let mut e1 = elab_with(1);
    e1.elab_module_source("m", src).expect("serial");

    let mut e4 = elab_with(4);
    e4.elab_module_source("m", src).expect("parallel");

    assert_eq!(e4.psi(), e1.psi(), "Ψ with carries_data/evidence/csimp must match serial");
    assert_eq!(warnings_summary(&mut e4), warnings_summary(&mut e1));
}

/// Multiple failing leaf theorems in `check_module_source` report diagnostics
/// in exact canonical order regardless of which worker finishes first, and
/// never leak failed bindings into Ψ or `Names`.
#[test]
fn multiple_failing_leaf_theorems_report_in_exact_canonical_order() {
    let trailing_failures = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem good_prefix(n: Nat): add(n, 0) = n {
    match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }
}
theorem bad_first(n: Nat): add(n, 1) = n {
    match n as λ z => add(z, 1) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 1), k, ih),
    }
}
theorem bad_second(): 1 = 2 { refl }
theorem bad_third(n: Nat): add(n, 2) = n { refl }
theorem bad_fourth(): 3 = 4 { refl }
";
    let mut e1 = elab_with(1);
    let errs1: Vec<String> = e1
        .check_module_source("m", trailing_failures)
        .into_iter()
        .map(|e| e.render(trailing_failures))
        .collect();
    assert_eq!(errs1.len(), 4);

    for _round in 0..4 {
        let mut e4 = elab_with(4);
        let errs4: Vec<String> = e4
            .check_module_source("m", trailing_failures)
            .into_iter()
            .map(|e| e.render(trailing_failures))
            .collect();
        assert_eq!(errs4, errs1, "canonical error order must match serial");
        assert_eq!(e4.psi(), e1.psi(), "failed theorems must not leak into Ψ");
        assert!(e4.has_global("m::good_prefix"));
        assert!(!e4.has_global("m::bad_first"));
        assert!(!e4.has_global("m::bad_second"));
        assert!(!e4.has_global("m::bad_third"));
        assert!(!e4.has_global("m::bad_fourth"));
    }

    // Interleaved pass/fail/pass/fail also matches serial exactly (both errors
    // and surviving Ψ bindings).
    let mixed = "\
theorem fail_a(): 0 = 1 { refl }
theorem pass_b(): 0 = 0 { refl }
theorem fail_c(): 2 = 3 { refl }
theorem pass_d(): 1 = 1 { refl }
";
    let mut m1 = elab_with(1);
    let merrs1: Vec<String> = m1
        .check_module_source("m", mixed)
        .into_iter()
        .map(|e| e.render(mixed))
        .collect();
    let mut m4 = elab_with(4);
    let merrs4: Vec<String> = m4
        .check_module_source("m", mixed)
        .into_iter()
        .map(|e| e.render(mixed))
        .collect();
    assert_eq!(merrs4, merrs1);
    assert_eq!(m4.psi(), m1.psi());
    assert!(!m4.has_global("m::fail_a"));
    assert!(m4.has_global("m::pass_b"));
    assert!(!m4.has_global("m::fail_c"));
    assert!(m4.has_global("m::pass_d"));
}

/// A broken theorem statement fails in Phase A identically to serial, and an
/// out-of-order theorem whose proof body references a later declaration still
/// succeeds cleanly at `theorem_workers = 4`.
#[test]
fn statement_failure_and_out_of_order_proof_body_match_serial() {
    let bad_stmt = "\
theorem ok1(): 0 = 0 { refl }
theorem bad_stmt(x: NoSuchType): x = x { refl }
theorem ok2(): 1 = 1 { refl }
";
    let mut e1 = elab_with(1);
    let err1 = e1.elab_module_source("m", bad_stmt).unwrap_err().render(bad_stmt);
    let mut e4 = elab_with(4);
    let err4 = e4.elab_module_source("m", bad_stmt).unwrap_err().render(bad_stmt);
    assert_eq!(err4, err1);

    let out_of_order = "\
theorem top_thm(n: Nat): helper(n) = n { helper_id(n) }
theorem leaf_a(): helper(0) = 0 { refl }
theorem leaf_b(): helper(1) = 1 { refl }
theorem leaf_c(): helper(2) = 2 { refl }
fn helper(n: Nat) -> Nat {
    match n { Zero => 0, Succ(k, ih) => Succ(ih) }
}
theorem helper_id(n: Nat): helper(n) = n {
    match n as λ z => helper(z) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(helper(k), k, ih),
    }
}
";
    let mut o1 = elab_with(1);
    o1.elab_module_source("m", out_of_order).expect("serial out-of-order");
    let mut o4 = elab_with(4);
    o4.elab_module_source("m", out_of_order).expect("parallel out-of-order");
    assert_eq!(o4.psi(), o1.psi());
}

/// Cyclic SCC (`elab_cyclic_modules` and `elab_cyclic_modules_cached`) with
/// multiple leaf theorems across mutually importing files matches serial
/// output and captures valid relocatable `DeclRecord`s that replay cleanly.
#[test]
fn cyclic_scc_parallel_theorems_and_decl_record_replay() {
    let mod_a = "\
import b;
fn a_add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem a_add_zero(n: Nat): a_add(n, 0) = n {
    match n as λ z => a_add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(a_add(k, 0), k, ih),
    }
}
theorem a_add_succ(m: Nat, n: Nat): a_add(m, Succ(n)) = Succ(a_add(m, n)) {
    match m as λ z => a_add(z, Succ(n)) = Succ(a_add(z, n)) {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(a_add(k, Succ(n)), Succ(a_add(k, n)), ih),
    }
}
theorem a_uses_b(): b_double(2) = 4 { refl }
theorem a_uses_b2(n: Nat): a_add(b_double(n), 0) = b_double(n) {
    a_add_zero(b_double(n))
}
";
    let mod_b = "\
import a;
fn b_double(n: Nat) -> Nat { a_add(n, n) }
theorem b_double_zero(): b_double(0) = 0 { refl }
theorem b_double_one(): b_double(1) = 2 { refl }
theorem b_double_succ(n: Nat): b_double(Succ(n)) = Succ(Succ(b_double(n))) {
    @Nat::cong_succ(a_add(n, Succ(n)), Succ(a_add(n, n)), a_add_succ(n, n))
}
theorem b_comm_zero(n: Nat): a_add(n, 0) = a_add(0, n) { a_add_zero(n) }
";
    let specs = [
        ("a", mod_a, LintProfile::Default),
        ("b", mod_b, LintProfile::Default),
    ];

    let mut e1 = elab_with(1);
    let out1 = e1
        .elab_cyclic_modules_cached(&specs, None, true)
        .expect("serial cyclic SCC");

    let mut e4 = elab_with(4);
    let out4 = e4
        .elab_cyclic_modules_cached(&specs, None, true)
        .expect("parallel cyclic SCC");

    assert_eq!(e4.psi(), e1.psi(), "cyclic SCC Ψ must match serial");
    let w1: Vec<_> = out1.warnings.iter().map(|ws| warnings_of(ws)).collect();
    let w4: Vec<_> = out4.warnings.iter().map(|ws| warnings_of(ws)).collect();
    assert_eq!(w4, w1, "cyclic SCC warnings must match serial");
    assert_eq!(out4.records.len(), out1.records.len());
    assert_eq!(out4.elaborated_items, out1.elaborated_items);

    // Replay the captured DeclRecords from the parallel run into a fresh
    // Elaborator and verify exact Ψ equivalence and downstream usability.
    let mut replayed = elab_with(1);
    let mut old_to_new: BTreeMap<usize, usize> = BTreeMap::new();
    let base_len = replayed.psi().bindings.len();
    for p in 0..base_len {
        old_to_new.insert(p, p);
    }
    for rec in &out4.records {
        for offset in 0..rec.extension.len() {
            let abs = rec.base_psi_len + offset;
            old_to_new.insert(abs, abs);
        }
    }
    let replayed_warns = replayed
        .replay_scc_records(
            &out4.scopes,
            &out4.records,
            &out4.reexport_aliases,
            |_rec_idx, old_abs, _| old_to_new.get(&old_abs).copied(),
        )
        .expect("DeclRecords captured with parallel leaf theorems must replay cleanly");
    let rw: Vec<_> = replayed_warns.iter().map(|ws| warnings_of(ws)).collect();
    assert_eq!(rw, w1);
    assert_eq!(replayed.psi(), e1.psi());

    replayed
        .elab_module_source(
            "client",
            "import a; import b;\ntheorem check_client(n: Nat): b_double(Succ(n)) = Succ(Succ(b_double(n))) { b_double_succ(n) }\n",
        )
        .expect("downstream client checks after replaying parallel SCC records");
}

/// `slice_replay` (`check_module_delta` / `check_module_delta_from`) with
/// `theorem_workers = 4` produces byte-identical deltas and replays unchanged
/// items after a proof edit.
#[test]
fn slice_replay_and_module_delta_match_serial_with_parallel_theorems() {
    let base = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem t1(n: Nat): add(n, 0) = n {
    match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }
}
theorem t2(): add(1, 2) = 3 { refl }
theorem t3(n: Nat): add(0, n) = n { refl }
fn after(n: Nat) -> Nat { add(n, 1) }
";
    let edited = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem t1(n: Nat): add(n, 0) = n {
    @sym(n, add(n, 0), @sym(add(n, 0), n, match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }))
}
theorem t2(): add(1, 2) = 3 { refl }
theorem t3(n: Nat): add(0, n) = n { refl }
fn after(n: Nat) -> Nat { add(n, 1) }
";

    let mut e1 = elab_with(1);
    let delta1 = e1
        .check_module_delta("m", base, ModuleDependencyIdentity::default())
        .expect("serial delta");

    let mut e4 = elab_with(4);
    let delta4 = e4
        .check_module_delta("m", base, ModuleDependencyIdentity::default())
        .expect("parallel delta");

    assert_eq!(delta4.to_image_bytes(), delta1.to_image_bytes());
    assert_eq!(delta4.items(), delta1.items());
    assert_eq!(e4.psi(), e1.psi());

    let mut inc4 = elab_with(4);
    let (inc_delta, report) = inc4
        .check_module_delta_from("m", edited, ModuleDependencyIdentity::default(), &delta4)
        .expect("incremental parallel slice replay");
    assert_eq!(report, SliceReport { replayed: 4, elaborated: 1, forced: 0 });

    let mut fresh1 = elab_with(1);
    let fresh_delta = fresh1
        .check_module_delta("m", edited, ModuleDependencyIdentity::default())
        .expect("fresh serial delta");
    assert_eq!(inc_delta.to_image_bytes(), fresh_delta.to_image_bytes());
    assert_eq!(inc_delta.items(), fresh_delta.items());
}

/// Real tactic/meta proof execution (`by` native tactic + goal holes) inside
/// multiple leaf theorems actually runs concurrently across distinct OS worker
/// threads and produces exact serial results.
#[test]
fn tactic_leaf_theorems_run_concurrently_and_match_serial() {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    use std::thread::ThreadId;
    use std::time::{Duration, Instant};

    use heather_elab::host::{Answer, NativeTactic, RExpr, Request, Step};

    static SEEN_THREADS: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();

    struct AssumeLastRecorder;
    impl NativeTactic for AssumeLastRecorder {
        fn start(&mut self) -> Result<Step, String> {
            let set = SEEN_THREADS.get_or_init(|| Mutex::new(HashSet::new()));
            let tid = std::thread::current().id();
            {
                let mut guard = set.lock().unwrap();
                guard.insert(tid);
            }
            // Brief spin/yield (capped at 200ms) so sibling workers overlap
            // deterministically even on fast goals.
            let deadline = Instant::now() + Duration::from_millis(200);
            while Instant::now() < deadline {
                if set.lock().unwrap().len() >= 2 {
                    break;
                }
                std::thread::yield_now();
            }
            Ok(Step::Ask(Request::Goal))
        }

        fn resume(&mut self, answer: Answer) -> Result<Step, String> {
            match answer {
                Answer::Goal(g) => {
                    let h = g
                        .locals
                        .iter()
                        .find(|l| l.name == "h")
                        .ok_or("no local hypothesis `h`")?
                        .id;
                    Ok(Step::Done(RExpr::Local(h)))
                }
                other => Err(format!("unexpected answer: {other:?}")),
            }
        }
    }

    let src = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem tac_t1(h: add(1, 2) = 3): add(1, 2) = 3 { by assume_record }
theorem tac_t2(n: Nat, h: add(0, n) = n): add(0, n) = n { by assume_record }
theorem tac_t3(n: Nat, h: n = n): n = n { by assume_record }
theorem tac_t4(h: add(2, 2) = 4): add(2, 2) = 4 { by assume_record }
theorem tac_t5(n: Nat): add(n, 0) = n {
    ?g
    on ?g := match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    };
}
theorem tac_t6(n: Nat): add(n, 0) = add(0, n) {
    ?g
    on ?g := tac_t5(n);
}
";
    let mut e1 = elab_with(1);
    e1.register_native_tactic("assume_record", || Box::new(AssumeLastRecorder));
    SEEN_THREADS
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .unwrap()
        .clear();
    e1.elab_module_source("m", src).expect("serial");
    assert_eq!(
        SEEN_THREADS.get().unwrap().lock().unwrap().len(),
        1,
        "width 1 must run all leaf theorems on one thread"
    );

    SEEN_THREADS.get().unwrap().lock().unwrap().clear();
    let mut e4 = elab_with(4);
    e4.register_native_tactic("assume_record", || Box::new(AssumeLastRecorder));
    e4.elab_module_source("m", src).expect("parallel");
    let parallel_threads = SEEN_THREADS.get().unwrap().lock().unwrap().len();
    assert!(
        parallel_threads >= 2,
        "expected >= 2 distinct OS threads to run leaf theorems concurrently, saw {parallel_threads}"
    );
    assert_eq!(e4.psi(), e1.psi());
}

/// `Elaborator::clone()` preserves `theorem_workers` so cloned drivers
/// (`SemanticSession`, `PreparedModule`, tactic worlds) keep Stage 3 parallel
/// leaf theorem elaboration active instead of silently dropping to width 1.
#[test]
fn clone_preserves_theorem_workers() {
    let e4 = elab_with(4);
    assert_eq!(e4.theorem_workers(), 4);
    let cloned = e4.clone();
    assert_eq!(cloned.theorem_workers(), 4);

    let e1 = elab_with(1);
    assert_eq!(e1.theorem_workers(), 1);
    assert_eq!(e1.clone().theorem_workers(), 1);
}

/// Speculative best-effort branch equations (`elab_branch_equations`) must gate
/// inline so a kernel refusal on a generated companion equation rolls back
/// locally instead of failing the module's parallel kernel pool and forcing
/// a full serial replay that also disables Stage 3 parallel theorems.
#[test]
fn speculative_branch_equation_refusal_preserves_parallel_theorems() {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    use std::thread::ThreadId;
    use std::time::{Duration, Instant};

    use heather_elab::host::{Answer, NativeTactic, RExpr, Request, Step};

    static SEEN_THREADS_BE: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();

    struct AssumeRecorder;
    impl NativeTactic for AssumeRecorder {
        fn start(&mut self) -> Result<Step, String> {
            let set = SEEN_THREADS_BE.get_or_init(|| Mutex::new(HashSet::new()));
            let tid = std::thread::current().id();
            set.lock().unwrap().insert(tid);
            let deadline = Instant::now() + Duration::from_millis(200);
            while Instant::now() < deadline {
                if set.lock().unwrap().len() >= 2 {
                    break;
                }
                std::thread::yield_now();
            }
            Ok(Step::Ask(Request::Goal))
        }

        fn resume(&mut self, answer: Answer) -> Result<Step, String> {
            match answer {
                Answer::Goal(g) => {
                    let h = g
                        .locals
                        .iter()
                        .find(|l| l.name == "h")
                        .ok_or("no local hypothesis `h`")?
                        .id;
                    Ok(Step::Done(RExpr::Local(h)))
                }
                other => Err(format!("unexpected answer: {other:?}")),
            }
        }
    }

    let logic_src = include_str!("../../../lib/std/core/logic.hthr");
    let bool_src = include_str!("../../../lib/std/core/bool.hthr");
    let target_src = "\
import logic;
import bool;

fn probe_fn(b: Bool) -> b.IsTrue() ∨ ¬(b.IsTrue()) {
    match b.is_true_dec() {
        Inl(h) => Inl(h),
        Inr(no) => Inr(λ t => no(t)),
    }
}

theorem par_1(n: Nat, h: n = n): n = n { by assume_be }
theorem par_2(n: Nat, h: n = n): n = n { by assume_be }
theorem par_3(n: Nat, h: n = n): n = n { by assume_be }
theorem par_4(n: Nat, h: n = n): n = n { by assume_be }
";

    SEEN_THREADS_BE
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .unwrap()
        .clear();

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_kernel_workers(4);
    e.set_theorem_workers(4);
    e.register_native_tactic("assume_be", || Box::new(AssumeRecorder));
    e.elab_module_source("logic", logic_src).expect("logic");
    e.elab_module_source("bool", bool_src).expect("bool");
    let errs = e.check_module_source("be_par_test", target_src);
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    let threads = SEEN_THREADS_BE.get().unwrap().lock().unwrap().len();
    assert!(
        threads >= 2,
        "expected >= 2 worker threads (no serial replay from branch equation), saw {threads}"
    );
}

/// Stage 3 workers snapshot `traits` / `representations` / `meta_programs` /
/// `interfaces` at `world_before` (`job.abs`) via O(1) `Shared` clones so
/// later `instance` / `designation` declarations in the same file cannot leak
/// into earlier deferred leaf theorems and cause false ambiguity or fallback.
#[test]
fn registry_snapshots_prevent_future_instance_and_designation_leakage() {
    let src = "\
class Tag<A> {
    tag_val: A -> Nat,
}

instance Tag<Nat> {
    tag_val := λ n => n,
}

fn tag_of<A: Tag>(x: A) -> Nat { A.tag_val(x) }

theorem early_1(n: Nat): tag_of(n) = n { refl }
theorem early_2(n: Nat): tag_of(Succ(n)) = Succ(n) { refl }
theorem early_3(): tag_of(0) = 0 { refl }
theorem early_4(): tag_of(2) = 2 { refl }

inductive BoxNat { MkBox(v: Nat) }

instance Tag<BoxNat> {
    tag_val := λ b => match b { MkBox(v) => v },
}

theorem late_1(n: Nat): tag_of(MkBox(n)) = n { refl }
theorem late_2(): tag_of(MkBox(3)) = 3 { refl }
";

    let mut e1 = elab_with(1);
    e1.elab_module_source("reg_iso", src).expect("serial");

    let mut e4 = elab_with(4);
    e4.elab_module_source("reg_iso", src).expect("parallel");

    assert_eq!(e4.psi(), e1.psi());
    assert_eq!(psi_hash(e4.psi()), psi_hash(e1.psi()));
}

/// LPT (longest-body-first) scheduling and early abort on non-Ok outcomes
/// preserve exact canonical Ψ, warnings, and error ordering vs serial width 1.
#[test]
fn lpt_schedule_and_early_abort_match_serial_canonically() {
    let ok_src = format!(
        "{NAT_SUITE}\n\
         theorem tiny_1(): add(0, 1) = 1 {{ refl }}\n\
         theorem tiny_2(): add(0, 2) = 2 {{ refl }}\n\
         theorem large_end_1(a, b, c: Nat): add(add(a, b), add(c, 0)) = add(a, add(b, c)) {{\n\
             let step1 = add_assoc(a, b, add(c, 0));\n\
             let step2 = @Nat::cong_succ(add(c, 0), c, add_zero(c));\n\
             let unused_end = step2;\n\
             trans(step1, j(add_zero(c), λ z _ => add(a, add(b, add(c, 0))) = add(a, add(b, z)), refl))\n\
         }}\n\
         theorem large_end_2(a, b: Nat): add(add(a, 0), add(b, 0)) = add(a, b) {{\n\
             j(add_zero(a), λ x _ => add(add(a, 0), add(b, 0)) = add(x, b),\n\
                 j(add_zero(b), λ y _ => add(add(a, 0), add(b, 0)) = add(add(a, 0), y), refl))\n\
         }}\n"
    );

    let mut e1 = elab_with(1);
    e1.elab_module_source("lpt_ok", &ok_src).expect("serial");
    let w1 = warnings_summary(&mut e1);

    let mut e4 = elab_with(4);
    e4.elab_module_source("lpt_ok", &ok_src).expect("parallel");
    let w4 = warnings_summary(&mut e4);

    assert_eq!(e4.psi(), e1.psi());
    assert_eq!(w4, w1);

    let bad_src = "\
theorem ok_1(): 0 = 0 { refl }
theorem bad_first(): 0 = 1 { refl }
theorem ok_2(): 1 = 1 { refl }
theorem bad_second(): 2 = 3 { refl }
";
    let mut c1 = elab_with(1);
    let errs1: Vec<_> = c1
        .check_module_source("lpt_bad", bad_src)
        .into_iter()
        .map(|e| e.to_string())
        .collect();
    let mut c4 = elab_with(4);
    let errs4: Vec<_> = c4
        .check_module_source("lpt_bad", bad_src)
        .into_iter()
        .map(|e| e.to_string())
        .collect();
    assert_eq!(errs4, errs1);
    assert_eq!(errs1.len(), 2);
}

/// Helper native tactic that counts how many times it ran, records OS thread
/// IDs (briefly yielding so sibling workers overlap), and discharges the goal
/// with the local hypothesis `h`.
fn make_counting_assume_tactic(
    runs: &'static std::sync::atomic::AtomicUsize,
    threads: &'static std::sync::OnceLock<std::sync::Mutex<std::collections::HashSet<std::thread::ThreadId>>>,
    wait_for_threads: usize,
) -> Box<dyn heather_elab::host::NativeTactic> {
    use std::collections::HashSet;
    use std::sync::Mutex;
    use std::sync::atomic::Ordering;
    use std::time::{Duration, Instant};

    use heather_elab::host::{Answer, NativeTactic, RExpr, Request, Step};

    struct CountingAssume {
        runs: &'static std::sync::atomic::AtomicUsize,
        threads: &'static std::sync::OnceLock<Mutex<HashSet<std::thread::ThreadId>>>,
        wait_for_threads: usize,
    }

    impl NativeTactic for CountingAssume {
        fn start(&mut self) -> Result<Step, String> {
            self.runs.fetch_add(1, Ordering::SeqCst);
            let set = self.threads.get_or_init(|| Mutex::new(HashSet::new()));
            set.lock().unwrap().insert(std::thread::current().id());
            if self.wait_for_threads >= 2 {
                let deadline = Instant::now() + Duration::from_millis(200);
                while Instant::now() < deadline {
                    if set.lock().unwrap().len() >= self.wait_for_threads {
                        break;
                    }
                    std::thread::yield_now();
                }
            }
            Ok(Step::Ask(Request::Goal))
        }

        fn resume(&mut self, answer: Answer) -> Result<Step, String> {
            match answer {
                Answer::Goal(g) => {
                    let h = g
                        .locals
                        .iter()
                        .find(|l| l.name == "h")
                        .ok_or("no local hypothesis `h`")?
                        .id;
                    Ok(Step::Done(RExpr::Local(h)))
                }
                other => Err(format!("unexpected answer: {other:?}")),
            }
        }
    }

    Box::new(CountingAssume {
        runs,
        threads,
        wait_for_threads,
    })
}

/// When the FIRST leaf theorem triggers `NeedsSerialFallback` (by queueing a
/// `PendingDerived` class derivation), Phase B does NOT abort sibling workers,
/// only that fallback leaf is retried serially, all following parallel leaves
/// are reused without re-running their proofs, and Ψ / `ModuleDelta` /
/// `ItemSlice` / warnings / `ImportUsage` match width 1 identically.
#[test]
fn serial_retry_fallback_first_reuses_parallel_leaves_and_matches_serial() {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread::ThreadId;

    static RUNS: AtomicUsize = AtomicUsize::new(0);
    static THREADS: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();

    let dep_src = "\
inductive Wrap<A> { MkWrap(v: A) }
class Base<A> { base_v: A -> Nat }
class Derived<A> { der_v: A -> Nat }
instance Base<Nat> { base_v := λ n => n }
instance<A> Derived<Wrap<A>> requires Base<A> {
    der_v := λ w => match w { MkWrap(v) => A.base_v(v) },
}
fn read_der<A: Derived>(x: A) -> Nat { A.der_v(x) }
";

    let mod_src = "\
import dep;
theorem fb_first(): 0 = 0 {
    let unused_fb = read_der(MkWrap(0));
    refl
}
fn mid_fn(n: Nat) -> Nat { Succ(n) }
theorem par_1(n: Nat, h: mid_fn(n) = Succ(n)): mid_fn(n) = Succ(n) {
    let unused_1 = n;
    by count_first
}
theorem par_2(n: Nat, h: n = n): n = n { by count_first }
theorem par_3(n: Nat, h: Succ(n) = Succ(n)): Succ(n) = Succ(n) { by count_first }
theorem par_4(h: 0 = 0): 0 = 0 {
    let _cite = fb_first();
    by count_first
}
";

    let mut e1 = elab_with(1);
    e1.register_native_tactic("count_first", || {
        make_counting_assume_tactic(&RUNS, &THREADS, 1)
    });
    e1.elab_module_source("dep", dep_src).expect("dep serial");
    let psi_before_mod = e1.psi().bindings.len();
    RUNS.store(0, Ordering::SeqCst);
    let delta1 = e1
        .check_module_delta("m", mod_src, ModuleDependencyIdentity::default())
        .expect("serial delta");
    let w1 = warnings_summary(&mut e1);
    let imp1 = e1.last_import_explanation("m", mod_src);
    assert_eq!(RUNS.load(Ordering::SeqCst), 4);
    // Confirm `fb_first` genuinely minted a `#derived` binding (1 for `fb_first`
    // + 1 for `#derived0` + 1 for `mid_fn` + 4 for `par_1..4` = 7 bindings).
    assert_eq!(
        e1.psi().bindings.len() - psi_before_mod,
        7,
        "expected fb_first to mint one #derived binding"
    );

    // Test both `check_module_delta` (`check_module_pass`) and `elab_module_source`
    // (`elab_module_pass`) at width 4.
    RUNS.store(0, Ordering::SeqCst);
    THREADS.get_or_init(|| Mutex::new(HashSet::new())).lock().unwrap().clear();
    let mut e4_delta = elab_with(4);
    e4_delta.register_native_tactic("count_first", || {
        make_counting_assume_tactic(&RUNS, &THREADS, 2)
    });
    e4_delta.elab_module_source("dep", dep_src).expect("dep parallel");
    let delta4 = e4_delta
        .check_module_delta("m", mod_src, ModuleDependencyIdentity::default())
        .expect("parallel delta");
    let w4_delta = warnings_summary(&mut e4_delta);
    let imp4_delta = e4_delta.last_import_explanation("m", mod_src);

    assert_eq!(
        RUNS.load(Ordering::SeqCst),
        4,
        "each parallel leaf theorem must run exactly once (reused after fb_first serial retry)"
    );
    assert!(
        THREADS.get().unwrap().lock().unwrap().len() >= 2,
        "parallel leaves must still run concurrently across >= 2 OS threads"
    );
    assert_eq!(e4_delta.psi(), e1.psi());
    assert_eq!(psi_hash(e4_delta.psi()), psi_hash(e1.psi()));
    assert_eq!(delta4.to_image_bytes(), delta1.to_image_bytes());
    assert_eq!(delta4.items(), delta1.items());
    assert_eq!(w4_delta, w1);
    assert_eq!(format!("{imp4_delta:?}"), format!("{imp1:?}"));

    RUNS.store(0, Ordering::SeqCst);
    THREADS.get().unwrap().lock().unwrap().clear();
    let mut e4_elab = elab_with(4);
    e4_elab.register_native_tactic("count_first", || {
        make_counting_assume_tactic(&RUNS, &THREADS, 2)
    });
    e4_elab.elab_module_source("dep", dep_src).expect("dep parallel elab");
    e4_elab.elab_module_source("m", mod_src).expect("parallel elab");
    let w4_elab = warnings_summary(&mut e4_elab);
    let imp4_elab = e4_elab.last_import_explanation("m", mod_src);
    assert_eq!(RUNS.load(Ordering::SeqCst), 4);
    assert!(THREADS.get().unwrap().lock().unwrap().len() >= 2);
    assert_eq!(e4_elab.psi(), e1.psi());
    assert_eq!(w4_elab, w1);
    assert_eq!(format!("{imp4_elab:?}"), format!("{imp1:?}"));
}

/// When a fallback leaf sits in the MIDDLE between parallel leaves, and a later
/// leaf shares the SAME `DerivedInst` (plus an interleaved `fn` also uses that
/// `DerivedInst`), both the surrounding parallel leaves AND the second shared-
/// derivation leaf reuse their Phase B proofs, while any leaf depending on the
/// changed interleaved `fn` gracefully falls back to serial — yielding exact
/// parity with width 1 across Ψ, `ModuleDelta`, `ItemSlice`, and slice replay.
#[test]
fn serial_retry_fallback_middle_and_shared_derived_inst() {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread::ThreadId;

    static PAR_RUNS: AtomicUsize = AtomicUsize::new(0);
    static PAR_THREADS: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();
    static SHARED_RUNS: AtomicUsize = AtomicUsize::new(0);
    static SHARED_THREADS: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();

    let src = "\
inductive Wrap<A> { MkWrap(v: A) }
class Base<A> { base_v: A -> Nat }
class Derived<A> { der_v: A -> Nat }
instance Base<Nat> { base_v := λ n => n }
instance<A> Derived<Wrap<A>> requires Base<A> {
    der_v := λ w => match w { MkWrap(v) => A.base_v(v) },
}
fn read_der<A: Derived>(x: A) -> Nat { A.der_v(x) }

theorem par_before_1(n: Nat, h: n = n): n = n { by count_mid }
theorem par_before_2(h: 0 = 0): 0 = 0 {
    let unused_b2 = 0;
    by count_mid
}
theorem fb_mid_1(): 1 = 1 {
    let _d = read_der(MkWrap(1));
    refl
}
fn uses_der_fn(n: Nat) -> Nat { read_der(MkWrap(n)) }
theorem cites_changed_fn(): uses_der_fn(0) = 0 { refl }
theorem fb_mid_2(h: 2 = 2): 2 = 2 {
    let _d2 = read_der(MkWrap(2));
    by count_shared
}
theorem par_after_1(h: 1 = 1): 1 = 1 {
    let _c = fb_mid_1();
    by count_mid
}
theorem par_after_2(n: Nat, h: Succ(n) = Succ(n)): Succ(n) = Succ(n) {
    let unused_a2 = n;
    by count_mid
}
";

    let mut e1 = elab_with(1);
    e1.register_native_tactic("count_mid", || {
        make_counting_assume_tactic(&PAR_RUNS, &PAR_THREADS, 1)
    });
    e1.register_native_tactic("count_shared", || {
        make_counting_assume_tactic(&SHARED_RUNS, &SHARED_THREADS, 1)
    });
    let delta1 = e1
        .check_module_delta("mid_mod", src, ModuleDependencyIdentity::default())
        .expect("serial");
    let w1 = warnings_summary(&mut e1);

    PAR_RUNS.store(0, Ordering::SeqCst);
    SHARED_RUNS.store(0, Ordering::SeqCst);
    PAR_THREADS
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .unwrap()
        .clear();
    SHARED_THREADS
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .unwrap()
        .clear();

    let mut e4 = elab_with(4);
    e4.register_native_tactic("count_mid", || {
        make_counting_assume_tactic(&PAR_RUNS, &PAR_THREADS, 2)
    });
    e4.register_native_tactic("count_shared", || {
        make_counting_assume_tactic(&SHARED_RUNS, &SHARED_THREADS, 1)
    });
    let delta4 = e4
        .check_module_delta("mid_mod", src, ModuleDependencyIdentity::default())
        .expect("parallel");
    let w4 = warnings_summary(&mut e4);

    assert_eq!(
        PAR_RUNS.load(Ordering::SeqCst),
        4,
        "all 4 surrounding parallel leaves must run once without serial re-elaboration"
    );
    assert_eq!(
        SHARED_RUNS.load(Ordering::SeqCst),
        1,
        "second leaf sharing #derived0 must reuse its verified Phase B proof once fb_mid_1 mints #derived0"
    );
    assert!(PAR_THREADS.get().unwrap().lock().unwrap().len() >= 2);
    assert_eq!(e4.psi(), e1.psi());
    assert_eq!(delta4.to_image_bytes(), delta1.to_image_bytes());
    assert_eq!(delta4.items(), delta1.items());
    assert_eq!(w4, w1);

    // Incremental slice replay after editing `par_after_2` still replays every
    // earlier slice cleanly at width 4.
    let edited = src.replace("let unused_a2 = n;", "let unused_a2_edited = n;");
    let mut inc4 = elab_with(4);
    inc4.register_native_tactic("count_mid", || {
        make_counting_assume_tactic(&PAR_RUNS, &PAR_THREADS, 1)
    });
    inc4.register_native_tactic("count_shared", || {
        make_counting_assume_tactic(&SHARED_RUNS, &SHARED_THREADS, 1)
    });
    let (inc_delta, report) = inc4
        .check_module_delta_from("mid_mod", &edited, ModuleDependencyIdentity::default(), &delta4)
        .expect("incremental replay");
    assert_eq!(report.elaborated, 1);
    assert_eq!(report.replayed, delta4.items().len() - 1);

    let mut fresh1 = elab_with(1);
    fresh1.register_native_tactic("count_mid", || {
        make_counting_assume_tactic(&PAR_RUNS, &PAR_THREADS, 1)
    });
    fresh1.register_native_tactic("count_shared", || {
        make_counting_assume_tactic(&SHARED_RUNS, &SHARED_THREADS, 1)
    });
    let fresh_delta = fresh1
        .check_module_delta("mid_mod", &edited, ModuleDependencyIdentity::default())
        .expect("fresh serial");
    assert_eq!(inc_delta.to_image_bytes(), fresh_delta.to_image_bytes());
    assert_eq!(inc_delta.items(), fresh_delta.items());
}

/// A leaf theorem that triggers `NeedsSerialFallback(None)` via recursion-at-top
/// (`refused_self_call`) is retried serially while sibling parallel leaves reuse
/// their verified Phase B proofs and produce identical Ψ and `ModuleDelta`.
#[test]
fn serial_retry_recursion_at_top_fallback_reuses_parallel_leaves() {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread::ThreadId;

    static REC_RUNS: AtomicUsize = AtomicUsize::new(0);
    static REC_THREADS: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();

    let src = "\
fn add(m: Nat, n: Nat) -> Nat {
    match m { Zero => n, Succ(k, ih) => Succ(ih) }
}
theorem par_r1(n: Nat, h: n = n): n = n { by count_rec }
theorem par_r2(h: 0 = 0): 0 = 0 { by count_rec }
theorem rec_at_top_fb(n: Nat, m: Nat): add(n, m) = add(n, m) {
    match n {
        Zero => refl,
        Succ(k) => {
            let _ih = rec_at_top_fb(k, Succ(m));
            refl
        }
    }
}
theorem par_r3(n: Nat, h: Succ(n) = Succ(n)): Succ(n) = Succ(n) { by count_rec }
theorem par_r4(n: Nat, h: add(0, n) = n): add(0, n) = n { by count_rec }
";

    let mut e1 = elab_with(1);
    e1.register_native_tactic("count_rec", || {
        make_counting_assume_tactic(&REC_RUNS, &REC_THREADS, 1)
    });
    let delta1 = e1
        .check_module_delta("rec_mod", src, ModuleDependencyIdentity::default())
        .expect("serial");

    REC_RUNS.store(0, Ordering::SeqCst);
    REC_THREADS
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .unwrap()
        .clear();
    let mut e4 = elab_with(4);
    e4.register_native_tactic("count_rec", || {
        make_counting_assume_tactic(&REC_RUNS, &REC_THREADS, 2)
    });
    let delta4 = e4
        .check_module_delta("rec_mod", src, ModuleDependencyIdentity::default())
        .expect("parallel");

    assert_eq!(REC_RUNS.load(Ordering::SeqCst), 4);
    assert!(REC_THREADS.get().unwrap().lock().unwrap().len() >= 2);
    assert_eq!(e4.psi(), e1.psi());
    assert_eq!(delta4.to_image_bytes(), delta1.to_image_bytes());
    assert_eq!(delta4.items(), delta1.items());
}

/// Error ordering matches serial width 1 identically when a fallback leaf fails
/// versus an earlier or later parallel leaf failing (in both fail-fast
/// `elab_module_source` and error-collecting `check_module_source`).
#[test]
fn serial_retry_error_ordering_with_fallback_and_parallel_failures() {
    let header = "\
inductive Wrap<A> { MkWrap(v: A) }
class Base<A> { base_v: A -> Nat }
class Derived<A> { der_v: A -> Nat }
instance Base<Nat> { base_v := λ n => n }
instance<A> Derived<Wrap<A>> requires Base<A> {
    der_v := λ w => match w { MkWrap(v) => A.base_v(v) },
}
fn read_der<A: Derived>(x: A) -> Nat { A.der_v(x) }
";

    // (a) Earlier parallel leaf fails + later fallback leaf succeeds.
    let earlier_par_fails = format!(
        "{header}\n\
         theorem good_1(): 0 = 0 {{ refl }}\n\
         theorem bad_par(): 0 = 1 {{ refl }}\n\
         theorem fb_ok(): 1 = 1 {{ let _d = read_der(MkWrap(1)); refl }}\n\
         theorem good_2(): 2 = 2 {{ refl }}\n"
    );
    // (b) Earlier fallback leaf succeeds + later parallel leaf fails.
    let later_par_fails = format!(
        "{header}\n\
         theorem good_1(): 0 = 0 {{ refl }}\n\
         theorem fb_ok(): 1 = 1 {{ let _d = read_der(MkWrap(1)); refl }}\n\
         theorem bad_par(): 2 = 3 {{ refl }}\n\
         theorem good_2(): 4 = 4 {{ refl }}\n"
    );
    // (c) Earlier fallback leaf FAILS when retried serially (non-decreasing self-call)
    //     + later parallel leaf fails.
    let earlier_fb_fails = format!(
        "{header}\n\
         theorem good_1(): 0 = 0 {{ refl }}\n\
         theorem bad_fb(n: Nat): n = n {{ bad_fb(n) }}\n\
         theorem bad_later(): 1 = 2 {{ refl }}\n\
         theorem good_2(): 3 = 3 {{ refl }}\n"
    );
    // (d) Only the fallback leaf fails; surrounding parallel leaves succeed.
    let only_fb_fails = format!(
        "{header}\n\
         theorem good_1(): 0 = 0 {{ refl }}\n\
         theorem bad_fb(n: Nat): n = n {{ bad_fb(n) }}\n\
         theorem good_2(): 1 = 1 {{ refl }}\n\
         theorem good_3(): 2 = 2 {{ refl }}\n"
    );

    for (label, src) in [
        ("earlier_par_fails", earlier_par_fails),
        ("later_par_fails", later_par_fails),
        ("earlier_fb_fails", earlier_fb_fails),
        ("only_fb_fails", only_fb_fails),
    ] {
        let mut e1 = elab_with(1);
        let err1 = e1
            .elab_module_source("err_m", &src)
            .unwrap_err()
            .render(&src);
        let mut e4 = elab_with(4);
        let err4 = e4
            .elab_module_source("err_m", &src)
            .unwrap_err()
            .render(&src);
        assert_eq!(err4, err1, "{label}: elab_module_source error must match serial");

        let mut c1 = elab_with(1);
        let errs1: Vec<String> = c1
            .check_module_source("err_m", &src)
            .into_iter()
            .map(|e| e.render(&src))
            .collect();
        let mut c4 = elab_with(4);
        let errs4: Vec<String> = c4
            .check_module_source("err_m", &src)
            .into_iter()
            .map(|e| e.render(&src))
            .collect();
        assert_eq!(errs4, errs1, "{label}: check_module_source errors must match serial");
        assert_eq!(c4.psi(), c1.psi(), "{label}: surviving Ψ must match serial");
    }
}

/// Cyclic SCC (`elab_cyclic_modules_cached` + `replay_scc_records`) with a
/// `NeedsSerialFallback` leaf theorem in module A retries only that fallback
/// leaf serially, reuses all sibling parallel leaves across modules A and B,
/// and produces identical Ψ, warnings, and relocatable `DeclRecord`s as width 1.
#[test]
fn serial_retry_cyclic_scc_reuses_parallel_leaves_and_replays_decl_records() {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread::ThreadId;

    static SCC_RUNS: AtomicUsize = AtomicUsize::new(0);
    static SCC_THREADS: OnceLock<Mutex<HashSet<ThreadId>>> = OnceLock::new();

    let mod_a = "\
import b;
inductive Wrap<A> { MkWrap(v: A) }
class Base<A> { base_v: A -> Nat }
class Derived<A> { der_v: A -> Nat }
instance Base<Nat> { base_v := λ n => n }
instance<A> Derived<Wrap<A>> requires Base<A> {
    der_v := λ w => match w { MkWrap(v) => A.base_v(v) },
}
fn read_der<A: Derived>(x: A) -> Nat { A.der_v(x) }
theorem a_par_1(n: Nat, h: n = n): n = n { by count_scc }
theorem a_fb(): 0 = 0 {
    let _d = read_der(MkWrap(0));
    refl
}
theorem a_par_2(h: b_id(1) = 1): b_id(1) = 1 {
    let unused_a2 = 1;
    by count_scc
}
";
    let mod_b = "\
import a;
fn b_id(n: Nat) -> Nat { n }
theorem b_par_1(n: Nat, h: b_id(n) = n): b_id(n) = n { by count_scc }
theorem b_par_2(h: 0 = 0): 0 = 0 {
    let _cite = a_fb();
    by count_scc
}
";
    let specs = [
        ("a", mod_a, LintProfile::Default),
        ("b", mod_b, LintProfile::Default),
    ];

    let mut e1 = elab_with(1);
    e1.register_native_tactic("count_scc", || {
        make_counting_assume_tactic(&SCC_RUNS, &SCC_THREADS, 1)
    });
    let out1 = e1
        .elab_cyclic_modules_cached(&specs, None, true)
        .expect("serial cyclic SCC");

    SCC_RUNS.store(0, Ordering::SeqCst);
    SCC_THREADS
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .unwrap()
        .clear();
    let mut e4 = elab_with(4);
    e4.register_native_tactic("count_scc", || {
        make_counting_assume_tactic(&SCC_RUNS, &SCC_THREADS, 2)
    });
    let out4 = e4
        .elab_cyclic_modules_cached(&specs, None, true)
        .expect("parallel cyclic SCC");

    assert_eq!(
        SCC_RUNS.load(Ordering::SeqCst),
        4,
        "all 4 parallel SCC leaf theorems must run once without serial re-elaboration"
    );
    assert!(SCC_THREADS.get().unwrap().lock().unwrap().len() >= 2);
    assert_eq!(e4.psi(), e1.psi());
    let w1: Vec<_> = out1.warnings.iter().map(|ws| warnings_of(ws)).collect();
    let w4: Vec<_> = out4.warnings.iter().map(|ws| warnings_of(ws)).collect();
    assert_eq!(w4, w1);
    assert_eq!(out4.records.len(), out1.records.len());
    assert_eq!(out4.elaborated_items, out1.elaborated_items);

    let mut replayed = elab_with(1);
    let mut old_to_new: BTreeMap<usize, usize> = BTreeMap::new();
    let base_len = replayed.psi().bindings.len();
    for p in 0..base_len {
        old_to_new.insert(p, p);
    }
    for rec in &out4.records {
        for offset in 0..rec.extension.len() {
            let abs = rec.base_psi_len + offset;
            old_to_new.insert(abs, abs);
        }
    }
    let replayed_warns = replayed
        .replay_scc_records(
            &out4.scopes,
            &out4.records,
            &out4.reexport_aliases,
            |_rec_idx, old_abs, _| old_to_new.get(&old_abs).copied(),
        )
        .expect("replayed SCC records after serial retry must succeed");
    let rw: Vec<_> = replayed_warns.iter().map(|ws| warnings_of(ws)).collect();
    assert_eq!(rw, w1);
    assert_eq!(replayed.psi(), e1.psi());
}
