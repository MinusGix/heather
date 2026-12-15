//! Controls for the shared semantic test-fixture boundary.

use std::sync::atomic::{AtomicU64, Ordering};

use crate::support::{self, Refusal};

static NONCE: AtomicU64 = AtomicU64::new(0);

fn temp(tag: &str) -> std::path::PathBuf {
    let n = NONCE.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "heather-semantic-test-support-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    path
}

#[test]
fn a_corrupt_fixture_image_rebuilds_before_fresh_suffixes_run() {
    let dir = temp("corrupt");
    let modules = &[(
        "base",
        "theorem stable(n: Nat): n = n { refl }\nfn value() -> Nat { 0 }\n",
    )];
    let cold = support::semantic_test_base_at(modules, dir.clone());
    let expected = cold.psi().clone();

    let artifact = std::fs::read_dir(dir.join("modules-v1"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        // The store also holds a `.latest` pointer per module (the
        // slice-replay commit); corrupting *that* leaves the image valid
        // and proves nothing. Take the image itself.
        .find(|path| path.extension().is_some_and(|ext| ext == "hmi"))
        .expect("one semantic test image");
    std::fs::write(artifact, b"not an image").unwrap();
    let mut rebuilt = support::semantic_test_base_at(modules, dir.clone());
    assert_eq!(rebuilt.psi(), &expected);
    rebuilt
        .elab_module_source(
            "consumer",
            "import base; theorem uses_stable(n: Nat): n = n { stable(n) }",
        )
        .expect("a fresh suffix sees the rebuilt semantic world");

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn acyclic_prefix_cold_publish_warm_replay_checks_probe_under_no_gate() {
    let root = temp("acyclic-warm");
    let image_dir = root.join("images");
    let decl_dir = root.join("verdicts");
    let modules = &[
        (
            "ac_a",
            "fn bump(n: Nat) -> Nat { Succ(n) }\ntheorem bump_zero(): bump(0) = 1 { refl }\n",
        ),
        (
            "ac_b",
            "import ac_a;\nfn bump2(n: Nat) -> Nat { bump(bump(n)) }\ntheorem bump2_one(): bump2(1) = 3 { refl }\n",
        ),
    ];

    let (cold, cold_stats) =
        support::semantic_test_base_at_with_stats(modules, image_dir.clone(), decl_dir.clone());
    assert_eq!(cold_stats.hmi_hits, 0);
    assert!(cold_stats.verdict_checked > 0, "cold run must kernel-check prefix: {cold_stats:?}");

    let (mut warm, warm_stats) =
        support::semantic_test_base_at_with_stats(modules, image_dir.clone(), decl_dir.clone());
    assert_eq!(warm_stats.hmi_hits, 2, "both acyclic modules must replay from .hmi: {warm_stats:?}");
    assert_eq!(
        warm_stats.verdict_checked, 0,
        "warm replay must perform zero kernel checks on the prefix: {warm_stats:?}"
    );
    assert_eq!(
        warm_stats.verdict_statements_checked, 0,
        "warm replay must perform zero statement kernel checks on the prefix: {warm_stats:?}"
    );
    assert!(
        warm_stats.verdict_hits + warm_stats.verdict_replay_hits + warm_stats.verdict_statement_hits > 0,
        "warm replay must vouch via verdict store: {warm_stats:?}"
    );
    assert_eq!(warm.psi(), cold.psi());

    // Valid probe on top of warm base passes under NoGate.
    warm.elab_module_source(
        "probe_ok",
        "import ac_b;\ntheorem ok(): bump2(2) = 4 { refl }\n",
    )
    .expect("valid probe checks on warm base");

    // Mutated/false probe must still be refused by the kernel.
    support::assert_refused(
        &mut warm,
        "probe_bad",
        "import ac_b;\ntheorem bad(): bump2(2) = 5 { refl }\n",
        Refusal::Kernel,
    );

    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn cyclic_scc_and_post_scc_cold_publish_warm_replay_via_decl_record_cache() {
    let root = temp("cyclic-warm");
    let image_dir = root.join("images");
    let decl_dir = root.join("verdicts");
    let modules = &[
        ("cs_base", "fn seed() -> Nat { 5 }\n"),
        (
            "cs_right",
            "import cs_left;\nfn unwrap_add(w: BoxNat) -> Nat { match w { MkBox(n) => Succ(n) } }\ntheorem right_ok(): wrap_seed() = 6 { refl }\n",
        ),
        (
            "cs_left",
            "import cs_base;\nimport cs_right;\ninductive BoxNat { MkBox(n: Nat) }\nfn wrap_seed() -> Nat { unwrap_add(MkBox(seed())) }\n",
        ),
        (
            "cs_after",
            "import cs_left;\nfn post_seed() -> Nat { Succ(wrap_seed()) }\ntheorem after_ok(): post_seed() = 7 { refl }\n",
        ),
    ];

    let (cold, cold_stats) =
        support::semantic_test_base_at_with_stats(modules, image_dir.clone(), decl_dir.clone());
    assert_eq!(cold_stats.hmi_hits, 0);
    assert_eq!(cold_stats.scc_replayed_modules, 0);
    assert!(cold_stats.verdict_checked > 0, "cold cyclic run must kernel-check: {cold_stats:?}");
    assert!(
        image_dir.join("decl-records").exists(),
        "cold cyclic run must populate decl-records/"
    );

    let (mut warm, warm_stats) =
        support::semantic_test_base_at_with_stats(modules, image_dir.clone(), decl_dir.clone());
    assert_eq!(warm_stats.hmi_hits, 1, "acyclic prefix module must replay from .hmi: {warm_stats:?}");
    assert_eq!(
        warm_stats.scc_replayed_modules, 3,
        "cyclic SCC (2) + post-SCC module (1) must replay from DeclRecordCache: {warm_stats:?}"
    );
    assert_eq!(
        warm_stats.verdict_checked, 0,
        "warm cyclic+post-SCC replay must perform zero kernel checks on the prefix: {warm_stats:?}"
    );
    assert!(warm_stats.verdict_hits > 0, "warm replay must vouch via verdict store: {warm_stats:?}");
    assert_eq!(warm.psi(), cold.psi());

    // Valid probe on top passes.
    warm.elab_module_source(
        "probe_ok",
        "import cs_left;\nimport cs_right;\nimport cs_after;\ntheorem check(): post_seed() = 7 { after_ok() }\n",
    )
    .expect("probe checks over warm cyclic+post-SCC base");

    // Mutated/false probe is still refused by the kernel (NoGate).
    support::assert_refused(
        &mut warm,
        "probe_bad",
        "import cs_after;\ntheorem bad(): post_seed() = 8 { refl }\n",
        Refusal::Kernel,
    );

    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn invalidating_prefix_module_source_rebuilds_without_stale_reuse() {
    let root = temp("invalidate");
    let image_dir = root.join("images");
    let decl_dir = root.join("verdicts");

    let base_v1 = "fn seed() -> Nat { 5 }\n";
    let left_v1 = "import inv_base;\nimport inv_right;\ninductive BoxNat { MkBox(n: Nat) }\nfn wrap_seed() -> Nat { unwrap_add(MkBox(seed())) }\n";
    let right_v1 = "import inv_left;\nfn unwrap_add(w: BoxNat) -> Nat { match w { MkBox(n) => Succ(n) } }\ntheorem right_ok(): wrap_seed() = 6 { refl }\n";
    let after_v1 = "import inv_left;\ntheorem after_ok(): wrap_seed() = 6 { refl }\n";

    let modules_v1 = &[
        ("inv_base", base_v1),
        ("inv_right", right_v1),
        ("inv_left", left_v1),
        ("inv_after", after_v1),
    ];
    let (_cold, _) =
        support::semantic_test_base_at_with_stats(modules_v1, image_dir.clone(), decl_dir.clone());

    // 1. Edit only one theorem inside `inv_right`: incremental DeclRecord replay
    //    reuses unchanged SCC declarations while re-elaborating the edited one.
    let right_v2 = "import inv_left;\nfn unwrap_add(w: BoxNat) -> Nat { match w { MkBox(n) => Succ(n) } }\ntheorem right_ok(): wrap_seed() = 6 { refl }\ntheorem right_extra(): Succ(wrap_seed()) = 7 { refl }\n";
    let modules_v2 = &[
        ("inv_base", base_v1),
        ("inv_right", right_v2),
        ("inv_left", left_v1),
        ("inv_after", after_v1),
    ];
    let (mut elab_v2, stats_v2) =
        support::semantic_test_base_at_with_stats(modules_v2, image_dir.clone(), decl_dir.clone());
    assert!(
        stats_v2.scc_replayed_items > 0,
        "editing one item in a cyclic SCC should incrementally replay unchanged items: {stats_v2:?}"
    );
    assert!(
        stats_v2.verdict_checked > 0,
        "the newly added theorem must be kernel-checked: {stats_v2:?}"
    );
    elab_v2
        .elab_module_source(
            "probe_v2",
            "import inv_left;\nimport inv_right;\ntheorem check_extra(): Succ(wrap_seed()) = 7 { right_extra() }\n",
        )
        .expect("probe sees newly added theorem");

    // 2. Invalidate the acyclic upstream `inv_base` (`seed() = 8` instead of `5`):
    //    forces clean rebuild of downstream cyclic SCC and post-SCC module with no stale reuse.
    let base_v3 = "fn seed() -> Nat { 8 }\n";
    let right_v3 = "import inv_left;\nfn unwrap_add(w: BoxNat) -> Nat { match w { MkBox(n) => Succ(n) } }\ntheorem right_ok(): wrap_seed() = 9 { refl }\n";
    let after_v3 = "import inv_left;\ntheorem after_ok(): wrap_seed() = 9 { refl }\n";
    let modules_v3 = &[
        ("inv_base", base_v3),
        ("inv_right", right_v3),
        ("inv_left", left_v1),
        ("inv_after", after_v3),
    ];
    let (mut elab_v3, stats_v3) =
        support::semantic_test_base_at_with_stats(modules_v3, image_dir.clone(), decl_dir.clone());
    assert_eq!(stats_v3.hmi_hits, 0, "edited base must not hit stale .hmi");
    assert_eq!(stats_v3.scc_replayed_modules, 0, "downstream SCCs must not hit stale exact bundle");
    assert!(stats_v3.verdict_checked > 0, "rebuilt prefix must be kernel-checked");
    elab_v3
        .elab_module_source(
            "probe_v3_ok",
            "import inv_left;\ntheorem new_val(): wrap_seed() = 9 { refl }\n",
        )
        .expect("probe sees invalidated value 9");
    support::assert_refused(
        &mut elab_v3,
        "probe_v3_stale",
        "import inv_left;\ntheorem stale_val(): wrap_seed() = 6 { refl }\n",
        Refusal::Kernel,
    );

    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn demand_test_base_materializes_only_demanded_cone_and_checks_probe_ungated() {
    let root = temp("demand-base");
    let image_dir = root.join("images");
    let decl_dir = root.join("verdicts");

    let mut big_src = String::from("fn used_fn(n: Nat) -> Nat { Succ(n) }\n");
    for k in 0..6 {
        big_src.push_str(&format!(
            "fn unused_fn_{k}(n: Nat) -> Nat {{ match n {{ Zero => {k}, Succ(m) => Succ(unused_fn_{k}(m)) }} }}\n\
             theorem unused_thm_{k}(): unused_fn_{k}(1) = {} {{ refl }}\n",
            k + 1
        ));
    }
    let unused_mod_src = "fn completely_unused() -> Nat { 42 }\n";
    let prefix = &[
        ("dm_big", big_src.as_str()),
        ("dm_unused", unused_mod_src),
    ];

    let base = support::demand_test_base_at(prefix, image_dir.clone(), decl_dir.clone());
    base.warm();
    // Second warm call should hit the clean-stamp fast path cleanly.
    base.warm();

    let probe_src = "import dm_big;\ntheorem probe_ok(): used_fn(4) = 5 { refl }\n";
    let out1 = base
        .check_probe("dm_probe", probe_src)
        .expect("valid demand probe checks");
    assert!(
        out1.replayed_items >= 1,
        "demanded prefix item `used_fn` must replay from DeclRecordCache (replayed={})",
        out1.replayed_items
    );
    assert_eq!(
        out1.prefix_verdict_checked, 0,
        "warmed prefix replay must perform zero kernel checks"
    );
    assert!(
        out1.prefix_verdict_hits > 0,
        "warmed prefix replay must vouch via verdict store"
    );
    assert!(
        out1.probe_kernel_checked > 0,
        "probe theorem must be genuinely kernel-checked under NoGate"
    );

    // Unused declarations and unused sibling modules must NOT be materialized in Ψ.
    let keys: Vec<String> = (0..out1.elab.psi().bindings.len())
        .filter_map(|i| out1.elab.global_key_at(i).map(str::to_string))
        .collect();
    assert!(
        keys.iter().any(|k| k.contains("used_fn")),
        "demanded `used_fn` must be in Ψ"
    );
    for k in 0..6 {
        assert!(
            !keys.iter().any(|name| name.contains(&format!("unused_fn_{k}"))),
            "unused_fn_{k} must not be materialized in demand-first Ψ: {keys:?}"
        );
    }
    assert!(
        !keys.iter().any(|name| name.contains("completely_unused")),
        "unused sibling module must not be materialized: {keys:?}"
    );

    // Running the EXACT same probe a second time must STILL kernel-check the
    // probe under NoGate (first run must never have polluted the verdict store).
    let out2 = base
        .check_probe("dm_probe", probe_src)
        .expect("second valid demand probe checks");
    assert_eq!(out2.prefix_verdict_checked, 0);
    assert!(
        out2.probe_kernel_checked > 0,
        "repeated probe must still be kernel-checked under NoGate"
    );

    // A mutated/failing probe must be refused by the kernel.
    let err = base
        .check_probe(
            "dm_probe_bad",
            "import dm_big;\ntheorem probe_bad(): used_fn(4) = 99 { refl }\n",
        )
        .err()
        .expect("mutated probe must be refused");
    assert!(
        matches!(err, heather_elab::ElabError::Kernel { .. }),
        "expected kernel refusal, got: {err}"
    );

    // Invalidating `used_fn` in prefix forces clean rebuild with no stale reuse.
    let edited_big = big_src.replace("Succ(n)", "Succ(Succ(n))");
    let edited_prefix = &[
        ("dm_big", edited_big.as_str()),
        ("dm_unused", unused_mod_src),
    ];
    let edited_base =
        support::demand_test_base_at(edited_prefix, image_dir.clone(), decl_dir.clone());
    edited_base
        .check_probe(
            "dm_probe_new",
            "import dm_big;\ntheorem probe_new(): used_fn(4) = 6 { refl }\n",
        )
        .expect("edited prefix produces updated result 6");
    assert!(
        edited_base.check_probe("dm_probe_stale", probe_src).is_err(),
        "stale equation `used_fn(4) = 5` must be refused after prefix invalidation"
    );

    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn in_process_prefix_sharing_and_isolated_per_test_state() {
    let m1 = (
        "iso_m1",
        "class Boxed<A> { val: A }\ninstance Boxed<Nat> { val := 3 }\nfn read_box<A: Boxed>() -> A { A.val }\n",
    );
    let m2 = (
        "iso_m2",
        "import iso_m1;\nfn plus_one(n: Nat) -> Nat { Succ(n) }\n",
    );
    let m3 = (
        "iso_m3",
        "import iso_m1;\nimport iso_m2;\ntheorem read_plus(): plus_one(read_box<Nat>()) = 4 { refl }\n",
    );

    // Overlapping prefixes in both `support::library` and `support::semantic_test_base`
    // reuse the shorter prefix and return identical committed worlds.
    let lib_short = support::library(&[m1, m2]);
    let lib_long = support::library(&[m1, m2, m3]);
    assert!(lib_long.psi().bindings.len() > lib_short.psi().bindings.len());

    let sem_short = support::semantic_test_base(&[m1, m2]);
    let sem_long = support::semantic_test_base(&[m1, m2, m3]);
    assert_eq!(sem_short.psi(), lib_short.psi());
    assert_eq!(sem_long.psi(), lib_long.psi());

    // Fork isolation: mutations, warnings, module names, and derived instances
    // in one fork must never leak into another fork of the same base.
    let mut fork_a = support::semantic_test_base(&[m1, m2, m3]);
    fork_a
        .elab_module_source(
            "only_in_a",
            "import iso_m1;\nfn uses_unused_param(x: Nat) -> Nat { read_box<Nat>() }\n",
        )
        .expect("fork_a checks");

    let mut fork_b = support::semantic_test_base(&[m1, m2, m3]);
    assert!(
        fork_b.take_warnings().is_empty(),
        "fork_b must start with empty diagnostic/warning history"
    );
    assert!(
        fork_b.derived_instances().is_empty(),
        "fork_b must not inherit derived instances from fork_a"
    );
    let err = fork_b
        .elab_module_source("only_in_b", "import only_in_a;\nfn f() -> Nat { 0 }\n")
        .expect_err("fork_b must not see fork_a's module");
    assert!(err.to_string().contains("unknown module `only_in_a`"), "{err}");
}

#[test]
fn clients_follow_the_implicit_common_prelude_even_when_its_dependencies_cycle() {
    let root = temp("common-cycle");
    let modules = &[
        ("core_a", "import core_b;\nfn seed() -> Nat { 5 }\n"),
        ("core_b", "import core_a;\nfn next() -> Nat { Succ(seed()) }\n"),
        ("common", "export core_b::{next};\n"),
        // No written dependency. Without the implicit edge, the acyclic
        // prefix tries to check this before core_a and core_b are ready.
        ("client", "theorem check_next(): next() = 6 { refl }\n"),
    ];
    let build = || support::semantic_test_base_at_with_stats(
        modules, root.join("images"), root.join("verdicts"),
    );
    let (_, cold) = build();
    assert!(cold.verdict_checked > 0);
    let (_, warm) = build();
    assert_eq!(warm.scc_replayed_modules, modules.len());
    assert_eq!(warm.verdict_checked, 0);
    let _ = std::fs::remove_dir_all(root);
}
