//! End-to-end CLI tests for Wave B1: unified demand-first `DeclRecord` cache
//! (`docs/language/modules-and-demand-roadmap.md` Wave B1).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NONCE: AtomicU64 = AtomicU64::new(0);

// A declaration may suspend to demand a dependency and then replay.
// Only final item rows count as fresh elaborations.
fn fresh_items<'a>(tsv: &'a str, module: &str) -> Vec<&'a str> {
    tsv.lines().filter_map(|line| {
        let mut cells = line.split('\t');
        if cells.next()? == "item" && cells.next()? == module { cells.next() } else { None }
    }).collect()
}

fn scratch_dir(tag: &str) -> PathBuf {
    let n = NONCE.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "heather-unified-demand-{tag}-{}-{n}-{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_check(cwd: &Path, cache_dir: &Path, extra: &[&str], file: &str) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(cwd).args([
        "check",
        "--no-daemon",
        "--cache",
        "--cache-dir",
        cache_dir.to_str().unwrap(),
    ]);
    cmd.args(extra).arg(file);
    cmd.output().expect("run heather check")
}

#[cfg(unix)]
struct DaemonGuard {
    root: PathBuf,
    sock: PathBuf,
}

#[cfg(unix)]
impl Drop for DaemonGuard {
    fn drop(&mut self) {
        let _ = Command::new(env!("CARGO_BIN_EXE_heather"))
            .args(["daemon", "stop", "--socket", self.sock.to_str().unwrap()])
            .output();
        let _ = std::fs::remove_dir_all(&self.root);
    }
}

#[cfg(unix)]
fn run_daemon_check(
    cwd: &Path,
    sock: &Path,
    cache_dir: &Path,
    extra: &[&str],
    file: &str,
) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(cwd).args([
        "check",
        "--daemon",
        "--socket",
        sock.to_str().unwrap(),
        "--cache",
        "--cache-dir",
        cache_dir.to_str().unwrap(),
    ]);
    cmd.args(extra).arg(file);
    cmd.output().expect("run heather check --daemon")
}

fn big_leaf_source() -> String {
    let mut src = String::from(
        "fn target_fn(n: Nat) -> Nat { Succ(n) }\n",
    );
    for k in 0..12 {
        src.push_str(&format!(
            "fn unused_fn_{k}(n: Nat) -> Nat {{ match n {{ Zero => {k}, Succ(m) => Succ(unused_fn_{k}(m)) }} }}\n\
             theorem unused_thm_{k}(): unused_fn_{k}(1) = {} {{ refl }}\n",
            k + 1
        ));
    }
    src
}

#[test]
fn cyclic_demand_follows_implicit_common_reexports_before_first_use() {
    let root = scratch_dir("common-reexport");
    let cache = root.join("cache");
    // Keep the prelude in the cyclic demand graph. A cold, dependency-ordered
    // run commits Pair first. Demand must be able to find it starting at mk.
    std::fs::write(root.join("common.hthr"), "export pair::{Pair};\n").unwrap();
    std::fs::write(root.join("pair.hthr"),
        "import common;\nrecord Pair<A, B> { fst: A, snd: B }\n").unwrap();
    let up = "fn mk(n: Nat) -> Pair<Nat, Nat> { Pair(n, n) }\n";
    let client = "import up;\ntheorem result(): mk(1).fst = 1 { refl }\n";
    std::fs::write(root.join("up.hthr"), up).unwrap();
    std::fs::write(root.join("client.hthr"), client).unwrap();

    let check = || run_check(&root, &cache, &["-L", "."], "client.hthr");
    let cold = check();
    assert!(cold.status.success(), "{cold:?}");
    let demand = check();
    assert!(demand.status.success(), "{demand:?}");
    assert!(String::from_utf8_lossy(&demand.stdout).contains("0 semantic modules replayed"),
        "upstream failure restarted the whole graph: {demand:?}");
    let exact = check();
    assert!(exact.status.success(), "{exact:?}");
    let out = String::from_utf8_lossy(&exact.stdout);
    assert!(out.contains("0 declarations kernel-checked")
        && out.contains("1 semantic module replayed"), "{exact:?}");

    // A stale proof would hide either a bad target or a changed dependency.
    for (file, src, bad) in [
        ("client.hthr", client, client.replace("= 1", "= 2")),
        ("up.hthr", up, up.replace("Pair(n, n)", "Pair(2, n)")),
    ] {
        std::fs::write(root.join(file), bad).unwrap();
        for store in [&cache, &root.join(format!("cold-{file}"))] {
            let rejected = run_check(&root, store, &["-L", "."], "client.hthr");
            assert_eq!(rejected.status.code(), Some(1), "{file} {store:?}: {rejected:?}");
            assert!(String::from_utf8_lossy(&rejected.stderr).contains("conv/mismatch"),
                "{file} {store:?}: {rejected:?}");
        }
        std::fs::write(root.join(file), src).unwrap();
        let repaired = check();
        assert!(repaired.status.success(), "{file}: {repaired:?}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn cyclic_expectations_replay_only_matched_refusals_and_keep_accepted_items() {
    let root = scratch_dir("cyclic-expectations");
    let cache = root.join("cache");
    let base = "import peer;\nfn seed() -> Nat { 1 }\n";
    std::fs::write(root.join("base.hthr"), base).unwrap();
    std::fs::write(root.join("peer.hthr"), "import base;\nfn other() -> Nat { seed() }\n").unwrap();
    let cases = "import base;\n\
                 fn accepted() -> Nat { 4 }\n\
                 // expect-error(kernel)\n\
                 theorem wrong(): seed() = 2 { refl }\n\
                 fn after() -> Nat { accepted() }\n";
    std::fs::write(root.join("cases.hthr"), cases).unwrap();
    std::fs::write(root.join("client.hthr"),
        "import cases;\ntheorem uses(): after() = 4 { refl }\n").unwrap();
    let check = |file| run_check(&root, &cache, &["-L", ".", "--expectations", "--timings", "-"], file);
    let matched = |out: &Output| {
        assert!(out.status.success(), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains("1 expected refusal matched"), "{out:?}");
    };
    let cold = check("cases.hthr");
    matched(&cold);
    assert!(fresh_items(&String::from_utf8_lossy(&cold.stderr), "cases").contains(&"wrong"));
    let warm = check("cases.hthr");
    matched(&warm);
    assert!(fresh_items(&String::from_utf8_lossy(&warm.stderr), "cases").is_empty(), "{warm:?}");

    // The importing theorem needs the successful declarations on both sides
    // of the refusal, even when the checker replays the entire dependency.
    matched(&check("client.hthr"));
    let imported = check("client.hthr");
    matched(&imported);
    assert!(fresh_items(&String::from_utf8_lossy(&imported.stderr), "cases").is_empty(), "{imported:?}");

    let plain = run_check(&root, &cache, &["-L", "."], "cases.hthr");
    assert_eq!(plain.status.code(), Some(1), "{plain:?}");
    assert!(String::from_utf8_lossy(&plain.stderr).contains("the kernel rejected `wrong`"), "{plain:?}");

    std::fs::write(root.join("cases.hthr"), cases.replace("(kernel)", "(mismatch)")).unwrap();
    let mismatch = check("cases.hthr");
    assert_eq!(mismatch.status.code(), Some(1), "{mismatch:?}");
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("not as `expect-error(mismatch)`"), "{mismatch:?}");
    std::fs::write(root.join("cases.hthr"), cases).unwrap();
    std::fs::write(root.join("base.hthr"), base.replace("{ 1 }", "{ 2 }")).unwrap();
    let now_valid = check("cases.hthr");
    assert_eq!(now_valid.status.code(), Some(1), "{now_valid:?}");
    assert!(String::from_utf8_lossy(&now_valid.stderr).contains("this declaration checks"), "{now_valid:?}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn cyclic_replay_restores_an_inline_record_before_field_projection() {
    let root = scratch_dir("inline-record");
    let cache = root.join("cache");
    // Witness<Type> lies above the generated Ty 0 code's level. The theorem
    // carries an inline tag and no kernel dependency on the record declaration.
    std::fs::write(root.join("up.hthr"),
        "import peer;\n\
         record Witness<A> { head: A }\n\
         theorem witness(n: Type): Witness<Type> { Witness(n) }\n").unwrap();
    std::fs::write(root.join("peer.hthr"), "import up;\nfn other() -> Nat { 1 }\n").unwrap();
    let client = "import up;\nfn use_head(n: Type) -> Type { let w = witness(n); w.head }\n";
    std::fs::write(root.join("client.hthr"), client).unwrap();

    let check = || run_check(&root, &cache, &["-L", "."], "client.hthr");
    let cold = check();
    assert!(cold.status.success(), "{cold:?}");
    let warm = check();
    assert!(warm.status.success(), "{warm:?}");

    std::fs::write(root.join("client.hthr"), client.replace("w.head", "w.missing")).unwrap();
    let rejected = check();
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("`Witness` has no field `missing`"),
        "{rejected:?}");
    let _ = std::fs::remove_dir_all(&root);
}

// `issues/instance-demand-misses-generated-instance.md`: the instances a
// `generate` writes have no row in the instance index, so a first decision
// that misses its instance has to demand the import's `generate` items.
#[test]
fn first_use_of_an_imported_generated_instance_is_demanded() {
    let root = scratch_dir("generated-instance");
    let cache = root.join("cache");
    let lib = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");
    std::fs::write(root.join("leaf.hthr"),
        "import bool;\n\
         import derive;\n\
         inductive Vendor { Intel, Amd }\n\
         generate decidable_eq(Vendor);\n").unwrap();
    // The comparison is the client's first and only use of the instance.
    std::fs::write(root.join("client.hthr"),
        "import bool;\n\
         import leaf;\n\
         fn same(a: Vendor, b: Vendor) → Bool { a == b }\n\
         theorem same_intel(): same(Intel, Intel) = True { refl }\n\
         theorem differ(): same(Intel, Amd) = False { refl }\n").unwrap();

    let check = |file| run_check(&root, &cache, &["-L", lib, "-L", "."], file);
    let leaf = check("leaf.hthr");
    assert!(leaf.status.success(), "{leaf:?}");
    let cold = check("client.hthr");
    assert!(cold.status.success(), "{cold:?}");
    let warm = check("client.hthr");
    assert!(warm.status.success(), "{warm:?}");

    // The demand does not make the comparison decidable at a type without one.
    std::fs::write(root.join("client.hthr"),
        "import bool;\n\
         import leaf;\n\
         inductive Plain { One, Two }\n\
         fn same(a: Plain, b: Plain) → Bool { a == b }\n").unwrap();
    let refused = check("client.hthr");
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    assert!(String::from_utf8_lossy(&refused.stderr).contains("it has no `Decide` instance"),
        "{refused:?}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn direct_import_of_non_umbrella_leaf_replays_only_demand_cone() {
    let root = scratch_dir("direct-leaf");
    let cache = root.join("cache");

    // 25-declaration leaf module with NO `export import` umbrella.
    std::fs::write(root.join("big_leaf.hthr"), big_leaf_source()).unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import big_leaf;\ntheorem use_one(): target_fn(5) = 6 { refl }\n",
    )
    .unwrap();

    // 1. Pre-check `big_leaf.hthr` so its `.hmi` header is clean on disk.
    let pre = run_check(&root, &cache, &[], "big_leaf.hthr");
    assert_eq!(pre.status.code(), Some(0), "pre stderr: {}", String::from_utf8_lossy(&pre.stderr));

    // 2. Brand-new client directly importing `big_leaf` engages demand-first
    //    `DeclRecord` replay: only `target_fn` + `use_one` are materialized;
    //    all 24 unused declarations in `big_leaf` stay absent from `--timings`.
    let tsv1_path = root.join("c1.tsv");
    let c1 = run_check(
        &root,
        &cache,
        &["--timings", tsv1_path.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(c1.status.code(), Some(0), "c1 stderr: {}", String::from_utf8_lossy(&c1.stderr));
    let c1_out = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1_out.contains("0 semantic modules replayed")
            && c1_out.contains("1 declaration kernel-checked"),
        "expected demand-first check on direct non-umbrella import, got: {c1_out}"
    );
    let tsv1 = std::fs::read_to_string(&tsv1_path).unwrap();
    assert!(tsv1.contains("big_leaf\ttarget_fn"), "demanded `target_fn` expected:\n{tsv1}");
    assert!(tsv1.contains("client\tuse_one"), "target `use_one` expected:\n{tsv1}");
    for k in 0..12 {
        assert!(
            !tsv1.contains(&format!("unused_fn_{k}"))
                && !tsv1.contains(&format!("unused_thm_{k}")),
            "unused decl {k} must not enter elaboration:\n{tsv1}"
        );
    }

    // 3. Edit `client.hthr` to add a second theorem: `target_fn` and `use_one`
    //    replay directly from `DeclRecordCache`; only `use_two` elaborates.
    std::fs::write(
        root.join("client.hthr"),
        "import big_leaf;\n\
         theorem use_one(): target_fn(5) = 6 { refl }\n\
         theorem use_two(): target_fn(8) = 9 { refl }\n",
    )
    .unwrap();
    let tsv2_path = root.join("c2.tsv");
    let c2 = run_check(
        &root,
        &cache,
        &["--timings", tsv2_path.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(c2.status.code(), Some(0), "c2 stderr: {}", String::from_utf8_lossy(&c2.stderr));
    let c2_out = String::from_utf8_lossy(&c2.stdout);
    assert!(
        c2_out.contains("1 declaration kernel-checked")
            && c2_out.contains("0 semantic modules replayed")
            && c2_out.contains("2 declarations replayed after an edit"),
        "expected `target_fn` + `use_one` to replay from DeclRecordCache, got: {c2_out}"
    );
    let tsv2 = std::fs::read_to_string(&tsv2_path).unwrap();
    assert_eq!(fresh_items(&tsv2, "client"), ["use_two"], "{tsv2}");
    assert!(fresh_items(&tsv2, "big_leaf").is_empty(), "`target_fn` should replay:\n{tsv2}");
    assert!(!tsv2.contains("unused_fn_0"), "unused decls must stay absent:\n{tsv2}");

    // 4. Unchanged re-check hits exact demand bundle with 0 kernel checks.
    let exact = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(exact.status.code(), Some(0), "exact stderr: {}", String::from_utf8_lossy(&exact.stderr));
    let exact_out = String::from_utf8_lossy(&exact.stdout);
    assert!(
        exact_out.contains("0 declarations kernel-checked")
            && exact_out.contains("1 semantic module replayed"),
        "expected exact demand bundle hit, got: {exact_out}"
    );

    // 5. `--only` works seamlessly on `client.hthr` via its CleanModuleStamp.
    let only = run_check(&root, &cache, &["--only", "use_two"], "client.hthr");
    assert_eq!(only.status.code(), Some(0), "only stderr: {}", String::from_utf8_lossy(&only.stderr));
    let only_out = String::from_utf8_lossy(&only.stdout);
    assert!(
        only_out.contains("client.hthr: ok (only) — 1 declaration elaborated for --only, 1 replayed"),
        "expected --only demand-cone hit via CleanModuleStamp, got: {only_out}"
    );

    // 6. Downstream module `client2.hthr` importing `client` sees `client` as
    //    verified clean via CleanModuleStamp and checks on demand.
    std::fs::write(
        root.join("client2.hthr"),
        "import client;\ntheorem use_client(): use_one() = use_one() { refl }\n",
    )
    .unwrap();
    let c3 = run_check(&root, &cache, &[], "client2.hthr");
    assert_eq!(c3.status.code(), Some(0), "c3 stderr: {}", String::from_utf8_lossy(&c3.stderr));
    let c3_out = String::from_utf8_lossy(&c3.stdout);
    assert!(
        c3_out.contains("1 declaration kernel-checked")
            && c3_out.contains("0 semantic modules replayed")
            && c3_out.contains("2 declarations replayed after an edit"),
        "expected downstream `client2` to replay `target_fn` + `use_one` from DeclRecordCache, got: {c3_out}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn daemon_direct_import_of_non_umbrella_leaf_replays_only_demand_cone() {
    let root = scratch_dir("daemon-direct-leaf");
    let sock = root.join("heather.sock");
    let cache = root.join("cache");
    let _guard = DaemonGuard {
        root: root.clone(),
        sock: sock.clone(),
    };

    std::fs::write(root.join("big_leaf.hthr"), big_leaf_source()).unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import big_leaf;\ntheorem use_one(): target_fn(5) = 6 { refl }\n",
    )
    .unwrap();

    // 1. Pre-check `big_leaf.hthr` through daemon.
    let pre = run_daemon_check(&root, &sock, &cache, &[], "big_leaf.hthr");
    assert_eq!(pre.status.code(), Some(0), "pre stderr: {}", String::from_utf8_lossy(&pre.stderr));

    // 2. Brand-new client directly importing `big_leaf` checks on demand in daemon.
    let tsv1_path = root.join("d1.tsv");
    let c1 = run_daemon_check(
        &root,
        &sock,
        &cache,
        &["--timings", tsv1_path.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(c1.status.code(), Some(0), "c1 stderr: {}", String::from_utf8_lossy(&c1.stderr));
    let c1_out = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1_out.contains("0 semantic modules replayed")
            && c1_out.contains("1 declaration kernel-checked"),
        "expected daemon demand-first replay on direct leaf import, got: {c1_out}"
    );
    let tsv1 = std::fs::read_to_string(&tsv1_path).unwrap();
    assert!(tsv1.contains("big_leaf\ttarget_fn"), "demanded `target_fn` expected:\n{tsv1}");
    assert!(!tsv1.contains("unused_fn_0"), "unused decls must stay absent:\n{tsv1}");
    assert!(!tsv1.contains("unused_thm_11"), "unused decls must stay absent:\n{tsv1}");

    // 3. Edit client in daemon -> replays `target_fn` + `use_one` from DeclRecordCache.
    std::fs::write(
        root.join("client.hthr"),
        "import big_leaf;\n\
         theorem use_one(): target_fn(5) = 6 { refl }\n\
         theorem use_two(): target_fn(9) = 10 { refl }\n",
    )
    .unwrap();
    let c2 = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(c2.status.code(), Some(0), "c2 stderr: {}", String::from_utf8_lossy(&c2.stderr));
    let c2_out = String::from_utf8_lossy(&c2.stdout);
    assert!(
        c2_out.contains("1 declaration kernel-checked")
            && c2_out.contains("2 declarations replayed after an edit"),
        "expected daemon to replay 2 decls from DeclRecordCache, got: {c2_out}"
    );

    // 4. Unchanged re-check in daemon hits exact demand bundle.
    let exact = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(exact.status.code(), Some(0), "exact stderr: {}", String::from_utf8_lossy(&exact.stderr));
    let exact_out = String::from_utf8_lossy(&exact.stdout);
    assert!(
        exact_out.contains("0 declarations kernel-checked")
            && exact_out.contains("1 semantic module replayed"),
        "expected daemon exact demand hit, got: {exact_out}"
    );
}

#[test]
fn reordering_declarations_replays_all_with_zero_kernel_checks() {
    let root = scratch_dir("reorder");
    let cache = root.join("cache");

    std::fs::write(root.join("base.hthr"), "fn inc(n: Nat) -> Nat { Succ(n) }\n").unwrap();
    let decls: Vec<String> = (0..8)
        .map(|k| {
            format!(
                "fn f_{k}(n: Nat) -> Nat {{ inc(n) }}\n\
                 theorem t_{k}(): f_{k}({k}) = {} {{ refl }}\n",
                k + 1
            )
        })
        .collect();
    let original = format!("import base;\n{}", decls.join(""));
    std::fs::write(root.join("reorder.hthr"), &original).unwrap();

    // 1. Pre-check `base.hthr`, then check `reorder.hthr` (captures DeclRecords).
    let pre = run_check(&root, &cache, &[], "base.hthr");
    assert_eq!(pre.status.code(), Some(0), "pre stderr: {}", String::from_utf8_lossy(&pre.stderr));
    let first = run_check(&root, &cache, &[], "reorder.hthr");
    assert_eq!(first.status.code(), Some(0), "first stderr: {}", String::from_utf8_lossy(&first.stderr));

    // 2. Swap/reverse the declarations in `reorder.hthr` (putting theorems
    //    before functions and reversing order completely!).
    let mut swapped = String::from("import base;\n");
    for k in (0..8).rev() {
        swapped.push_str(&format!(
            "theorem t_{k}(): f_{k}({k}) = {} {{ refl }}\n\
             fn f_{k}(n: Nat) -> Nat {{ inc(n) }}\n",
            k + 1
        ));
    }
    std::fs::write(root.join("reorder.hthr"), &swapped).unwrap();

    let tsv_path = root.join("reorder.tsv");
    let reordered = run_check(
        &root,
        &cache,
        &["--timings", tsv_path.to_str().unwrap()],
        "reorder.hthr",
    );
    assert_eq!(
        reordered.status.code(),
        Some(0),
        "reordered stderr: {}",
        String::from_utf8_lossy(&reordered.stderr)
    );
    let out = String::from_utf8_lossy(&reordered.stdout);
    // 1 demanded fn in `base` + 16 declarations in `reorder` = 17 replayed, 0 kernel-checked!
    assert!(
        out.contains("0 declarations kernel-checked")
            && out.contains("17 declarations replayed after an edit"),
        "expected 100% DeclRecord replay with 0 kernel checks after reordering, got: {out}"
    );
    let tsv = std::fs::read_to_string(&tsv_path).unwrap();
    assert!(
        fresh_items(&tsv, "reorder").is_empty(),
        "no declaration of `reorder` should be re-elaborated after pure reordering:\n{tsv}"
    );
    assert!(
        !tsv.lines().any(|line| line.starts_with("retry\treorder\t") || line.starts_with("retry\tbase\t")),
        "cached theorem → forward function → imported function should replay without suspending:\n{tsv}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn middle_of_file_edit_replays_declarations_before_and_after_edit() {
    let root = scratch_dir("mid-edit");
    let cache = root.join("cache");

    std::fs::write(root.join("base.hthr"), "fn inc(n: Nat) -> Nat { Succ(n) }\n").unwrap();

    let build_src = |mid_decl: &str| {
        let mut src = String::from("import base;\n");
        for k in 0..9 {
            src.push_str(&format!(
                "theorem before_{k}(): inc({k}) = {} {{ refl }}\n",
                k + 1
            ));
        }
        src.push_str(&format!("{mid_decl}\n"));
        for k in 10..20 {
            src.push_str(&format!(
                "theorem after_{k}(): inc({k}) = {} {{ refl }}\n",
                k + 1
            ));
        }
        src
    };

    std::fs::write(
        root.join("twenty.hthr"),
        build_src("theorem middle_thm(): inc(9) = 10 { refl }"),
    )
    .unwrap();
    let pre = run_check(&root, &cache, &[], "base.hthr");
    assert_eq!(pre.status.code(), Some(0), "pre stderr: {}", String::from_utf8_lossy(&pre.stderr));
    let first = run_check(&root, &cache, &[], "twenty.hthr");
    assert_eq!(first.status.code(), Some(0), "first stderr: {}", String::from_utf8_lossy(&first.stderr));

    // Edit ONLY the 1 theorem in the middle of the 20-declaration file.
    std::fs::write(
        root.join("twenty.hthr"),
        build_src("theorem middle_thm(): inc(99) = 100 { refl }"),
    )
    .unwrap();
    let tsv_path = root.join("mid.tsv");
    let edited = run_check(
        &root,
        &cache,
        &["--timings", tsv_path.to_str().unwrap()],
        "twenty.hthr",
    );
    assert_eq!(
        edited.status.code(),
        Some(0),
        "edited stderr: {}",
        String::from_utf8_lossy(&edited.stderr)
    );
    let out = String::from_utf8_lossy(&edited.stdout);
    // 1 demanded `base::inc` + 9 before + 10 after = 20 replayed; only `middle_thm` (1) kernel-checked!
    assert!(
        out.contains("1 declaration kernel-checked")
            && out.contains("20 declarations replayed after an edit"),
        "expected 20 unchanged declarations (before AND after edit) to replay and 1 kernel-checked, got: {out}"
    );
    let tsv = std::fs::read_to_string(&tsv_path).unwrap();
    assert_eq!(fresh_items(&tsv, "twenty"), ["middle_thm"], "{tsv}");

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn proof_body_early_cutoff_across_modules_replays_downstream_with_zero_kernel_checks() {
    let root = scratch_dir("proof-cutoff");
    let cache = root.join("cache");

    let mod_a_src = |zero_proof: &str, zero_branch: &str| {
        format!(
            "fn add_a(a: Nat, b: Nat) -> Nat {{\n\
             \x20   match a {{ Zero => {zero_branch}, Succ(k) => Succ(add_a(k, b)) }}\n\
             }}\n\
             theorem add_a_zero(n: Nat): add_a(n, 0) = n {{\n\
             \x20   match n {{\n\
             \x20       Zero => {zero_proof},\n\
             \x20       Succ(k) => Nat::cong_succ(add_a_zero(k)),\n\
             \x20   }}\n\
             }}\n\
             fn unused_in_a() -> Nat {{ 77 }}\n"
        )
    };
    std::fs::write(root.join("mod_a.hthr"), mod_a_src("refl", "b")).unwrap();
    std::fs::write(
        root.join("mod_b.hthr"),
        "import mod_a;\n\
         theorem b_one(n: Nat): add_a(n, 0) = n { add_a_zero(n) }\n\
         theorem b_two(n: Nat): Succ(add_a(n, 0)) = Succ(n) { Nat::cong_succ(add_a_zero(n)) }\n",
    )
    .unwrap();

    // 1. Check `mod_a` cold, then check `mod_b` (demand-first populates DeclRecords for both).
    let a1 = run_check(&root, &cache, &[], "mod_a.hthr");
    assert_eq!(a1.status.code(), Some(0), "a1 stderr: {}", String::from_utf8_lossy(&a1.stderr));
    let b1 = run_check(&root, &cache, &[], "mod_b.hthr");
    assert_eq!(b1.status.code(), Some(0), "b1 stderr: {}", String::from_utf8_lossy(&b1.stderr));

    // 2. Edit ONLY `add_a_zero`'s proof body in `mod_a.hthr` to a distinct kernel
    //    proof term (`sym(refl)` vs `refl`), keeping its statement identical!
    std::fs::write(root.join("mod_a.hthr"), mod_a_src("sym(refl)", "b")).unwrap();
    let a2 = run_check(&root, &cache, &[], "mod_a.hthr");
    assert_eq!(a2.status.code(), Some(0), "a2 stderr: {}", String::from_utf8_lossy(&a2.stderr));
    let a2_out = String::from_utf8_lossy(&a2.stdout);
    assert!(
        a2_out.contains("1 declaration kernel-checked"),
        "only the edited theorem in `mod_a` should face the kernel, got: {a2_out}"
    );

    // 3. Re-check downstream `mod_b.hthr`: `mod_a::add_a`, `mod_b::b_one`, and
    //    `mod_b::b_two` ALL replay from DeclRecordCache with 0 kernel checks
    //    and 0 elaborations in `mod_a` or `mod_b`!
    let tsv_path = root.join("b2.tsv");
    let b2 = run_check(
        &root,
        &cache,
        &["--timings", tsv_path.to_str().unwrap()],
        "mod_b.hthr",
    );
    assert_eq!(b2.status.code(), Some(0), "b2 stderr: {}", String::from_utf8_lossy(&b2.stderr));
    let b2_out = String::from_utf8_lossy(&b2.stdout);
    let tsv = std::fs::read_to_string(&tsv_path).unwrap();
    assert!(
        b2_out.contains("0 declarations kernel-checked")
            && b2_out.contains("3 declarations replayed after an edit"),
        "expected proof-body early cutoff across modules with 0 kernel checks in `mod_b`, got: {b2_out}\ntsv:\n{tsv}"
    );
    assert!(
        fresh_items(&tsv, "mod_b").is_empty() && fresh_items(&tsv, "mod_a").is_empty(),
        "no declaration of `mod_a` or `mod_b` should be re-elaborated after proof-body edit in `mod_a`:\n{tsv}"
    );

    // 4. Negative control: editing the transparent body of `mod_a::add_a`
    //    changes its PsiHashIndex hash and invalidates `mod_b` cleanly.
    std::fs::write(
        root.join("mod_a.hthr"),
        "fn add_a(a: Nat, b: Nat) -> Nat {\n\
             match a { Zero => Succ(b), Succ(k) => Succ(add_a(k, b)) }\n\
         }\n\
         theorem add_a_zero(n: Nat): add_a(n, 0) = Succ(n) {\n\
             match n {\n\
                 Zero => refl,\n\
                 Succ(k) => Nat::cong_succ(add_a_zero(k)),\n\
             }\n\
         }\n\
         fn unused_in_a() -> Nat { 77 }\n",
    )
    .unwrap();
    let a3 = run_check(&root, &cache, &[], "mod_a.hthr");
    assert_eq!(a3.status.code(), Some(0), "a3 stderr: {}", String::from_utf8_lossy(&a3.stderr));
    let b3 = run_check(&root, &cache, &[], "mod_b.hthr");
    assert_eq!(
        b3.status.code(),
        Some(1),
        "transparent body change in `mod_a::add_a` must invalidate `mod_b`, stdout: {}",
        String::from_utf8_lossy(&b3.stdout)
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn tactic_only_upstream_import_is_never_touched_under_demand_replay() {
    let root = scratch_dir("tactic-decouple");
    let cache = root.join("cache");

    std::fs::write(
        root.join("tac_helper.hthr"),
        "fn tac_only_sentinel() -> Nat { 999 }\n\
         theorem tac_only_thm(): tac_only_sentinel() = 999 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("mid.hthr"),
        "import tac_helper for tactics;\n\
         fn add_m(a: Nat, b: Nat) -> Nat {\n\
             match a { Zero => b, Succ(k) => Succ(add_m(k, b)) }\n\
         }\n\
         theorem add_m_zero(n: Nat): add_m(n, 0) = n {\n\
             match n { Zero => refl, Succ(k) => Nat::cong_succ(add_m_zero(k)) }\n\
         }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import mid;\n\
         theorem use_mid(n: Nat): add_m(n, 0) = n { add_m_zero(n) }\n",
    )
    .unwrap();

    // 1. Pre-check `mid.hthr` cold -> caches `tac_helper` and `mid`.
    let pre = run_check(&root, &cache, &[], "mid.hthr");
    assert_eq!(pre.status.code(), Some(0), "pre stderr: {}", String::from_utf8_lossy(&pre.stderr));

    // 2. Check `client.hthr` via demand-first replay: `tac_helper` is never touched.
    let tsv1_path = root.join("tac1.tsv");
    let c1 = run_check(
        &root,
        &cache,
        &["--timings", tsv1_path.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(c1.status.code(), Some(0), "c1 stderr: {}", String::from_utf8_lossy(&c1.stderr));
    let c1_out = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1_out.contains("(1 tactic-only skipped)")
            && c1_out.contains("1 declaration kernel-checked"),
        "expected tactic-only upstream to be skipped under demand replay, got: {c1_out}"
    );
    let tsv1 = std::fs::read_to_string(&tsv1_path).unwrap();
    assert!(
        !tsv1.contains("tac_helper\t"),
        "tactic-only upstream `tac_helper` must never enter timings:\n{tsv1}"
    );

    // 3. Edit `client.hthr`: `add_m` + `add_m_zero` + `use_mid` replay from
    //    `DeclRecordCache`, and `tac_helper` stays completely untouched.
    std::fs::write(
        root.join("client.hthr"),
        "import mid;\n\
         theorem use_mid(n: Nat): add_m(n, 0) = n { add_m_zero(n) }\n\
         theorem use_mid_2(n: Nat): Succ(add_m(n, 0)) = Succ(n) { Nat::cong_succ(add_m_zero(n)) }\n",
    )
    .unwrap();
    let tsv2_path = root.join("tac2.tsv");
    let c2 = run_check(
        &root,
        &cache,
        &["--timings", tsv2_path.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(c2.status.code(), Some(0), "c2 stderr: {}", String::from_utf8_lossy(&c2.stderr));
    let c2_out = String::from_utf8_lossy(&c2.stdout);
    let tsv2 = std::fs::read_to_string(&tsv2_path).unwrap();
    assert!(
        c2_out.contains("(1 tactic-only skipped)")
            && c2_out.contains("1 declaration kernel-checked")
            && c2_out.contains("3 declarations replayed after an edit"),
        "expected 3 replayed decls and 1 tactic-only skipped, got: {c2_out}\ntsv:\n{tsv2}"
    );
    assert!(
        !tsv2.contains("tac_helper\t"),
        "tactic-only upstream `tac_helper` must never enter timings on edit:\n{tsv2}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn review_cache_faithfully_reports_unused_imports_acyclic_and_cyclic() {
    let root = scratch_dir("review-cache");
    let cache = root.join("cache");

    // Acyclic modules: `used`, `unused_a`, and `acyc_target`.
    std::fs::write(root.join("used.hthr"), "fn used_fn(n: Nat) -> Nat { Succ(n) }\n").unwrap();
    std::fs::write(root.join("unused_a.hthr"), "fn dead_a(n: Nat) -> Nat { n }\n").unwrap();
    std::fs::write(
        root.join("acyc_target.hthr"),
        "import used;\nimport unused_a;\n\
         theorem ok(): used_fn(1) = 2 { refl }\n",
    )
    .unwrap();

    // Cyclic upstream `{cyc_a <-> cyc_b}` + dead `unused_b` + `cyc_target`.
    std::fs::write(
        root.join("cyc_a.hthr"),
        "import cyc_b;\n\
         fn a_base(n: Nat) -> Nat { Succ(n) }\n\
         theorem a_uses_b(): b_fn(0) = 1 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("cyc_b.hthr"),
        "import cyc_a;\n\
         fn b_fn(n: Nat) -> Nat { a_base(n) }\n",
    )
    .unwrap();
    std::fs::write(root.join("unused_b.hthr"), "fn dead_b(n: Nat) -> Nat { n }\n").unwrap();
    std::fs::write(
        root.join("cyc_target.hthr"),
        "import cyc_a;\nimport unused_b;\n\
         theorem cyc_ok(): a_base(2) = 3 { refl }\n",
    )
    .unwrap();

    // 1. Warm the cache WITHOUT `--review` for both targets.
    let w1 = run_check(&root, &cache, &[], "acyc_target.hthr");
    assert_eq!(w1.status.code(), Some(0), "warm acyc: {}", String::from_utf8_lossy(&w1.stderr));
    let w2 = run_check(&root, &cache, &[], "cyc_target.hthr");
    assert_eq!(w2.status.code(), Some(0), "warm cyc: {}", String::from_utf8_lossy(&w2.stderr));

    // 2. Run `--review --cache` TWICE on both acyclic and cyclic targets:
    //    `unused-import` MUST fire on BOTH the 1st and 2nd runs (never swallowed
    //    by exact bundle or DeclRecord replay), while upstream replays from cache.
    for (file, dead) in [
        ("acyc_target.hthr", "unused_a"),
        ("cyc_target.hthr", "unused_b"),
    ] {
        for run in 1..=2 {
            let out = run_check(&root, &cache, &["--review", "--format", "json"], file);
            assert_eq!(
                out.status.code(),
                Some(0),
                "{file} review run {run} stderr: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                stdout.contains("unused-import") && stdout.contains(dead),
                "{file} review run {run} must report unused-import for `{dead}`, got:\n{stdout}"
            );
        }
    }

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn wave_parallel_cyclic_scc_scheduler_runs_branches_and_replays_warm() {
    let root = scratch_dir("parallel-scc");
    let cache = root.join("cache");

    // Shared 2-module cycle `{cyc_a <-> cyc_b}` at the base.
    std::fs::write(
        root.join("cyc_a.hthr"),
        "import cyc_b;\n\
         fn base_inc(n: Nat) -> Nat { Succ(n) }\n\
         theorem a_chk(): cyc_double(1) = 3 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("cyc_b.hthr"),
        "import cyc_a;\n\
         fn cyc_double(n: Nat) -> Nat { base_inc(base_inc(n)) }\n",
    )
    .unwrap();

    // 4 independent downstream branches that become ready simultaneously after `{cyc_a, cyc_b}`.
    for k in 1..=4 {
        std::fs::write(
            root.join(format!("branch_{k}.hthr")),
            format!(
                "import cyc_a;\nimport cyc_b;\n\
                 fn b{k}_fn(n: Nat) -> Nat {{ cyc_double(n) }}\n\
                 theorem b{k}_thm(): b{k}_fn({k}) = {} {{ refl }}\n",
                k + 2
            ),
        )
        .unwrap();
    }
    std::fs::write(
        root.join("top.hthr"),
        "import branch_1;\nimport branch_2;\nimport branch_3;\nimport branch_4;\n\
         theorem all_ok(): b1_fn(1) = 3 { refl }\n\
         theorem all_ok4(): b4_fn(4) = 6 { refl }\n",
    )
    .unwrap();

    // 1. Cold check with 4 module workers exercises wave-parallel SCC dispatch +
    //    `replay_scc_from_prefix` + clean-stamp publication.
    let cold = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .env("HEATHER_MODULE_WORKERS", "4")
        .args([
            "check",
            "--no-daemon",
            "--cache",
            "--cache-dir",
            cache.to_str().unwrap(),
            "top.hthr",
        ])
        .output()
        .expect("run cold parallel cyclic check");
    assert_eq!(
        cold.status.code(),
        Some(0),
        "cold parallel cyclic stderr: {}",
        String::from_utf8_lossy(&cold.stderr)
    );

    // 2. Warm demand-first replay over the cached cyclic closure succeeds with 0 kernel checks.
    let warm = run_check(&root, &cache, &[], "top.hthr");
    assert_eq!(
        warm.status.code(),
        Some(0),
        "warm cyclic stderr: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("0 declarations kernel-checked"),
        "expected warm replay with 0 kernel checks after parallel cold build, got:\n{warm_out}"
    );

    // 3. Introduce an error in one parallel branch (`branch_3`) and verify deterministic failure.
    std::fs::write(
        root.join("branch_3.hthr"),
        "import cyc_a;\nimport cyc_b;\n\
         fn b3_fn(n: Nat) -> Nat { cyc_double(n) }\n\
         theorem b3_bad(): b3_fn(3) = 999 { refl }\n",
    )
    .unwrap();
    let broken = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .env("HEATHER_MODULE_WORKERS", "4")
        .args([
            "check",
            "--no-daemon",
            "--cache",
            "--cache-dir",
            cache.to_str().unwrap(),
            "top.hthr",
        ])
        .output()
        .expect("run broken parallel cyclic check");
    assert_ne!(
        broken.status.code(),
        Some(0),
        "broken branch_3 must fail under wave-parallel SCC scheduler"
    );
    let err_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&broken.stdout),
        String::from_utf8_lossy(&broken.stderr)
    );
    assert!(
        err_out.contains("branch_3.hthr"),
        "expected diagnostic naming `branch_3.hthr`, got:\n{err_out}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

/// Regression for `issues/cache-replay-bind-tac-instance-missing.md`:
/// a tier-2 W-encoded `Bind` carrier (like `Tac<A>`) and a parameterized record
/// referencing earlier declarations (`MyReq`, `MyResp`, `MyBar`) must keep
/// `D#canon` / `D#tycode_fn` across fresh elaboration, `--build-jobs`, and
/// demand-first `DeclRecordCache` replay when a client demands the carrier
/// before its field types.
#[test]
fn tier2_bind_carrier_and_param_record_replay_cleanly_from_cache() {
    let root = scratch_dir("tier2-bind-replay");
    let cache = root.join("cache");
    let cache_bj = root.join("cache-bj");

    std::fs::write(
        root.join("m_tac.hthr"),
        "inductive MyReq { Go }\n\
         fn MyResp(r: MyReq) -> Type { match r { Go => Nat } }\n\
         inductive MyTac<A> { MPure(a: A), MAsk(r: MyReq, k: MyResp(r) -> MyTac<A>) }\n\
         fn mpure<A>(a: A) -> MyTac<A> { MPure(a) }\n\
         fn mgoal() -> MyTac<Nat> { MAsk(Go, λ x => MPure(x)) }\n\
         fn MyTac::bind<A, B>(self t: MyTac<A>, f: A -> MyTac<B>) -> MyTac<B> {\n\
             match t { MPure(a) => f(a), MAsk(r, k) => MAsk(r, λ x => k(x).bind(f)) }\n\
         }\n\
         instance Bind<MyTac> { bind := MyTac::bind }\n\
         inductive MyBar { BGo }\n\
         record MyBox<A> { bar: MyBar, val: A }\n\
         fn mk_box(n: Nat) -> MyBox<Nat> { MyBox(bar := BGo, val := n) }\n\
         fn MyBox::bind<A, B>(self b: MyBox<A>, f: A -> MyBox<B>) -> MyBox<B> { f(b.val) }\n\
         instance Bind<MyBox> { bind := MyBox::bind }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client1.hthr"),
        "import m_tac;\n\
         fn f_tac() -> MyTac<Nat> { let g <- mgoal(); mpure(g) }\n\
         fn f_box() -> MyBox<Nat> { let x <- mk_box(1); mk_box(x) }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client2.hthr"),
        "import m_tac;\n\
         fn f_tac2() -> MyTac<Nat> { let g <- mgoal(); mpure(Succ(g)) }\n\
         fn f_box2() -> MyBox<Nat> { let x <- mk_box(2); mk_box(Succ(x)) }\n",
    )
    .unwrap();

    // 1. Fresh build with `--cache`.
    let cold = run_check(&root, &cache, &[], "client1.hthr");
    assert_eq!(
        cold.status.code(),
        Some(0),
        "cold check stderr: {}",
        String::from_utf8_lossy(&cold.stderr)
    );

    // 2. Warm replay of `client1.hthr` (demands `MyTac`/`MyBox` before `MyReq`/`MyResp`/`MyBar`).
    let warm1 = run_check(&root, &cache, &[], "client1.hthr");
    assert_eq!(
        warm1.status.code(),
        Some(0),
        "warm client1 stderr: {}",
        String::from_utf8_lossy(&warm1.stderr)
    );
    let warm1_out = String::from_utf8_lossy(&warm1.stdout);
    assert!(
        warm1_out.contains("0 declarations kernel-checked"),
        "expected 0 kernel checks on warm replay of client1, got:\n{warm1_out}"
    );

    // 3. New client (`client2.hthr`) replaying `m_tac` on demand must resolve
    //    `Bind<MyTac>` / `Bind<MyBox>` and replay `m_tac` without cascading misses.
    let warm2 = run_check(&root, &cache, &[], "client2.hthr");
    assert_eq!(
        warm2.status.code(),
        Some(0),
        "warm client2 stderr: {}",
        String::from_utf8_lossy(&warm2.stderr)
    );
    let warm2_out = String::from_utf8_lossy(&warm2.stdout);
    assert!(
        warm2_out.contains("2 declarations kernel-checked"),
        "expected only client2's 2 functions kernel-checked (m_tac replayed cleanly), got:\n{warm2_out}"
    );

    // 4. `--build-jobs 2` pre-build of `m_tac.hthr` followed by demand-first replay.
    let bj = run_check(&root, &cache_bj, &["--build-jobs", "2"], "m_tac.hthr");
    assert_eq!(
        bj.status.code(),
        Some(0),
        "build-jobs stderr: {}",
        String::from_utf8_lossy(&bj.stderr)
    );
    let after_bj = run_check(&root, &cache_bj, &[], "client1.hthr");
    assert_eq!(
        after_bj.status.code(),
        Some(0),
        "replay after --build-jobs stderr: {}",
        String::from_utf8_lossy(&after_bj.stderr)
    );
    let after_bj_out = String::from_utf8_lossy(&after_bj.stdout);
    assert!(
        after_bj_out.contains("2 declarations kernel-checked"),
        "expected only client1's 2 functions kernel-checked after --build-jobs, got:\n{after_bj_out}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

/// A warm edit must refuse the same theorem as an independent cold build.
/// Prewarm the import separately to exercise demand records on the first
/// client check. Repeat over an upstream SCC to cover both replay plans.
fn assert_edit_refused(tag: &str, original: &str, edited: &str, reason: &str) {
    for cyclic in [false, true] {
        let root = scratch_dir(tag);
        let cache = root.join("cache");
        let prefix = if cyclic { "import peer;\n" } else { "" };
        std::fs::write(root.join("base.hthr"), format!("{prefix}fn seed() -> Nat {{ 2 }}\n")).unwrap();
        if cyclic {
            std::fs::write(root.join("peer.hthr"), "import base;\nfn copy() -> Nat { seed() }\n").unwrap();
        }
        let write_client = |body: &str| {
            std::fs::write(root.join("client.hthr"), format!("import base;\n{body}\n")).unwrap();
        };
        write_client(original);
        for file in ["base.hthr", "client.hthr"] {
            let out = run_check(&root, &cache, &[], file);
            assert!(out.status.success(), "{tag} cyclic={cyclic} {file}: {out:?}");
        }
        let hit = run_check(&root, &cache, &[], "client.hthr");
        assert!(
            hit.status.success() && String::from_utf8_lossy(&hit.stdout).contains("1 semantic module replayed"),
            "{tag} cyclic={cyclic} expected an exact demand hit: {hit:?}"
        );
        write_client(edited);
        for store in [root.join("cold"), cache] {
            let out = run_check(&root, &store, &[], "client.hthr");
            assert!(
                out.status.code() == Some(1) && String::from_utf8_lossy(&out.stderr).contains(reason),
                "{tag} cyclic={cyclic} {store:?}: expected {reason}, got {out:?}"
            );
        }
        let _ = std::fs::remove_dir_all(root);
    }
}

#[test]
fn unused_imports_follow_replayed_proofs_and_the_last_use_across_edits() {
    for width in ["1", "4"] {
        let root = scratch_dir("import-usage");
        let cache = root.join("cache");
        std::fs::write(root.join("base.hthr"), "import peer;\ntheorem one(): 1 = 1 { refl }\n").unwrap();
        std::fs::write(root.join("peer.hthr"), "import base;\nfn copy() -> Nat { 1 }\n").unwrap();
        assert!(run_check(&root, &cache, &[], "base.hthr").status.success());
        let check = |proof: &str, n: usize, exact: bool| {
            // The only use of the alias occurs inside a deferrable theorem body.
            let src = format!("import base as b;\ntheorem ok(): 1 = 1 {{ {proof} }}\n\
                fn other() -> Nat {{ {n} }}\nfn unchanged() -> Nat {{ 3 }}\n");
            std::fs::write(root.join("client.hthr"), src).unwrap();
            let out = Command::new(env!("CARGO_BIN_EXE_heather"))
                .current_dir(&root)
                .env("HEATHER_THEOREM_WORKERS", width)
                .args(["check", "--no-daemon", "--cache", "--cache-dir", "cache", "client.hthr"])
                .output().unwrap();
            assert!(out.status.success(), "{out:?}");
            let stdout = String::from_utf8_lossy(&out.stdout);
            if exact {
                assert!(stdout.contains("1 semantic module replayed"), "{out:?}");
            } else if n != 1 {
                assert!(stdout.contains("declarations replayed"), "{out:?}");
            }
            assert_eq!(String::from_utf8_lossy(&out.stderr).contains("lint/unused-import"),
                proof == "refl", "width {width}, {proof}, {n}: {out:?}");
        };
        check("b::one()", 1, false);
        check("b::one()", 2, false);
        check("refl", 2, false);
        check("refl", 3, false);
        check("b::one()", 3, false);
        check("refl", 2, true);
        check("b::one()", 2, true);
        let _ = std::fs::remove_dir_all(root);
    }
}

#[test]
fn patched_helper_and_theorem_replay_together_but_cannot_hide_a_broken_edit() {
    let root = scratch_dir("dense-patch");
    let cache = root.join("cache");
    std::fs::write(root.join("base.hthr"), "import peer;\nfn seed() -> Nat { 1 }\n").unwrap();
    std::fs::write(root.join("peer.hthr"), "import base;\nfn copy() -> Nat { seed() }\n").unwrap();
    assert!(run_check(&root, &cache, &[], "base.hthr").status.success());
    let write = |value: usize, expected: usize, other: usize| {
        let mut src = format!("import base;\nfn helper() -> Nat {{ {value} }}\n\
            theorem ok(): helper() = {expected} {{ refl }}\n\
            fn other() -> Nat {{ {other} }}\n");
        // The lint's diagnostic moves twice, even though its source stays
        // the same. Compare the restored location for each historical edit.
        src.push_str("fn apply(f: Nat → Nat → Nat) → Nat { f(0)(1) }\n");
        for i in 0..28 {
            src.push_str(&format!("fn spare_{i}() -> Nat {{ {i} }}\n"));
        }
        std::fs::write(root.join("client.hthr"), src).unwrap();
    };
    let mut diagnostics = std::collections::BTreeMap::new();
    for (value, other) in [(1, 2), (123, 2), (123, 333)] {
        write(value, value, other);
        let out = run_check(&root, &cache, &[], "client.hthr");
        assert!(out.status.success(), "{out:?}");
        if other == 333 {
            assert!(String::from_utf8_lossy(&out.stdout).contains("31 declarations replayed"), "{out:?}");
        }
        assert!(String::from_utf8_lossy(&out.stderr).contains("warning[lint/"), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("unused import `base`"), "{out:?}");
        diagnostics.insert((value, other), out.stderr);
    }
    assert!(std::fs::read_dir(cache.join("decl-records")).unwrap()
        .any(|entry| entry.unwrap().file_name().to_string_lossy().ends_with(".patch.hscc")));
    write(1, 123, 333);
    for store in [&cache, &root.join("cold")] {
        let out = run_check(&root, store, &[], "client.hthr");
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("error[conv/mismatch]"), "{out:?}");
    }
    // Remove the entire mutable store. Both sparse edits must still
    // replay from the original snapshot, even after undoing to the base.
    for file in std::fs::read_dir(cache.join("decl-records")).unwrap() {
        let file = file.unwrap();
        if file.file_name().to_string_lossy().starts_with("mod-") {
            std::fs::remove_file(file.path()).unwrap();
        }
    }
    for (value, other) in [(123, 2), (1, 2), (123, 333)] {
        write(value, value, other);
        let undo = run_check(&root, &cache, &[], "client.hthr");
        assert!(undo.status.success() && String::from_utf8_lossy(&undo.stdout)
            .contains("1 semantic module replayed"), "{undo:?}");
        assert_eq!(undo.stderr, diagnostics[&(value, other)]);
    }
    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn replay_cannot_substitute_a_sibling_with_the_old_body() {
    let src = "fn twin() -> Nat { 7 }\n\
               fn actual() -> Nat { 7 }\n\
               theorem verify(): actual() = 7 { refl }";
    assert_edit_refused("twin", src, &src.replace("actual() -> Nat { 7", "actual() -> Nat { 8"),
        "error[conv/mismatch]");
}

#[test]
fn replay_hints_stop_at_an_edited_forward_dependency() {
    // The first two source slices and all static resolutions still match.
    // Following the old edges cannot vouch for the changed leaf.
    let src = "theorem verify(): wrapper() = 7 { refl }\n\
               fn wrapper() -> Nat { actual() }\n\
               fn actual() -> Nat { 7 }";
    assert_edit_refused("forward-edit", src, &src.replace("{ 7 }", "{ 8 }"), "error[conv/mismatch]");
}

#[test]
fn replay_rechecks_callers_after_a_default_changes() {
    let src = "fn actual(n: Nat := 7) -> Nat { n }\n\
               theorem verify(): actual() = 7 { refl }";
    assert_edit_refused("default", src, &src.replace(":= 7", ":= 8"), "error[conv/mismatch]");
}

#[test]
fn replay_rechecks_named_arguments_after_a_parameter_rename() {
    let src = "fn actual(n: Nat) -> Nat { n }\n\
               theorem verify(): actual(n := 7) = 7 { refl }";
    assert_edit_refused("rename", src, &src.replace("n: Nat) -> Nat { n", "k: Nat) -> Nat { k"),
        "no parameter named `n`");
}

#[test]
fn replay_respects_the_order_of_scoped_instances() {
    let src = "class Show<A> { show: A -> Nat }\n\
               fn render<A>(a: A, s: Show<A> := infer) -> Nat { s.show(a) }\n\
               def alt: Show<Nat> = Show(show := fun (n: Nat) => 7);\n\
               def second: Show<Nat> = Show(show := fun (n: Nat) => 8);\n\
               use instance alt;\nuse instance second;\n\
               theorem verify(): render(2) = 8 { refl }";
    let edited = src.replace("use instance alt;\nuse instance second;",
                             "use instance second;\nuse instance alt;");
    assert_edit_refused("scoped", src, &edited, "error[conv/mismatch]");
}

#[test]
fn replay_revalidates_a_scoped_instance_target() {
    let dictionary = "def alt: Show<Nat> = Show(show := fun (n: Nat) => 7);";
    let src = format!("class Show<A> {{ show: A -> Nat }}\n{dictionary}\nuse instance alt;");
    let edited = src.replace(dictionary, "def alt: Nat = 7;");
    assert_edit_refused("invalid-instance", &src, &edited,
        "requires a declaration returning a class dictionary");
}

#[test]
fn cyclic_exact_hit_depends_on_an_imported_default() {
    // Only client is targeted, so it must be checked with peer as a whole
    // SCC. The upstream kernel binding is identical across the edit.
    let root = scratch_dir("scc-default");
    let cache = root.join("cache");
    let set_default = |n| {
        std::fs::write(root.join("base.hthr"),
            format!("fn actual(n: Nat := {n}) -> Nat {{ n }}\n")).unwrap();
    };
    set_default(7);
    std::fs::write(root.join("peer.hthr"), "import client;\nfn demo() -> Nat { 10 }\n").unwrap();
    std::fs::write(root.join("client.hthr"),
        "import base;\nimport peer;\ntheorem verify(): actual() = 7 { refl }\n").unwrap();
    for warm in [false, true] {
        let out = run_check(&root, &cache, &["--kernel-workers", "1"], "client.hthr");
        assert!(out.status.success(), "{out:?}");
        if warm {
            assert!(String::from_utf8_lossy(&out.stdout).contains("3 semantic modules replayed"),
                "expected an exact hit over the whole closure: {out:?}");
        }
    }
    set_default(8);
    let out = run_check(&root, &cache, &["--kernel-workers", "1"], "client.hthr");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("error[conv/mismatch]") && err.contains("actual(n := 8)"), "{out:?}");
    let _ = std::fs::remove_dir_all(root);
}

// Demand enough of the cyclic import to get a full ordered snapshot
// instead of just the per-module patch for a tiny dependency.
fn proof_import(root: &Path) -> String {
    // A demanded upstream register def carries a dispatch tag. The
    // original proof index must still be usable after a daemon restart.
    let mut base = String::from("import peer;\nfn f0() -> Nat { 7 }\n\
        record Seed { n: Nat }\nregister def seed: Seed = Seed(f0());\n\
        fn f1() -> Nat { seed.n }\n");
    for i in 2..10 {
        base.push_str(&format!("fn f{i}() -> Nat {{ f{}() }}\n", i - 1));
    }
    base.push_str("theorem upstream(): f9() = 7 { refl }\n");
    std::fs::write(root.join("base.hthr"), &base).unwrap();
    std::fs::write(root.join("peer.hthr"), "import base;").unwrap();
    base
}

#[test]
fn proof_edits_replay_builtin_registrations_but_cannot_hide_a_cycle() {
    let root = scratch_dir("proof-registration");
    let cache = root.join("cache");
    proof_import(&root);
    let mut src = String::from("import base;\nrecord Fact { n: Nat, proof: n = 7 }\n");
    for i in 0..22 {
        src.push_str(&format!("theorem before{i}(): f9() = 7 {{ refl }}\n"));
    }
    src.push_str("theorem good(): f9() = 7 { refl }\n\
        register def entry: Fact = Fact(f9(), good());\n\
        theorem use_entry(): f9() = 7 { entry.proof }\n");
    let check = |body: &str| {
        std::fs::write(root.join("client.hthr"), src.replace("good(): f9() = 7 { refl }",
            &format!("good(): f9() = 7 {{ {body} }}"))).unwrap();
        run_check(&root, &cache, &["--timings", "proof.tsv", "--kernel-workers", "1"], "client.hthr")
    };
    // Prime both the import closure and the ordered demand snapshot.
    for body in ["refl", "refl", "before0()", "before1()"] {
        let out = check(body);
        assert!(out.status.success(), "{out:?}");
        if body != "refl" {
            let log = std::fs::read_to_string(root.join("proof.tsv")).unwrap();
            assert_eq!(fresh_items(&log, "client"), ["good"]);
        }
    }
    // The registration depends on good. It may only replay after good
    // commits, even though its reference to the proof can be erased.
    let cycle = check("entry.proof");
    assert_eq!(cycle.status.code(), Some(1), "{cycle:?}");
    assert!(String::from_utf8_lossy(&cycle.stderr).contains("cyclic dependency"), "{cycle:?}");
    let undo = check("before0()");
    assert!(undo.status.success() && String::from_utf8_lossy(&undo.stdout)
        .contains("1 semantic module replayed"), "{undo:?}");
    let _ = std::fs::remove_dir_all(root);
}

#[cfg(unix)]
#[test]
fn resident_proof_edits_keep_the_verified_suffix_until_a_new_demand() {
    let root = scratch_dir("proof");
    let sock = root.join("d.sock");
    let cache = root.join("cache");
    let _guard = DaemonGuard { root: root.clone(), sock: sock.clone() };
    let base = proof_import(&root);
    let mut client = String::from("import base;\n");
    for i in 0..20 {
        client.push_str(&format!("theorem good{i}(): f9() = 7 {{ refl }}\n"));
    }
    client.push_str("theorem later(): f9() = 7 { good15() }\n");
    client.push_str("fn post() → Nat { f9() }\ntheorem uses_post(): post() = 7 { refl }\n");
    client.push_str("fn apply(f: Nat → Nat → Nat) → Nat { f(0)(1) }\n");
    let change = |name: &str, proof: &str, ok: bool| {
        let src = client.replace(&format!("{name}(): f9() = 7 {{ refl }}"),
            &format!("{name}(): f9() = 7 {{ {proof} }}"));
        std::fs::write(root.join("client.hthr"), src).unwrap();
        let out = run_daemon_check(&root, &sock, &cache,
            &["--format", "json", "--timings", "proof.tsv", "--kernel-workers", "1"], "client.hthr");
        assert_eq!(out.status.code(), Some(if ok { 0 } else { 1 }), "{out:?}");
        if proof.contains("missing_proof") {
            let decl = if proof.contains("inserted") { "inserted" } else { "good15" };
            let field = format!(r#""module":"client","decl":"{decl}""#);
            assert!(String::from_utf8_lossy(&out.stdout).contains(&field), "{out:?}");
        }
        std::fs::read_to_string(root.join("proof.tsv")).unwrap()
    };
    let check = |proof: &str, ok: bool| change("good15", proof, ok);
    let restart = || {
        let out = Command::new(env!("CARGO_BIN_EXE_heather"))
            .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
            .output().unwrap();
        assert!(out.status.success(), "{out:?}");
    };
    let count = |log: &str, name: &str| {
        let col = log.lines().find(|l| l.starts_with("scope\t")).unwrap()
            .split('\t').position(|s| s == name).unwrap();
        log.lines().find(|l| l.starts_with("run\t")).unwrap()
            .split('\t').nth(col).unwrap().parse::<usize>().unwrap()
    };
    check("refl", true);
    check("refl", true);
    let first = check("good0()", true);
    assert_eq!(count(&first, "decl_lookups"), 0, "{first}");
    assert_eq!(count(&first, "decl_records_decoded"), 0);
    assert_eq!(fresh_items(&first, "client"), ["good15"]);
    // Select another checkpoint, then switch back to the first theorem.
    let other = change("good12", "good1()", true);
    assert_eq!(fresh_items(&other, "client"), ["good12"]);
    assert_eq!(count(&other, "decl_lookups"), 0);
    assert_eq!(count(&check("good2()", true), "decl_lookups"), 0);
    // Open an exact original from another process, then change it.
    restart();
    let open = check("refl", true);
    assert_eq!(count(&open, "decl_proof_index_hits"), 1, "{open}");
    let opened = check("good3()", true);
    assert_eq!(count(&opened, "decl_lookups"), 0, "{opened}");
    assert_eq!(count(&opened, "decl_records_decoded"), 0);
    // A name which the original never demanded is present in the
    // index, but needs the full driver before we can use its body.
    let extra = check("upstream()", true);
    assert!(count(&extra, "decl_lookups") > 0, "{extra}");
    // The upstream declaration may itself replay from its module store.
    assert_eq!(fresh_items(&extra, "client"), ["good15"]);
    // The full bundle authenticates the optional index. A torn write or
    // a different publisher's sidecar must fall back to normal preparation.
    let index = std::fs::read_dir(cache.join("decl-records")).unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.extension().is_some_and(|ext| ext == "demand")).unwrap();
    let bytes = std::fs::read(&index).unwrap();
    let mut corrupt = bytes.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    std::fs::write(&index, corrupt).unwrap();
    restart();
    let fallback = check("good7()", true);
    assert_eq!(count(&fallback, "decl_proof_index_hits"), 0);
    assert_eq!(fresh_items(&fallback, "client"), ["good15"]);
    assert_eq!(count(&check("missing_proof", false), "decl_lookups"), 0);
    std::fs::write(&index, bytes).unwrap();
    // Finally start with just the disk snapshot and an already-edited file.
    restart();
    let disk_edit = check("good4()", true);
    assert_eq!(fresh_items(&disk_edit, "client"), ["good15"]);
    assert_eq!(count(&disk_edit, "decl_lookups"), 0, "{disk_edit}");
    assert!(count(&disk_edit, "decl_records_decoded") > 0);
    assert_eq!(count(&disk_edit, "decl_proof_index_hits"), 1);
    for body in ["good1()", "missing_proof", "\n  good10()\n"] {
        let result = check(body, body != "missing_proof");
        assert_eq!(fresh_items(&result, "client"), ["good15"]);
        assert_eq!(count(&result, "decl_records_decoded"), 0);
        assert_eq!(count(&result, "decl_lookups"), 0, "{result}");
    }
    // A different process can consume the compact snapshot under the
    // same key. No part of the daemon checkpoint is required on disk.
    let disk = run_check(&root, &cache, &[], "client.hthr");
    assert!(disk.status.success() && String::from_utf8_lossy(&disk.stdout)
        .contains("1 semantic module replayed"), "{disk:?}");
    // The multiline proof moved the warning and its suggested fix.
    let hot = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    let cold = run_check(&root, &root.join("cold-warnings"), &[], "client.hthr");
    // Only the cold closure reports the count of hidden import warnings.
    let client_diagnostics = |out: &Output| {
        assert!(out.status.success(), "{out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("warning[lint/nested-call]"), "{out:?}");
        stderr.split("\nnote: ").next().unwrap().trim_end().to_owned()
    };
    assert_eq!(client_diagnostics(&hot), client_diagnostics(&cold));
    assert_eq!(client_diagnostics(&disk), client_diagnostics(&cold));
    // A forward reference is fine. A cycle through an erased proof
    // must fail both with and without the checkpoint.
    let forward = check("good16()", true);
    // A new demand leaves the isolated checkpoint and builds a driver
    // log. The next forward edit can resume that same ordered prefix.
    assert!(count(&forward, "decl_lookups") > 0, "{forward}");
    let resumed = check("good16( )", true);
    // Only uses_post and (if the proof reference survives) later need suffix bindings.
    // good17..19 and post still depend solely on the verified prefix.
    assert!((1..=2).contains(&count(&resumed, "decl_lookups")), "{resumed}");
    assert_eq!(count(&resumed, "decl_records_decoded"), 0);
    check("later()", false);
    for store in [&cache, &root.join("cold")] {
        let out = run_check(&root, store, &[], "client.hthr");
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("cyclic dependency"), "{out:?}");
    }
    check("good2()", true);
    // Matching the outer bytes alone cannot prove the change is inside
    // one declaration. A second theorem must still be checked.
    check("good1() } theorem inserted(): f9() = 7 { missing_proof", false);
    check("good5()", true);
    // Moving to another theorem must never resume past it.
    let earlier = client.replace("good1(): f9() = 7 { refl }", "good1(): f9() = 7 { absent }");
    std::fs::write(root.join("client.hthr"), earlier).unwrap();
    let out = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("absent"), "{out:?}");
    check("good4()", true);
    // A changed dependency must invalidate the whole resident prefix.
    std::fs::write(root.join("base.hthr"), base.replace("{ 7 }", "{ 8 }")).unwrap();
    check("good3()", false);
    std::fs::write(root.join("base.hthr"), base).unwrap();
    check("good3()", true);
}

#[cfg(unix)]
#[test]
fn resident_cyclic_checks_revalidate_source_and_resolution() {
    let root = scratch_dir("hot-cycle");
    let sock = root.join("heather.sock");
    let cache = root.join("cache");
    let _guard = DaemonGuard { root: root.clone(), sock: sock.clone() };
    let check = || run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    let write = |name: &str, src: &str| std::fs::write(root.join(format!("{name}.hthr")), src).unwrap();
    let original = "import peer; fn seed() -> Nat { 7 }";
    write("base", original);
    write("peer", "import base; fn extra() -> Nat { 0 }");
    write("client", "import base; theorem ok(): seed() = 7 { refl }");
    for _ in 0..2 {
        let out = check();
        assert!(out.status.success(), "{out:?}");
    }
    let hit = check();
    assert!(hit.status.success() && String::from_utf8_lossy(&hit.stdout).contains("resident"), "{hit:?}");
    write("base", &original.replace('7', "8"));
    let out = check();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    write("base", original);
    assert!(check().status.success());
    write("client", "import base; theorem ok(): seed() = 7 { unknown_proof }");
    let out = check();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("unknown_proof"));
    write("client", "import base; theorem ok(): seed() = 7 { refl }");
    assert!(check().status.success());
    write("peer", "import absent;");
    let out = check();
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("absent"), "{out:?}");
    write("absent", "fn unused() -> Nat { 0 }");
    assert!(check().status.success());
}

#[cfg(unix)]
#[test]
fn daemon_rejects_a_stale_call_after_a_resident_hit_and_accepts_repair() {
    let root = scratch_dir("hot-edit");
    let sock = root.join("heather.sock");
    let cache = root.join("cache");
    let _guard = DaemonGuard { root: root.clone(), sock: sock.clone() };
    let check = |file| run_daemon_check(&root, &sock, &cache, &[], file);
    std::fs::write(root.join("base.hthr"), "fn seed() -> Nat { 7 }\n").unwrap();
    let write_client = |default, claimed| {
        std::fs::write(root.join("client.hthr"), format!(
            "import base;\nfn actual(n: Nat := {default}) -> Nat {{ n }}\n\
             theorem verify(): actual() = {claimed} {{ refl }}\n"
        )).unwrap();
    };
    write_client(7, 7);
    for file in ["base.hthr", "client.hthr"] {
        let out = check(file);
        assert!(out.status.success(), "{out:?}");
    }
    let hit = check("client.hthr");
    assert!(hit.status.success() && String::from_utf8_lossy(&hit.stdout).contains("resident"),
        "expected a daemon hit: {hit:?}");
    write_client(8, 7);
    let out = check("client.hthr");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("error[conv/mismatch]"), "{out:?}");
    write_client(8, 8);
    let repaired = check("client.hthr");
    assert!(repaired.status.success(), "{repaired:?}");
}

/// The same graph under a fresh store, incremental CLI checks, and a single
/// resident daemon. Change only the export edges. Both origins stay in the
/// kernel environment in the same order. A client edit also exercises the
/// previous-record fallback when the exact bundle misses.
#[cfg(unix)]
#[test]
fn facade_edits_agree_with_cold_checks() {
    for topology in [
        "direct", "upstream-cycle", "client-cycle", "facade-cycle", "shadowed-path", "internal-path",
    ] {
        let root = scratch_dir("facade");
        let sock = root.join("d.sock");
        let _guard = DaemonGuard { root: root.clone(), sock: sock.clone() };
        let write = |name: &str, src: &str| std::fs::write(root.join(format!("{name}.hthr")), src).unwrap();
        let import_peer = "import peer;\n";
        let edge = |where_| if topology == where_ { import_peer } else { "" };
        let internal = topology == "internal-path";
        let back = if internal { "import client;\n" } else { "" };
        write("base", &format!("{back}{}fn val() -> Nat {{ 7 }}\n", edge("upstream-cycle")));
        write("other", &format!("{back}fn val() -> Nat {{ 8 }}\n"));
        if matches!(topology, "upstream-cycle" | "client-cycle") {
            let back = if topology == "client-cycle" { "client" } else { "base" };
            write("peer", &format!("import {back};\nfn marker() -> Nat {{ 0 }}\n"));
        }
        let good = "import other;\nexport import base;\n";
        // Here the alias is inside the client's SCC, but its definition
        // comes from a module already committed before this demand pass.
        let mixed = matches!(topology, "facade-cycle" | "shadowed-path");
        let write_facade = |src: &str| {
            let back = if mixed { "import client;\n" } else { "" };
            write("facade", &format!("{back}{src}"));
        };
        write_facade(good);
        // Keep base::val live independently of the alias. The qualified
        // call can become invalid even when both its binding and the bare
        // name resolution are unchanged.
        let (local, call) = if internal {
            ("import base as b;\nfn val() -> Nat { 9 }\nfn keeper() -> Nat { b::val() }\n", "facade::val")
        } else if topology == "shadowed-path" {
            ("fn val() -> Nat { 9 }\n", "facade::val")
        } else {
            ("", "val")
        };
        let client = |extra: &str| write("client", &format!(
            "{}import facade;\n{local}theorem verify(): {call}() = 7 {{ refl }}\n{extra}", edge("client-cycle")));
        client("");
        let check = |daemon: bool, file| {
            if daemon {
                run_daemon_check(&root, &sock, &root.join("daemon"), &["--kernel-workers", "1"], file)
            } else {
                run_check(&root, &root.join("warm"), &["--kernel-workers", "1"], file)
            }
        };
        for daemon in [false, true] {
            let warmup: &[&str] = if internal {
                &["client.hthr", "client.hthr"]
            } else if mixed {
                &["base.hthr", "other.hthr", "client.hthr", "client.hthr"]
            } else {
                &["facade.hthr", "client.hthr", "client.hthr"]
            };
            for &file in warmup {
                let out = check(daemon, file);
                assert!(out.status.success(), "{topology} daemon={daemon} {file}: {out:?}");
            }
        }
        for (step, (facade, reason)) in [
            ("import other;\nimport base;\n", "resolve/unbound"),
            ("export import other;\nimport base;\n", "conv/mismatch"),
            ("export import other;\nexport import base;\n", "resolve/unbound"),
        ].into_iter().enumerate() {
            write_facade(facade);
            let error = format!("error[{reason}]");
            for (edit, extra) in ["", "fn extra() -> Nat { 3 }\n"].into_iter().enumerate() {
                client(extra);
                let store = root.join(format!("cold-{step}-{edit}"));
                let cold = run_check(&root, &store, &["--kernel-workers", "1"], "client.hthr");
                assert!(cold.status.code() == Some(1) && String::from_utf8_lossy(&cold.stderr).contains(&error),
                    "{topology} {facade:?} extra={extra:?} cold: {cold:?}");
                for daemon in [false, true] {
                    let out = check(daemon, "client.hthr");
                    assert!(out.status.code() == cold.status.code() && String::from_utf8_lossy(&out.stderr).contains(&error),
                        "{topology} {facade:?} extra={extra:?} daemon={daemon} expected {error}, got {out:?}");
                }
            }
            write_facade(good);
            client("");
            for daemon in [false, true] {
                let out = check(daemon, "client.hthr");
                assert!(out.status.success(), "{topology} repair daemon={daemon}: {out:?}");
            }
        }
    }
}

#[test]
fn cached_check_recovers_independent_errors_below_an_import_cycle() {
    let dir = scratch_dir("cycle-diagnostics");
    let cache = dir.join("images");
    std::fs::write(dir.join("leftdep.hthr"), "import rightdep; fn leftname() -> Nat { 1 }").unwrap();
    std::fs::write(dir.join("rightdep.hthr"), "import leftdep; fn rightname() -> Nat { 2 }").unwrap();
    let file = dir.join("client.hthr");
    for flags in [&["-L", ".", "--deny-axioms"][..], &["-L", "."]] {
        std::fs::write(&file, "import leftdep; fn first() -> Nat { missing_one() }\nfn second() -> Nat { missing_two() }").unwrap();
        let output = run_check(&dir, &cache, flags, "client.hthr");
        let errors = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{errors}");
        for name in ["missing_one", "missing_two"] {
            assert!(errors.contains(&format!("unbound name `{name}`")), "{errors}");
        }
        std::fs::write(&file, "import leftdep; fn first() -> Nat { leftname() }").unwrap();
        let fixed = run_check(&dir, &cache, flags, "client.hthr");
        assert!(fixed.status.success(), "{}", String::from_utf8_lossy(&fixed.stderr));
    }
    std::fs::remove_dir_all(dir).unwrap();
}
