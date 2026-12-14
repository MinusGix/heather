//! End-to-end CLI tests for lazy ordinary umbrella replay
//! (`issues/lazy-closure-module-loading.md`,
//! `docs/language/package-order-independence-design.md` §8).

use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NONCE: AtomicU64 = AtomicU64::new(0);

fn scratch_dir(tag: &str) -> std::path::PathBuf {
    let n = NONCE.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "heather-lazy-umbrella-{tag}-{}-{n}-{nanos}",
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

fn leaf_a(body: &str) -> String {
    format!(
        "inductive TagA {{ MkA(Nat) }}\n\
         fn get_a(x: TagA) -> Nat {{ match x {{ MkA(n) => {body} }} }}\n\
         fn unused_a1() -> Nat {{ 11 }}\n\
         fn unused_a2() -> Nat {{ 12 }}\n\
         theorem unused_thm_a(): unused_a1() = 11 {{ refl }}\n"
    )
}

const LEAF_B: &str = "\
inductive TagB { MkB(Nat) }
fn get_b(x: TagB) -> Nat { match x { MkB(n) => n } }
fn unused_b1() -> Nat { 21 }
theorem unused_thm_b(): unused_b1() = 21 { refl }
";

const LEAF_C: &str = "\
inductive TagC { MkC(Nat) }
fn get_c(x: TagC) -> Nat { match x { MkC(n) => n } }
fn unused_c1() -> Nat { 31 }
theorem unused_thm_c(): get_c(MkC(3)) = 3 { refl }
";

const LEAF_D: &str = "\
inductive TagD { MkD(Nat) }
fn get_d(x: TagD) -> Nat { match x { MkD(n) => n } }
fn unused_d1() -> Nat { 41 }
theorem unused_thm_d(): get_d(MkD(4)) = 4 { refl }
";

const UMBRELLA: &str = "\
export import leaf_a;
export import leaf_b;
export import leaf_c;
export import leaf_d;
";

#[test]
fn edited_umbrella_client_replays_only_demanded_declarations_and_invalidates_cleanly() {
    let root = scratch_dir("flow");
    let cache = root.join("cache");

    std::fs::write(root.join("leaf_a.hthr"), leaf_a("n")).unwrap();
    std::fs::write(root.join("leaf_b.hthr"), LEAF_B).unwrap();
    std::fs::write(root.join("leaf_c.hthr"), LEAF_C).unwrap();
    std::fs::write(root.join("leaf_d.hthr"), LEAF_D).unwrap();
    std::fs::write(root.join("umbrella.hthr"), UMBRELLA).unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 5 { refl }\n",
    )
    .unwrap();

    // 1. Cold check builds and verifies every module in the umbrella closure.
    let cold = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        cold.status.code(),
        Some(0),
        "cold stderr: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_out = String::from_utf8_lossy(&cold.stdout);
    assert!(cold_out.contains("client.hthr: ok (cache)"), "{cold_out}");

    // 2. Warm check with no edits stays on the fast `.hmi` hit path.
    let warm = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        warm.status.code(),
        Some(0),
        "warm stderr: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("0 declarations kernel-checked")
            && warm_out.contains("6 semantic modules replayed"),
        "expected warm `.hmi` hit across all 6 modules, got: {warm_out}"
    );

    // 3. First edit of `client.hthr`: lazy ordinary umbrella replay activates.
    //    Unused leaves (`leaf_b`, `leaf_c`, `leaf_d`) and unused items in
    //    `leaf_a` must never be elaborated or replayed into Ψ.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 5 { refl }\n\
         theorem use_two(): get_a(MkA(7)) = 7 { refl }\n",
    )
    .unwrap();
    let timings1 = root.join("edit1.tsv");
    let edit1 = run_check(
        &root,
        &cache,
        &["--timings", timings1.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(
        edit1.status.code(),
        Some(0),
        "edit1 stderr: {}",
        String::from_utf8_lossy(&edit1.stderr)
    );
    let edit1_out = String::from_utf8_lossy(&edit1.stdout);
    assert!(
        edit1_out.contains("0 semantic modules replayed")
            && edit1_out.contains("1 declaration kernel-checked"),
        "expected lazy umbrella check to avoid full umbrella replay and kernel-check only the new theorem, got: {edit1_out}"
    );
    let tsv1 = std::fs::read_to_string(&timings1).unwrap();
    assert!(tsv1.contains("leaf_a\tget_a"), "demanded `get_a` expected in timings:\n{tsv1}");
    assert!(!tsv1.contains("leaf_b\t"), "unused `leaf_b` must not enter elaboration:\n{tsv1}");
    assert!(!tsv1.contains("leaf_c\t"), "unused `leaf_c` must not enter elaboration:\n{tsv1}");
    assert!(!tsv1.contains("leaf_d\t"), "unused `leaf_d` must not enter elaboration:\n{tsv1}");
    assert!(
        !tsv1.contains("unused_a1") && !tsv1.contains("unused_thm_a"),
        "unused items in `leaf_a` must not enter elaboration:\n{tsv1}"
    );

    // 4. Second edit of `client.hthr`: `TagA`, `get_a`, and the two unchanged
    //    theorems in `client` replay directly from `DeclRecordCache`; only the
    //    1 new theorem elaborates and faces the kernel.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 5 { refl }\n\
         theorem use_two(): get_a(MkA(7)) = 7 { refl }\n\
         theorem use_three(): get_a(MkA(9)) = 9 { refl }\n",
    )
    .unwrap();
    let timings2 = root.join("edit2.tsv");
    let edit2 = run_check(
        &root,
        &cache,
        &["--timings", timings2.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(
        edit2.status.code(),
        Some(0),
        "edit2 stderr: {}",
        String::from_utf8_lossy(&edit2.stderr)
    );
    let edit2_out = String::from_utf8_lossy(&edit2.stdout);
    assert!(
        edit2_out.contains("1 declaration kernel-checked")
            && edit2_out.contains("0 semantic modules replayed")
            && edit2_out.contains("4 declarations replayed after an edit"),
        "expected `TagA`, `get_a`, `use_one`, `use_two` (4 items) to replay from DeclRecordCache and only `use_three` to elaborate, got: {edit2_out}"
    );
    let tsv2 = std::fs::read_to_string(&timings2).unwrap();
    assert!(tsv2.contains("client\tuse_three"), "new theorem expected in timings:\n{tsv2}");
    assert!(!tsv2.contains("leaf_b\t"), "unused `leaf_b` must not appear:\n{tsv2}");
    assert!(!tsv2.contains("leaf_c\t"), "unused `leaf_c` must not appear:\n{tsv2}");
    assert!(!tsv2.contains("leaf_d\t"), "unused `leaf_d` must not appear:\n{tsv2}");

    // 5. Unchanged re-check after lazy edit hits the exact demand bundle with
    //    zero elaboration and zero kernel checks.
    let exact = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        exact.status.code(),
        Some(0),
        "exact stderr: {}",
        String::from_utf8_lossy(&exact.stderr)
    );
    let exact_out = String::from_utf8_lossy(&exact.stdout);
    assert!(
        exact_out.contains("0 declarations kernel-checked")
            && exact_out.contains("1 semantic module replayed"),
        "expected exact demand bundle hit, got: {exact_out}"
    );

    // 6. Client error is reported cleanly without corrupting cached DeclRecords.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 5 { refl }\n\
         theorem broken(): get_a(MkA(5)) = 99 { refl }\n",
    )
    .unwrap();
    let bad_client = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        bad_client.status.code(),
        Some(1),
        "expected error exit code for broken client, stdout: {}",
        String::from_utf8_lossy(&bad_client.stdout)
    );
    let bad_err = String::from_utf8_lossy(&bad_client.stderr);
    assert!(
        bad_err.contains("client.hthr"),
        "expected diagnostic pointing at client.hthr, got:\n{bad_err}"
    );

    // 7. Editing the demanded leaf declaration (`leaf_a::get_a`) invalidates
    //    the upstream `.hmi` and `DeclRecord` cleanly.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 5 { refl }\n",
    )
    .unwrap();
    std::fs::write(root.join("leaf_a.hthr"), leaf_a("Succ(n)")).unwrap();
    let stale_client = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        stale_client.status.code(),
        Some(1),
        "editing `leaf_a::get_a` must invalidate `client::use_one`, stdout: {}",
        String::from_utf8_lossy(&stale_client.stdout)
    );

    // Update client to match the new `get_a`, then edit client again to prove
    // lazy replay now uses the updated `leaf_a::get_a` record.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 6 { refl }\n",
    )
    .unwrap();
    let fixed = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        fixed.status.code(),
        Some(0),
        "fixed stderr: {}",
        String::from_utf8_lossy(&fixed.stderr)
    );

    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 6 { refl }\n\
         theorem use_two(): get_a(MkA(8)) = 9 { refl }\n",
    )
    .unwrap();
    let post_inval = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        post_inval.status.code(),
        Some(0),
        "post_inval stderr: {}",
        String::from_utf8_lossy(&post_inval.stderr)
    );
    let post_inval_out = String::from_utf8_lossy(&post_inval.stdout);
    assert!(
        post_inval_out.contains("0 semantic modules replayed")
            && post_inval_out.contains("1 declaration kernel-checked"),
        "expected lazy umbrella check after leaf invalidation, got: {post_inval_out}"
    );

    // 8. Editing an UNUSED leaf (`leaf_b`) to introduce an error MUST NOT be
    //    skipped: its `.hmi` header misses, forcing full verification of `leaf_b`.
    std::fs::write(
        root.join("leaf_b.hthr"),
        "inductive TagB { MkB(Nat) }\n\
         fn get_b(x: TagB) -> Nat { match x { MkB(n) => n } }\n\
         theorem broken_unused(): 1 = 2 { refl }\n",
    )
    .unwrap();
    let bad_leaf = run_check(&root, &cache, &[], "client.hthr");
    assert_eq!(
        bad_leaf.status.code(),
        Some(1),
        "error in unused leaf_b must be caught when leaf_b changes, stdout: {}",
        String::from_utf8_lossy(&bad_leaf.stdout)
    );
    let bad_leaf_err = String::from_utf8_lossy(&bad_leaf.stderr);
    assert!(
        bad_leaf_err.contains("leaf_b.hthr"),
        "expected error attributed to leaf_b.hthr, got:\n{bad_leaf_err}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn second_client_reuses_per_module_decl_records_from_large_umbrella() {
    let root = scratch_dir("multi-client");
    let cache = root.join("cache");

    // 10 leaf modules (~70 declarations total) behind one umbrella.
    let mut umb_src = String::new();
    for k in 0..10 {
        let src = format!(
            "inductive Tag{k} {{ Mk{k}(Nat) }}\n\
             fn get_{k}(x: Tag{k}) -> Nat {{ match x {{ Mk{k}(n) => n }} }}\n\
             fn pad_{k}_a() -> Nat {{ {k} }}\n\
             fn pad_{k}_b() -> Nat {{ {} }}\n\
             fn pad_{k}_c() -> Nat {{ {} }}\n\
             theorem pad_{k}_thm1(): pad_{k}_a() = {k} {{ refl }}\n\
             theorem pad_{k}_thm2(): pad_{k}_b() = {} {{ refl }}\n",
            k + 10,
            k + 20,
            k + 10
        );
        std::fs::write(root.join(format!("mod_{k}.hthr")), src).unwrap();
        umb_src.push_str(&format!("export import mod_{k};\n"));
    }
    std::fs::write(root.join("big_umbrella.hthr"), &umb_src).unwrap();

    // Pre-verify the umbrella itself (all 11 modules cached as `.hmi`).
    let pre = run_check(&root, &cache, &[], "big_umbrella.hthr");
    assert_eq!(
        pre.status.code(),
        Some(0),
        "umbrella stderr: {}",
        String::from_utf8_lossy(&pre.stderr)
    );

    // Client 1 uses ONLY `mod_0::get_0` out of the 10-module, 70-decl umbrella.
    std::fs::write(
        root.join("client1.hthr"),
        "import big_umbrella;\ntheorem c1(): get_0(Mk0(42)) = 42 { refl }\n",
    )
    .unwrap();
    let c1 = run_check(&root, &cache, &[], "client1.hthr");
    assert_eq!(
        c1.status.code(),
        Some(0),
        "c1 stderr: {}",
        String::from_utf8_lossy(&c1.stderr)
    );
    let c1_out = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1_out.contains("0 semantic modules replayed")
            && c1_out.contains("1 declaration kernel-checked"),
        "expected lazy umbrella check for client1, got: {c1_out}"
    );

    // Brand-new Client 2 imports `big_umbrella` and also uses `mod_0::get_0`:
    // its VERY FIRST check immediately replays `Tag0` and `get_0` from the
    // per-module `DeclRecord` cache without touching `mod_1..mod_9`!
    std::fs::write(
        root.join("client2.hthr"),
        "import big_umbrella;\ntheorem c2(): get_0(Mk0(7)) = 7 { refl }\n",
    )
    .unwrap();
    let timings = root.join("client2.tsv");
    let c2 = run_check(
        &root,
        &cache,
        &["--timings", timings.to_str().unwrap()],
        "client2.hthr",
    );
    assert_eq!(
        c2.status.code(),
        Some(0),
        "c2 stderr: {}",
        String::from_utf8_lossy(&c2.stderr)
    );
    let c2_out = String::from_utf8_lossy(&c2.stdout);
    assert!(
        c2_out.contains("1 declaration kernel-checked")
            && c2_out.contains("0 semantic modules replayed")
            && c2_out.contains("2 declarations replayed after an edit"),
        "expected client2's first run to replay `Tag0` + `get_0` from DeclRecordCache, got: {c2_out}"
    );
    let tsv = std::fs::read_to_string(&timings).unwrap();
    for k in 1..10 {
        assert!(
            !tsv.contains(&format!("mod_{k}\t")),
            "unused `mod_{k}` must not enter client2 elaboration:\n{tsv}"
        );
    }

    let _ = std::fs::remove_dir_all(&root);
}

#[cfg(unix)]
struct DaemonGuard {
    root: std::path::PathBuf,
    sock: std::path::PathBuf,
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

#[cfg(unix)]
#[test]
fn daemon_edited_umbrella_client_replays_only_demanded_declarations_and_handles_upstream_edits() {
    let root = scratch_dir("daemon-flow");
    let sock = root.join("heather.sock");
    let cache = root.join("cache");
    let _guard = DaemonGuard {
        root: root.clone(),
        sock: sock.clone(),
    };

    std::fs::write(root.join("leaf_a.hthr"), leaf_a("n")).unwrap();
    std::fs::write(root.join("leaf_b.hthr"), LEAF_B).unwrap();
    std::fs::write(root.join("leaf_c.hthr"), LEAF_C).unwrap();
    std::fs::write(root.join("leaf_d.hthr"), LEAF_D).unwrap();
    std::fs::write(root.join("umbrella.hthr"), UMBRELLA).unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 5 { refl }\n",
    )
    .unwrap();

    // 1. Cold check through daemon populates `.hmi`s and resident `HotCache`.
    let cold = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        cold.status.code(),
        Some(0),
        "cold stderr: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_out = String::from_utf8_lossy(&cold.stdout);
    assert!(cold_out.contains("client.hthr: ok (cache)"), "{cold_out}");

    // 2. Warm unchanged check stays on the zero-elaborator resident fast path.
    let warm = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        warm.status.code(),
        Some(0),
        "warm stderr: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("6 semantic modules replayed") && warm_out.contains("resident"),
        "expected resident fast hit across all 6 modules, got: {warm_out}"
    );

    // 3. First edit of `client.hthr`: daemon engages lazy ordinary umbrella
    //    replay, leaving unused leaves and unused items in `leaf_a` untouched.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 5 { refl }\n\
         theorem use_two(): get_a(MkA(7)) = 7 { refl }\n",
    )
    .unwrap();
    let timings1 = root.join("daemon_edit1.tsv");
    let edit1 = run_daemon_check(
        &root,
        &sock,
        &cache,
        &["--timings", timings1.to_str().unwrap()],
        "client.hthr",
    );
    assert_eq!(
        edit1.status.code(),
        Some(0),
        "edit1 stderr: {}",
        String::from_utf8_lossy(&edit1.stderr)
    );
    let edit1_out = String::from_utf8_lossy(&edit1.stdout);
    assert!(
        edit1_out.contains("0 semantic modules replayed")
            && edit1_out.contains("1 declaration kernel-checked"),
        "expected daemon lazy umbrella replay on edit1, got: {edit1_out}"
    );
    let tsv1 = std::fs::read_to_string(&timings1).unwrap();
    assert!(tsv1.contains("leaf_a\tget_a"), "demanded `get_a` expected in timings:\n{tsv1}");
    assert!(!tsv1.contains("leaf_b\t"), "unused `leaf_b` must not enter elaboration:\n{tsv1}");
    assert!(!tsv1.contains("leaf_c\t"), "unused `leaf_c` must not enter elaboration:\n{tsv1}");
    assert!(!tsv1.contains("leaf_d\t"), "unused `leaf_d` must not enter elaboration:\n{tsv1}");
    assert!(
        !tsv1.contains("unused_a1") && !tsv1.contains("unused_thm_a"),
        "unused items in `leaf_a` must not enter elaboration:\n{tsv1}"
    );

    // 4. Second edit of `client.hthr`: `TagA`, `get_a`, `use_one`, `use_two`
    //    replay directly from `DeclRecordCache`; only `use_three` elaborates.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 5 { refl }\n\
         theorem use_two(): get_a(MkA(7)) = 7 { refl }\n\
         theorem use_three(): get_a(MkA(9)) = 9 { refl }\n",
    )
    .unwrap();
    let edit2 = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        edit2.status.code(),
        Some(0),
        "edit2 stderr: {}",
        String::from_utf8_lossy(&edit2.stderr)
    );
    let edit2_out = String::from_utf8_lossy(&edit2.stdout);
    assert!(
        edit2_out.contains("1 declaration kernel-checked")
            && edit2_out.contains("0 semantic modules replayed")
            && edit2_out.contains("4 declarations replayed after an edit"),
        "expected daemon to replay 4 declarations from DeclRecordCache on edit2, got: {edit2_out}"
    );

    // 5. Unchanged re-check hits exact demand bundle with zero kernel checks.
    let exact = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        exact.status.code(),
        Some(0),
        "exact stderr: {}",
        String::from_utf8_lossy(&exact.stderr)
    );
    let exact_out = String::from_utf8_lossy(&exact.stdout);
    assert!(
        exact_out.contains("0 declarations kernel-checked")
            && exact_out.contains("1 semantic module replayed"),
        "expected daemon exact demand bundle hit, got: {exact_out}"
    );

    // 6. Editing the demanded upstream leaf invalidates cleanly.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 5 { refl }\n",
    )
    .unwrap();
    std::fs::write(root.join("leaf_a.hthr"), leaf_a("Succ(n)")).unwrap();
    let stale = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        stale.status.code(),
        Some(1),
        "editing leaf_a must invalidate client in daemon, stdout: {}",
        String::from_utf8_lossy(&stale.stdout)
    );

    // Fix client to match updated `leaf_a`, then edit client again to verify
    // daemon lazy umbrella replay picks up the updated `leaf_a`.
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 6 { refl }\n",
    )
    .unwrap();
    let fixed = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        fixed.status.code(),
        Some(0),
        "fixed stderr: {}",
        String::from_utf8_lossy(&fixed.stderr)
    );
    std::fs::write(
        root.join("client.hthr"),
        "import umbrella;\n\
         theorem use_one(): get_a(MkA(5)) = 6 { refl }\n\
         theorem use_two(): get_a(MkA(8)) = 9 { refl }\n",
    )
    .unwrap();
    let post = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        post.status.code(),
        Some(0),
        "post stderr: {}",
        String::from_utf8_lossy(&post.stderr)
    );
    let post_out = String::from_utf8_lossy(&post.stdout);
    assert!(
        post_out.contains("0 semantic modules replayed")
            && post_out.contains("1 declaration kernel-checked"),
        "expected daemon lazy umbrella check after upstream fix, got: {post_out}"
    );

    // 7. Editing an unused leaf (`leaf_b`) with an error must still be caught.
    std::fs::write(
        root.join("leaf_b.hthr"),
        "inductive TagB { MkB(Nat) }\n\
         fn get_b(x: TagB) -> Nat { match x { MkB(n) => n } }\n\
         theorem broken_unused(): 1 = 2 { refl }\n",
    )
    .unwrap();
    let bad_leaf = run_daemon_check(&root, &sock, &cache, &[], "client.hthr");
    assert_eq!(
        bad_leaf.status.code(),
        Some(1),
        "error in unused leaf_b must be caught in daemon, stdout: {}",
        String::from_utf8_lossy(&bad_leaf.stdout)
    );
    let bad_err = String::from_utf8_lossy(&bad_leaf.stderr);
    assert!(
        bad_err.contains("leaf_b.hthr"),
        "expected error attributed to leaf_b.hthr, got:\n{bad_err}"
    );
}
