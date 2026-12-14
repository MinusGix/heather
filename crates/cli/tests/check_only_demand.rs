//! End-to-end CLI tests for `heather check --only <decl> <file>` demand-cone
//! checking (`Elaborator::elab_items_on_demand` + `DeclRecordCache`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NONCE: AtomicU64 = AtomicU64::new(0);

fn scratch_dir(tag: &str) -> PathBuf {
    let n = NONCE.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "heather-check-only-demand-{tag}-{}-{n}-{nanos}",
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

fn big_file_source() -> String {
    let mut src = String::new();
    for k in 0..12 {
        src.push_str(&format!(
            "fn unrelated_{k}(n: Nat) -> Nat {{ match n {{ Zero => {k}, Succ(m) => Succ(unrelated_{k}(m)) }} }}\n\
             theorem unrelated_thm_{k}(): unrelated_{k}(2) = {} {{ refl }}\n",
            k + 2
        ));
    }
    src.push_str(
        "fn helper(n: Nat) -> Nat { Succ(n) }\n\
         fn Nat::scale(self n: Nat) -> Nat { match n { Zero => Zero, Succ(m) => Succ(Succ(m.scale())) } }\n\
         theorem Nat::target_thm(): Nat::scale(helper(3)) = 8 { refl }\n",
    );
    for k in 12..22 {
        src.push_str(&format!(
            "fn trailing_{k}() -> Nat {{ {k} }}\n\
             theorem trailing_thm_{k}(): trailing_{k}() = {k} {{ refl }}\n"
        ));
    }
    src
}

fn find_verdict_json(stdout: &str) -> serde_json::Value {
    let line = stdout
        .lines()
        .find(|l| l.contains("\"event\":\"verdict\""))
        .unwrap_or_else(|| panic!("no verdict event in stdout:\n{stdout}"));
    serde_json::from_str(line).expect("parse verdict json")
}

#[test]
fn check_only_materializes_only_demand_cone_and_replays_deps_warm() {
    let root = scratch_dir("process");
    let cache = root.join("cache");
    std::fs::write(root.join("big.hthr"), big_file_source()).unwrap();

    // 1. Populate `.hmi` and verdict store with a full cached check.
    let full = run_check(&root, &cache, &[], "big.hthr");
    assert_eq!(
        full.status.code(),
        Some(0),
        "full stderr: {}",
        String::from_utf8_lossy(&full.stderr)
    );
    // Run once more so whole-replay verdict is recorded, then capture baseline.
    assert_eq!(run_check(&root, &cache, &[], "big.hthr").status.code(), Some(0));
    let baseline = String::from_utf8_lossy(&run_check(&root, &cache, &[], "big.hthr").stdout)
        .into_owned();

    // 2. First `--only Nat::target_thm` (cold DeclRecordCache):
    //    only `helper`, `Nat::scale`, and `Nat::target_thm` enter elaboration;
    //    all 44 unrelated/trailing declarations are never materialized!
    let cold_tsv = root.join("cold_only.tsv");
    let cold_only = run_check(
        &root,
        &cache,
        &[
            "--only",
            "Nat::target_thm",
            "--timings",
            cold_tsv.to_str().unwrap(),
            "--format",
            "json",
        ],
        "big.hthr",
    );
    assert_eq!(
        cold_only.status.code(),
        Some(0),
        "cold --only stderr: {}",
        String::from_utf8_lossy(&cold_only.stderr)
    );
    let cold_v = find_verdict_json(&String::from_utf8_lossy(&cold_only.stdout));
    assert_eq!(cold_v["status"], "ok");
    assert_eq!(cold_v["only"], true);
    assert_eq!(cold_v["forced_items"], 1);
    assert_eq!(cold_v["replayed_items"], 0);
    assert!(
        cold_v["cache"]["kernel_checked"].as_u64().unwrap_or(0) >= 1,
        "forced --only target must face the kernel, got: {cold_v}"
    );
    assert_eq!(cold_v["decls"][0]["name"], "big::Nat::target_thm");
    assert_eq!(cold_v["decls"][0]["status"], "ok");

    let tsv1 = std::fs::read_to_string(&cold_tsv).unwrap();
    assert!(tsv1.contains("big\tNat::target_thm"), "target expected in timings:\n{tsv1}");
    assert!(tsv1.contains("big\thelper"), "transitive dep `helper` expected in timings:\n{tsv1}");
    assert!(tsv1.contains("big\tNat::scale"), "transitive dep `Nat::scale` expected in timings:\n{tsv1}");
    for k in 0..12 {
        assert!(
            !tsv1.contains(&format!("unrelated_{k}")) && !tsv1.contains(&format!("unrelated_thm_{k}")),
            "unrelated declaration {k} must not enter demand-cone elaboration:\n{tsv1}"
        );
    }
    for k in 12..22 {
        assert!(
            !tsv1.contains(&format!("trailing_{k}")) && !tsv1.contains(&format!("trailing_thm_{k}")),
            "trailing declaration {k} must not enter demand-cone elaboration:\n{tsv1}"
        );
    }

    // 3. Second `--only Nat::target_thm` (warm DeclRecordCache):
    //    `helper` and `Nat::scale` replay from DeclRecordCache while
    //    `Nat::target_thm` STILL elaborates fresh and faces the kernel (`kernel_checked >= 1`).
    let warm_tsv = root.join("warm_only.tsv");
    let warm_only = run_check(
        &root,
        &cache,
        &[
            "--only",
            "big::Nat::target_thm",
            "--timings",
            warm_tsv.to_str().unwrap(),
            "--format",
            "json",
        ],
        "big.hthr",
    );
    assert_eq!(
        warm_only.status.code(),
        Some(0),
        "warm --only stderr: {}",
        String::from_utf8_lossy(&warm_only.stderr)
    );
    let warm_v = find_verdict_json(&String::from_utf8_lossy(&warm_only.stdout));
    assert_eq!(warm_v["status"], "ok");
    assert_eq!(warm_v["only"], true);
    assert_eq!(warm_v["forced_items"], 1);
    assert_eq!(
        warm_v["replayed_items"], 2,
        "expected `helper` + `Nat::scale` to replay from DeclRecordCache, got: {warm_v}"
    );
    assert!(
        warm_v["cache"]["kernel_checked"].as_u64().unwrap_or(0) >= 1,
        "warm --only target must NEVER be cached as 0 kernel checks, got: {warm_v}"
    );
    let tsv2 = std::fs::read_to_string(&warm_tsv).unwrap();
    assert!(tsv2.contains("big\tNat::target_thm"), "target expected in warm timings:\n{tsv2}");
    assert!(!tsv2.contains("big\thelper"), "`helper` should replay without elaborating:\n{tsv2}");
    assert!(!tsv2.contains("big\tNat::scale"), "`Nat::scale` should replay without elaborating:\n{tsv2}");
    assert!(!tsv2.contains("unrelated_0"), "unrelated decls must stay absent:\n{tsv2}");

    // 4. Human output preserves the reserved `(only)` wording and leaves the
    //    verdict store unchanged.
    let human = run_check(&root, &cache, &["--only", "Nat::target_thm"], "big.hthr");
    assert_eq!(human.status.code(), Some(0));
    let human_out = String::from_utf8_lossy(&human.stdout);
    assert!(
        human_out.contains("big.hthr: ok (only) — 1 declaration elaborated for --only, 2 replayed"),
        "{human_out}"
    );
    let after = String::from_utf8_lossy(&run_check(&root, &cache, &[], "big.hthr").stdout)
        .into_owned();
    assert_eq!(after, baseline, "verdict store must remain untouched after --only");

    // 5. Editing an unrelated declaration to introduce an error invalidates
    //    `big.hthr`'s `.hmi`, falling back to `SemanticSession` so the error
    //    is reported while still judging `Nat::target_thm` as `ok`
    //    (`docs/infrastructure/check-only-design.md` §3).
    let mut edited = big_file_source();
    edited.push_str("\ntheorem broken_sibling(): 1 = 2 { refl }\n");
    std::fs::write(root.join("big.hthr"), edited).unwrap();
    let broken = run_check(
        &root,
        &cache,
        &["--only", "Nat::target_thm", "--format", "json"],
        "big.hthr",
    );
    assert_eq!(broken.status.code(), Some(1));
    let broken_v = find_verdict_json(&String::from_utf8_lossy(&broken.stdout));
    assert_eq!(broken_v["status"], "failed");
    assert_eq!(broken_v["decls"][0]["name"], "big::Nat::target_thm");
    assert_eq!(broken_v["decls"][0]["status"], "ok");

    let _ = std::fs::remove_dir_all(&root);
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
#[test]
fn daemon_check_only_demand_cone_replays_deps_and_forces_kernel() {
    let root = scratch_dir("daemon");
    let sock = root.join("heather.sock");
    let cache = root.join("cache");
    let _guard = DaemonGuard {
        root: root.clone(),
        sock: sock.clone(),
    };
    std::fs::write(root.join("big.hthr"), big_file_source()).unwrap();

    let run_daemon = |extra: &[&str]| -> Output {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
        cmd.current_dir(&root).args([
            "check",
            "--daemon",
            "--socket",
            sock.to_str().unwrap(),
            "--cache",
            "--cache-dir",
            cache.to_str().unwrap(),
        ]);
        cmd.args(extra).arg("big.hthr");
        cmd.output().expect("run heather check --daemon")
    };

    let full = run_daemon(&[]);
    assert_eq!(full.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&full.stderr));

    // Cold daemon `--only`: builds DeclRecords for demanded deps and checks target.
    let cold = run_daemon(&["--only", "Nat::target_thm", "--format", "json"]);
    assert_eq!(cold.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&cold.stderr));
    let cold_v = find_verdict_json(&String::from_utf8_lossy(&cold.stdout));
    assert_eq!(cold_v["served_by"], "daemon");
    assert_eq!(cold_v["only"], true);
    assert_eq!(cold_v["forced_items"], 1);
    assert!(cold_v["cache"]["kernel_checked"].as_u64().unwrap_or(0) >= 1, "{cold_v}");

    // Warm daemon `--only`: replays `helper` + `Nat::scale` and still kernel-checks target.
    let warm = run_daemon(&["--only", "Nat::target_thm", "--format", "json"]);
    assert_eq!(warm.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&warm.stderr));
    let warm_v = find_verdict_json(&String::from_utf8_lossy(&warm.stdout));
    assert_eq!(warm_v["served_by"], "daemon");
    assert_eq!(warm_v["only"], true);
    assert_eq!(warm_v["forced_items"], 1);
    assert_eq!(warm_v["replayed_items"], 2, "{warm_v}");
    assert!(warm_v["cache"]["kernel_checked"].as_u64().unwrap_or(0) >= 1, "{warm_v}");
}
