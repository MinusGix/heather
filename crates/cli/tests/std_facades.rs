//! End-to-end CLI tests for Wave C1 curated `std` facade hierarchy
//! (`lib/std/std.hthr`, `lib/std/data/data.hthr`,
//! `lib/std/analysis/analysis.hthr`, `lib/std/locale/locale.hthr`, and
//! `lib/_tests/std/facades_tests.hthr`; `issues/std-prelude-facade.md`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Once;
use std::sync::atomic::{AtomicU64, Ordering};

use heather_cli::showcase;

static NONCE: AtomicU64 = AtomicU64::new(0);
static WARM_STD: Once = Once::new();
static WARM_DATA: Once = Once::new();

fn repo_root() -> PathBuf {
    showcase::repo_root()
}

fn shared_cache_dir() -> PathBuf {
    showcase::cli_check_images()
}

fn scratch_dir(tag: &str) -> (PathBuf, u64) {
    let n = NONCE.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos() as u64;
    let dir = std::env::temp_dir().join(format!(
        "heather-std-facades-{tag}-{}-{n}-{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    (dir, nanos ^ n.wrapping_mul(0x9e37_79b9))
}

fn apply_common_cache_args(cmd: &mut Command, cache_dir: &Path) {
    cmd.env("HEATHER_KERNEL_WORKERS", "1");
    cmd.args(["--cache", "--cache-dir", cache_dir.to_str().unwrap()]);
    if std::env::var("HEATHER_SEMANTIC_IMAGES").as_deref() == Ok("accept-stale") {
        cmd.arg("--accept-stale-images");
    }
}

fn run_repo_check(extra: &[&str], target: &str) -> Output {
    let root = repo_root();
    let cache = shared_cache_dir();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(&root).args(["check", "--no-daemon"]);
    apply_common_cache_args(&mut cmd, &cache);
    cmd.args(extra).arg(target);
    cmd.output().expect("run heather check")
}

fn run_client_check(extra: &[&str], file: &Path) -> Output {
    let root = repo_root();
    let cache = shared_cache_dir();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    // Run from `repo_root()` so `lib/std` modules resolve with the exact same
    // `LintProfile::Stdlib` cache key as `run_repo_check`.
    cmd.current_dir(&root).args([
        "check",
        "--no-daemon",
        "-L",
        root.join("lib/std").to_str().unwrap(),
    ]);
    apply_common_cache_args(&mut cmd, &cache);
    cmd.args(extra).arg(file);
    cmd.output().expect("run heather check on client")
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
fn run_client_daemon_check(sock: &Path, extra: &[&str], file: &Path) -> Output {
    let root = repo_root();
    let cache = shared_cache_dir();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(&root).args([
        "check",
        "--daemon",
        "--socket",
        sock.to_str().unwrap(),
        "-L",
        root.join("lib/std").to_str().unwrap(),
    ]);
    apply_common_cache_args(&mut cmd, &cache);
    cmd.args(extra).arg(file);
    cmd.output().expect("run heather check --daemon on client")
}

fn find_verdict_json(stdout: &str) -> serde_json::Value {
    let line = stdout
        .lines()
        .find(|l| l.contains("\"event\":\"verdict\""))
        .unwrap_or_else(|| panic!("no verdict event in stdout:\n{stdout}"));
    serde_json::from_str(line).expect("parse verdict json")
}

fn assert_clean_review(target: &str) {
    let out = run_repo_check(&["--review", "--format", "json"], target);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{target} failed under --review:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let verdict = find_verdict_json(&stdout);
    assert_eq!(verdict["status"], "ok", "{target} verdict: {verdict}");
    assert_eq!(verdict["errors"], 0, "{target} errors: {verdict}");
    assert_eq!(
        verdict["warnings"], 0,
        "{target} must produce zero warnings under --review:\n{stdout}"
    );
}

fn ensure_std_warm() {
    WARM_STD.call_once(|| {
        // Warm `std.hthr` (and its upstream `tactic.hthr` `.hmi`) before
        // running `--review` so cold `--review` does not hit the pre-existing
        // `tactic.hthr` `blocker_among`/`blocker` dep-graph false cycle.
        let warm = run_repo_check(&[], "lib/std/std.hthr");
        assert_eq!(
            warm.status.code(),
            Some(0),
            "warm std.hthr failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&warm.stdout),
            String::from_utf8_lossy(&warm.stderr),
        );
        assert_clean_review("lib/std/std.hthr");
    });
}

fn ensure_data_warm() {
    ensure_std_warm();
    WARM_DATA.call_once(|| {
        let warm = run_repo_check(&[], "lib/std/data/data.hthr");
        assert_eq!(
            warm.status.code(),
            Some(0),
            "warm data.hthr failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&warm.stdout),
            String::from_utf8_lossy(&warm.stderr),
        );
        assert_clean_review("lib/std/data/data.hthr");
    });
}

#[test]
fn facades_and_probe_check_clean_with_zero_warnings_under_review() {
    // Check `std.hthr` first (acyclic) so `tactic.hthr` is warm before cyclic
    // SCC facades (`locale`, `analysis`) run with `--review`.
    ensure_std_warm();
    assert_clean_review("lib/std/locale/locale.hthr");
    assert_clean_review("lib/std/analysis/analysis.hthr");
    ensure_data_warm();
    assert_clean_review("lib/_tests/std/facades_tests.hthr");

    // Warm re-check of the two cyclic SCC facades stays clean with 0 warnings.
    assert_clean_review("lib/std/locale/locale.hthr");
    assert_clean_review("lib/std/analysis/analysis.hthr");
}

#[test]
fn std_facade_client_uses_demand_first_replay_no_daemon() {
    ensure_std_warm();
    let (dir, seed) = scratch_dir("std-nodaemon");
    let a = (seed % 25) + 1;
    let b = ((seed / 25) % 25) + 1;
    let c = ((seed / 625) % 25) + 1;
    let client = dir.join("client_std_nd.hthr");

    let base = format!(
        "import std;\n\
         fn bump_list(xs: List<Nat>) → List<Nat> {{ xs.map(λ x => x + 7) }}\n\
         theorem bump_one(): bump_list([{a}, {b}]) = [{}, {}] {{ refl }}\n",
        a + 7,
        b + 7,
    );
    std::fs::write(&client, &base).unwrap();

    // 1. Brand-new client over warmed `std`: engages demand-first replay,
    //    avoiding full stdlib replay (`modules_replayed == 0`) and leaving
    //    unused modules (`creal`, `rat`, `deque`, `union_find`, `tree`,
    //    `ordered_field`) out of `--timings`.
    let tsv1_path = dir.join("c1.tsv");
    let c1 = run_client_check(
        &["--format", "json", "--timings", tsv1_path.to_str().unwrap()],
        &client,
    );
    let c1_stdout = String::from_utf8_lossy(&c1.stdout);
    let c1_stderr = String::from_utf8_lossy(&c1.stderr);
    assert_eq!(c1.status.code(), Some(0), "c1 failed:\n{c1_stdout}\n{c1_stderr}");
    let v1 = find_verdict_json(&c1_stdout);
    assert_eq!(v1["status"], "ok", "{v1}");
    assert_eq!(v1["cache"]["modules_replayed"], 0, "expected demand-first replay: {v1}");
    let r1 = v1["replayed_items"].as_u64().unwrap_or(u64::MAX);
    assert!(r1 <= 32, "expected only a handful of demanded items replayed, got {r1}: {v1}");

    let tsv1 = std::fs::read_to_string(&tsv1_path).unwrap();
    for unused in ["\tcreal\t", "\trat\t", "\tdeque\t", "\tunion_find\t", "\ttree\t", "\tordered_field\t"] {
        assert!(!tsv1.contains(unused), "unused module `{unused}` should stay out of timings:\n{tsv1}");
    }

    // 2. Edit client to add one fresh theorem: replays demanded deps + prior
    //    items from `DeclRecordCache` and kernel-checks only the new theorem.
    let edited = format!(
        "{base}\
         theorem bump_two(): bump_list([{a}, {b}, {c}]) = [{}, {}, {}] {{ refl }}\n",
        a + 7,
        b + 7,
        c + 7,
    );
    std::fs::write(&client, &edited).unwrap();
    let c2 = run_client_check(&["--format", "json"], &client);
    let c2_stdout = String::from_utf8_lossy(&c2.stdout);
    let c2_stderr = String::from_utf8_lossy(&c2.stderr);
    assert_eq!(c2.status.code(), Some(0), "c2 failed:\n{c2_stdout}\n{c2_stderr}");
    let v2 = find_verdict_json(&c2_stdout);
    assert_eq!(v2["status"], "ok", "{v2}");
    assert_eq!(v2["cache"]["modules_replayed"], 0, "edit should stay on demand-first path: {v2}");
    assert_eq!(v2["cache"]["kernel_checked"], 1, "edit should kernel-check only the new theorem: {v2}");
    let r2 = v2["replayed_items"].as_u64().unwrap_or(0);
    assert!(r2 >= 1 && r2 <= 32, "expected small replayed_items on edit, got {r2}: {v2}");

    // 3. Unchanged re-check hits exact demand bundle with 0 kernel checks.
    let c3 = run_client_check(&["--format", "json"], &client);
    let c3_stdout = String::from_utf8_lossy(&c3.stdout);
    let c3_stderr = String::from_utf8_lossy(&c3.stderr);
    assert_eq!(c3.status.code(), Some(0), "c3 failed:\n{c3_stdout}\n{c3_stderr}");
    let v3 = find_verdict_json(&c3_stdout);
    assert_eq!(v3["status"], "ok", "{v3}");
    assert_eq!(v3["cache"]["kernel_checked"], 0, "unchanged check must do 0 kernel checks: {v3}");
    assert_eq!(v3["cache"]["modules_replayed"], 1, "unchanged check should hit demand bundle: {v3}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn std_facade_client_uses_demand_first_replay_daemon() {
    ensure_std_warm();
    let (dir, seed) = scratch_dir("std-daemon");
    let sock = dir.join("heather.sock");
    let _guard = DaemonGuard {
        root: dir.clone(),
        sock: sock.clone(),
    };
    let a = (seed % 25) + 2;
    let b = ((seed / 25) % 25) + 2;
    let c = ((seed / 625) % 25) + 2;
    let client = dir.join("client_std_daemon.hthr");

    let base = format!(
        "import std;\n\
         fn shift_list(xs: List<Nat>) → List<Nat> {{ xs.map(λ x => x + 11) }}\n\
         theorem shift_one(): shift_list([{a}, {b}]) = [{}, {}] {{ refl }}\n",
        a + 11,
        b + 11,
    );
    std::fs::write(&client, &base).unwrap();

    // 1. Cold client over warmed `std` through the resident daemon.
    let c1 = run_client_daemon_check(&sock, &["--format", "json"], &client);
    let c1_stdout = String::from_utf8_lossy(&c1.stdout);
    let c1_stderr = String::from_utf8_lossy(&c1.stderr);
    assert_eq!(c1.status.code(), Some(0), "daemon c1 failed:\n{c1_stdout}\n{c1_stderr}");
    let v1 = find_verdict_json(&c1_stdout);
    assert_eq!(v1["status"], "ok", "{v1}");
    assert_eq!(v1["cache"]["modules_replayed"], 0, "daemon cold client should use demand replay: {v1}");
    let r1 = v1["replayed_items"].as_u64().unwrap_or(u64::MAX);
    assert!(r1 <= 32, "expected small replayed_items in daemon cold client, got {r1}: {v1}");

    // 2. Edit client in daemon -> replays demanded items, kernel_checked == 1.
    let edited = format!(
        "{base}\
         theorem shift_two(): shift_list([{a}, {b}, {c}]) = [{}, {}, {}] {{ refl }}\n",
        a + 11,
        b + 11,
        c + 11,
    );
    std::fs::write(&client, &edited).unwrap();
    let c2 = run_client_daemon_check(&sock, &["--format", "json"], &client);
    let c2_stdout = String::from_utf8_lossy(&c2.stdout);
    let c2_stderr = String::from_utf8_lossy(&c2.stderr);
    assert_eq!(c2.status.code(), Some(0), "daemon c2 failed:\n{c2_stdout}\n{c2_stderr}");
    let v2 = find_verdict_json(&c2_stdout);
    assert_eq!(v2["status"], "ok", "{v2}");
    assert_eq!(v2["cache"]["modules_replayed"], 0, "daemon edit should stay on demand replay: {v2}");
    assert_eq!(v2["cache"]["kernel_checked"], 1, "daemon edit should kernel-check 1 theorem: {v2}");
    let r2 = v2["replayed_items"].as_u64().unwrap_or(0);
    assert!(r2 >= 1 && r2 <= 32, "expected small replayed_items in daemon edit, got {r2}: {v2}");

    // 3. Unchanged client in daemon -> 0 kernel checks.
    let c3 = run_client_daemon_check(&sock, &["--format", "json"], &client);
    let c3_stdout = String::from_utf8_lossy(&c3.stdout);
    let c3_stderr = String::from_utf8_lossy(&c3.stderr);
    assert_eq!(c3.status.code(), Some(0), "daemon c3 failed:\n{c3_stdout}\n{c3_stderr}");
    let v3 = find_verdict_json(&c3_stdout);
    assert_eq!(v3["status"], "ok", "{v3}");
    assert_eq!(v3["cache"]["kernel_checked"], 0, "daemon unchanged check must do 0 kernel checks: {v3}");
    assert_eq!(v3["cache"]["modules_replayed"], 1, "daemon unchanged check should hit demand bundle: {v3}");
}

#[test]
fn data_facade_client_uses_demand_first_replay_no_daemon() {
    ensure_data_warm();
    let (dir, seed) = scratch_dir("data-nodaemon");
    let a = (seed % 25) + 3;
    let b = ((seed / 25) % 25) + 3;
    let c = ((seed / 625) % 25) + 3;
    let client = dir.join("client_data_nd.hthr");

    let base = format!(
        "import data;\n\
         fn rev_pair(v: [Nat; 2]) → List<Nat> {{ vector_entries(reverse(v)) }}\n\
         theorem rev_one(): rev_pair([{a}, {b}]) = [{b}, {a}] {{ refl }}\n",
    );
    std::fs::write(&client, &base).unwrap();

    // 1. Cold `import data;` client over warmed `data`: only demanded vector
    //    items materialize; heavy unrelated structures stay out of `--timings`.
    let tsv1_path = dir.join("d1.tsv");
    let c1 = run_client_check(
        &["--format", "json", "--timings", tsv1_path.to_str().unwrap()],
        &client,
    );
    let c1_stdout = String::from_utf8_lossy(&c1.stdout);
    let c1_stderr = String::from_utf8_lossy(&c1.stderr);
    assert_eq!(c1.status.code(), Some(0), "data c1 failed:\n{c1_stdout}\n{c1_stderr}");
    let v1 = find_verdict_json(&c1_stdout);
    assert_eq!(v1["status"], "ok", "{v1}");
    assert_eq!(v1["cache"]["modules_replayed"], 0, "expected demand-first replay for data: {v1}");
    let r1 = v1["replayed_items"].as_u64().unwrap_or(u64::MAX);
    assert!(r1 <= 32, "expected small replayed_items for data client, got {r1}: {v1}");

    let tsv1 = std::fs::read_to_string(&tsv1_path).unwrap();
    for unused in ["\tpatricia_map\t", "\tbitset\t", "\tmin_heap\t", "\tsorted_vec\t", "\tring_buffer\t"] {
        assert!(!tsv1.contains(unused), "unused data module `{unused}` should stay out of timings:\n{tsv1}");
    }

    // 2. Edit client to add one fresh theorem: replays demanded items, kernel_checked == 1.
    let edited = format!(
        "{base}\
         theorem rev_two(): rev_pair([{b}, {c}]) = [{c}, {b}] {{ refl }}\n",
    );
    std::fs::write(&client, &edited).unwrap();
    let c2 = run_client_check(&["--format", "json"], &client);
    let c2_stdout = String::from_utf8_lossy(&c2.stdout);
    let c2_stderr = String::from_utf8_lossy(&c2.stderr);
    assert_eq!(c2.status.code(), Some(0), "data c2 failed:\n{c2_stdout}\n{c2_stderr}");
    let v2 = find_verdict_json(&c2_stdout);
    assert_eq!(v2["status"], "ok", "{v2}");
    assert_eq!(v2["cache"]["modules_replayed"], 0, "data edit should stay on demand replay: {v2}");
    assert_eq!(v2["cache"]["kernel_checked"], 1, "data edit should kernel-check 1 theorem: {v2}");
    let r2 = v2["replayed_items"].as_u64().unwrap_or(0);
    assert!(r2 >= 1 && r2 <= 32, "expected small replayed_items on data edit, got {r2}: {v2}");

    // 3. Unchanged re-check -> 0 kernel checks.
    let c3 = run_client_check(&["--format", "json"], &client);
    let c3_stdout = String::from_utf8_lossy(&c3.stdout);
    let c3_stderr = String::from_utf8_lossy(&c3.stderr);
    assert_eq!(c3.status.code(), Some(0), "data c3 failed:\n{c3_stdout}\n{c3_stderr}");
    let v3 = find_verdict_json(&c3_stdout);
    assert_eq!(v3["status"], "ok", "{v3}");
    assert_eq!(v3["cache"]["kernel_checked"], 0, "data unchanged check must do 0 kernel checks: {v3}");
    assert_eq!(v3["cache"]["modules_replayed"], 1, "data unchanged check should hit demand bundle: {v3}");

    let _ = std::fs::remove_dir_all(&dir);
}
