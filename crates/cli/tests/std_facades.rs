//! End-to-end CLI tests for Wave C1 curated `std` facade hierarchy
//! (`lib/std/std.hthr`, `lib/std/data/data.hthr`,
//! `lib/std/analysis/analysis.hthr`, `lib/std/locale/locale.hthr`, and
//! `lib/_tests/std/facades_tests.hthr`; `issues/std-prelude-facade.md`).

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Arc, Condvar, Mutex, Once, OnceLock};
use std::sync::atomic::{AtomicU64, Ordering};

use heather_cache::module_image::ImageFreshness;
use heather_cli::{loader, semantic, showcase};

static NONCE: AtomicU64 = AtomicU64::new(0);
static WARM_COMMON: Once = Once::new();
static WARM_STD: Once = Once::new();
static WARM_DATA: Once = Once::new();
static WARM_ALL_FACADES: Once = Once::new();

type FlightCell = Arc<(Mutex<Option<Result<(), String>>>, Condvar)>;

fn unit_flight() -> &'static Mutex<HashMap<PathBuf, FlightCell>> {
    static MAP: OnceLock<Mutex<HashMap<PathBuf, FlightCell>>> = OnceLock::new();
    MAP.get_or_init(|| Mutex::new(HashMap::new()))
}

fn warm_concurrency() -> (usize, usize) {
    let cpus = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(2);
    let workers = (cpus / 4).clamp(2, 4);
    let theorem_workers = (cpus / workers).clamp(1, 4);
    (workers, theorem_workers)
}

struct WarmSlot;

fn warm_semaphore() -> &'static (Mutex<usize>, Condvar) {
    static SEM: OnceLock<(Mutex<usize>, Condvar)> = OnceLock::new();
    SEM.get_or_init(|| (Mutex::new(0), Condvar::new()))
}

fn acquire_warm_slot() -> WarmSlot {
    let (limit, _) = warm_concurrency();
    let (lock, cvar) = warm_semaphore();
    let mut active = lock.lock().unwrap_or_else(|e| e.into_inner());
    while *active >= limit {
        active = cvar.wait(active).unwrap_or_else(|e| e.into_inner());
    }
    *active += 1;
    WarmSlot
}

impl Drop for WarmSlot {
    fn drop(&mut self) {
        let (lock, cvar) = warm_semaphore();
        let mut active = lock.lock().unwrap_or_else(|e| e.into_inner());
        *active = active.saturating_sub(1);
        cvar.notify_all();
    }
}

fn repo_root() -> PathBuf {
    showcase::repo_root()
}

fn shared_cache_dir() -> PathBuf {
    showcase::cli_check_images()
}

fn active_freshness() -> ImageFreshness {
    if std::env::var("HEATHER_SEMANTIC_IMAGES").as_deref() == Ok("accept-stale") {
        ImageFreshness::AcceptStale
    } else {
        ImageFreshness::Exact
    }
}

fn load_and_probe(
    target: &str,
) -> Option<(loader::CyclicGraph, Vec<Option<[u8; 32]>>)> {
    let root = repo_root();
    let path = root.join(target);
    let search = vec![root.join("lib/std")];
    let cyclic = loader::load_cyclic_graph(&[path.as_path()], &search).ok()?;
    let stdlib_dir = root.join(loader::STDLIB_DIR).canonicalize().ok();
    let lint_profiles: Vec<heather_elab::LintProfile> = cyclic
        .graph
        .modules
        .iter()
        .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
        .collect();
    let identities = semantic::probe_cyclic_clean_closure(
        &shared_cache_dir(),
        active_freshness(),
        &cyclic,
        &lint_profiles,
    );
    Some((cyclic, identities))
}

/// Fast in-process probe matching `heather check`'s `plan_cyclic_demand_replay`
/// check: returns `true` when every module in `target`'s transitive closure
/// already holds a valid `.hmi` or `clean-*.hsc` stamp in `shared_cache_dir()`.
fn closure_is_warm(target: &str) -> bool {
    load_and_probe(target)
        .is_some_and(|(_, identities)| identities.iter().all(Option::is_some))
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

fn run_repo_check(extra: &[&str], targets: &[&str]) -> Output {
    let root = repo_root();
    let cache = shared_cache_dir();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(&root).args(["check", "--no-daemon"]);
    apply_common_cache_args(&mut cmd, &cache);
    cmd.args(extra).args(targets);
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

fn assert_clean_reviews(targets: &[&str]) {
    let out = run_repo_check(&["--review", "--format", "json"], targets);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{targets:?} failed under --review:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let verdicts: Vec<serde_json::Value> = stdout
        .lines()
        .filter(|l| l.contains("\"event\":\"verdict\""))
        .map(|l| serde_json::from_str(l).expect("parse verdict json"))
        .collect();
    assert_eq!(
        verdicts.len(),
        targets.len(),
        "expected {} verdict events for {targets:?}, got {}:\n{stdout}",
        targets.len(),
        verdicts.len(),
    );
    for (target, verdict) in targets.iter().zip(&verdicts) {
        assert_eq!(verdict["status"], "ok", "{target} verdict: {verdict}");
        assert_eq!(verdict["errors"], 0, "{target} errors: {verdict}");
        assert_eq!(
            verdict["warnings"], 0,
            "{target} must produce zero warnings under --review:\n{stdout}"
        );
    }
}

fn run_warm_check(target: &Path) -> Result<(), String> {
    let root = repo_root();
    let cache = shared_cache_dir();
    let (_, theorem_workers) = warm_concurrency();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    // Pass `--all-warnings` during warmup so every warmed module uses the
    // topological `.hmi` + `DeclRecordCache` path (writing `latest-<scc_id>`,
    // `mod-<name>`, and `clean-<key>` in one pass without failing-and-retrying
    // modules that depend on topological class/branch-equation registration).
    // All test checks (`assert_clean_reviews` and client checks) still run
    // without `--all-warnings` on the demand-first path.
    cmd.current_dir(&root).args(["check", "--no-daemon", "--all-warnings"]);
    apply_common_cache_args(&mut cmd, &cache);
    cmd.env("HEATHER_MODULE_WORKERS", "1");
    cmd.env("HEATHER_THEOREM_WORKERS", theorem_workers.to_string());
    cmd.arg(target);
    let out = cmd.output().expect("run heather check for warmup");
    if out.status.code() == Some(0) {
        Ok(())
    } else {
        Err(format!(
            "warm {} failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            target.display(),
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        ))
    }
}

/// Process-wide single-flight execution for a warmup work unit (`target`),
/// bounded by `warm_semaphore()` so concurrent test threads share warmed units
/// without duplicate elaboration or oversubscription.
fn run_warm_single_flight(target: &Path) -> Result<(), String> {
    let key = target.to_path_buf();
    let (cell, is_owner) = {
        let mut map = unit_flight().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(existing) = map.get(&key) {
            (Arc::clone(existing), false)
        } else {
            let fresh: FlightCell = Arc::new((Mutex::new(None), Condvar::new()));
            map.insert(key, Arc::clone(&fresh));
            (fresh, true)
        }
    };
    if is_owner {
        let res = {
            let _slot = acquire_warm_slot();
            run_warm_check(target)
        };
        let (lock, cvar) = &*cell;
        *lock.lock().unwrap_or_else(|e| e.into_inner()) = Some(res.clone());
        cvar.notify_all();
        res
    } else {
        let (lock, cvar) = &*cell;
        let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if let Some(res) = guard.as_ref() {
                return res.clone();
            }
            guard = cvar.wait(guard).unwrap_or_else(|e| e.into_inner());
        }
    }
}

fn ensure_common_warm() {
    WARM_COMMON.call_once(|| {
        if closure_is_warm("lib/std/core/common.hthr") {
            return;
        }
        run_warm_single_flight(Path::new("lib/std/core/common.hthr"))
            .unwrap_or_else(|e| panic!("{e}"));
    });
}

fn lca_dir(paths: &[PathBuf]) -> Option<PathBuf> {
    let first = paths.first()?.parent()?.to_path_buf();
    let mut cur = first;
    for p in paths.iter().skip(1) {
        while !p.starts_with(&cur) {
            cur = cur.parent()?.to_path_buf();
        }
    }
    Some(cur)
}

/// Warm every unbuilt SCC in `target`'s transitive closure across parallel
/// `heather check` workers scheduled in critical-path order.
///
/// Each singleton SCC runs once all of its upstream SCCs already hold `.hmi` or
/// `clean-*.hsc` stamps, so `heather check` engages `plan_cyclic_demand_replay`
/// directly on that module alone (avoiding repeated topological sweeps and
/// `world_digest` exact-cache misses). Multi-module SCCs (such as `frame <->
/// nucleus` in `lib/std/locale` and `real_fn <-> closed_interval <-> sequence
/// <-> supremum` in `lib/std/analysis`) are grouped by their common stdlib
/// subdirectory so all SCC members enter `target_indices` together and still
/// engage demand-first replay over their upstream closure.
fn warm_closure_parallel(target: &str) {
    let Some((mut cyclic, mut identities)) = load_and_probe(target) else {
        run_warm_single_flight(Path::new(target)).unwrap_or_else(|e| panic!("{e}"));
        return;
    };
    if identities.iter().all(Option::is_some) {
        return;
    }

    // Warm `common.hthr` (the 19-module acyclic base + `ordered_field <->
    // linarith` 2-module cycle + `common`) once up front so every remaining
    // module fans out cleanly on top of a stamped base.
    let needs_common = cyclic
        .graph
        .modules
        .iter()
        .enumerate()
        .any(|(i, m)| m.name == heather_elab::COMMON_MODULE && identities[i].is_none());
    if needs_common {
        ensure_common_warm();
        if let Some((c2, id2)) = load_and_probe(target) {
            cyclic = c2;
            identities = id2;
            if identities.iter().all(Option::is_some) {
                return;
            }
        }
    }

    let root = repo_root();
    let stdlib_root = root.join(loader::STDLIB_DIR).canonicalize().ok();
    let canon_paths: Vec<PathBuf> = cyclic
        .graph
        .modules
        .iter()
        .map(|m| m.path.canonicalize().unwrap_or_else(|_| m.path.clone()))
        .collect();

    // Collect coalesced directory targets for unbuilt multi-module SCCs.
    let mut dir_groups: Vec<PathBuf> = Vec::new();
    if let Some(stdlib) = stdlib_root.as_deref() {
        for scc in &cyclic.sccs {
            if scc.len() <= 1 || scc.iter().all(|&i| identities[i].is_some()) {
                continue;
            }
            let member_paths: Vec<PathBuf> = scc.iter().map(|&i| canon_paths[i].clone()).collect();
            if let Some(dir) = lca_dir(&member_paths)
                && dir != stdlib
                && dir.starts_with(stdlib)
                && !dir_groups.contains(&dir)
            {
                dir_groups.push(dir);
            }
        }
        // Prefer deepest directory if nested.
        dir_groups.sort_by(|a, b| b.components().count().cmp(&a.components().count()));
    }

    struct WorkUnit {
        cli_path: PathBuf,
        own_bytes: usize,
        is_dir_group: bool,
    }

    let mut units: Vec<WorkUnit> = Vec::new();
    let mut unit_by_path: HashMap<PathBuf, usize> = HashMap::new();
    let mut mod_to_unit: Vec<Option<usize>> = vec![None; cyclic.graph.modules.len()];

    for scc in &cyclic.sccs {
        if scc.iter().all(|&i| identities[i].is_some()) {
            continue;
        }
        let first_canon = &canon_paths[scc[0]];
        let matched_dir = dir_groups
            .iter()
            .find(|dir| scc.iter().all(|&i| canon_paths[i].starts_with(dir)))
            .cloned();
        let is_dir_group = matched_dir.is_some();
        let raw_target = matched_dir.unwrap_or_else(|| first_canon.clone());
        let rel_target = raw_target
            .strip_prefix(&root)
            .unwrap_or(&raw_target)
            .to_path_buf();
        let uid = *unit_by_path.entry(rel_target.clone()).or_insert_with(|| {
            let id = units.len();
            units.push(WorkUnit {
                cli_path: rel_target,
                own_bytes: 0,
                is_dir_group,
            });
            id
        });
        for &i in scc {
            if identities[i].is_none() {
                mod_to_unit[i] = Some(uid);
                units[uid].own_bytes += cyclic.graph.modules[i].src.len();
            }
        }
    }

    let n_units = units.len();
    if n_units == 0 {
        return;
    }

    let mut dep_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n_units];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n_units];
    for (i, &opt_u) in mod_to_unit.iter().enumerate() {
        let Some(u) = opt_u else { continue };
        for &d in &cyclic.graph.imports[i] {
            if let Some(v) = mod_to_unit[d]
                && v != u
                && dep_sets[u].insert(v)
            {
                dependents[v].push(u);
            }
        }
    }

    // Verify acyclicity.
    let mut topo_in_deg: Vec<usize> = dep_sets.iter().map(BTreeSet::len).collect();
    let mut topo: Vec<usize> = Vec::with_capacity(n_units);
    let mut stack: Vec<usize> = (0..n_units).filter(|&u| topo_in_deg[u] == 0).collect();
    while let Some(u) = stack.pop() {
        topo.push(u);
        for &w in &dependents[u] {
            topo_in_deg[w] -= 1;
            if topo_in_deg[w] == 0 {
                stack.push(w);
            }
        }
    }
    if topo.len() != n_units {
        // Directory coalescing introduced a cycle; fall back cleanly to target.
        run_warm_single_flight(Path::new(target)).unwrap_or_else(|e| panic!("{e}"));
        return;
    }

    // Only spawn dedicated parallel workers for heavy units (`>= 24 KiB` of
    // source or multi-module cyclic directories). Small intermediate modules
    // are elaborated inline by their heavy consumers, and small leaf modules
    // are swept up in one final `target` check — avoiding ~90 separate process
    // startups and repeated topological replays of upstream `DeclRecordCache`
    // bundles.
    const HEAVY_UNIT_BYTES: usize = 24_000;
    let is_heavy: Vec<bool> = units
        .iter()
        .map(|u| u.is_dir_group || u.own_bytes >= HEAVY_UNIT_BYTES)
        .collect();
    let heavy_ids: Vec<usize> = topo.iter().copied().filter(|&u| is_heavy[u]).collect();
    if !heavy_ids.is_empty() {
        let mut heavy_idx_of: Vec<Option<usize>> = vec![None; n_units];
        for (hi, &u) in heavy_ids.iter().enumerate() {
            heavy_idx_of[u] = Some(hi);
        }
        // Propagate nearest heavy ancestors through skipped small units.
        let mut heavy_anc: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n_units];
        for &u in &topo {
            let mut acc = BTreeSet::new();
            for &v in &dep_sets[u] {
                if let Some(hv) = heavy_idx_of[v] {
                    acc.insert(hv);
                } else {
                    acc.extend(heavy_anc[v].iter().copied());
                }
            }
            heavy_anc[u] = acc;
        }

        let nh = heavy_ids.len();
        let mut h_in_deg: Vec<usize> = vec![0; nh];
        let mut h_dependents: Vec<Vec<usize>> = vec![Vec::new(); nh];
        for (hu, &u) in heavy_ids.iter().enumerate() {
            h_in_deg[hu] = heavy_anc[u].len();
            for &hv in &heavy_anc[u] {
                h_dependents[hv].push(hu);
            }
        }

        let mut h_priority: Vec<usize> = heavy_ids.iter().map(|&u| units[u].own_bytes).collect();
        for hu in (0..nh).rev() {
            let child_max = h_dependents[hu]
                .iter()
                .map(|&hw| h_priority[hw])
                .max()
                .unwrap_or(0);
            h_priority[hu] = units[heavy_ids[hu]].own_bytes.saturating_add(child_max);
        }

        struct SchedState {
            in_deg: Vec<usize>,
            ready: Vec<usize>,
            remaining: usize,
            error: Option<String>,
        }

        let initial_ready: Vec<usize> = (0..nh).filter(|&hu| h_in_deg[hu] == 0).collect();
        let sched = Mutex::new(SchedState {
            in_deg: h_in_deg,
            ready: initial_ready,
            remaining: nh,
            error: None,
        });
        let wake = Condvar::new();
        let (workers, _) = warm_concurrency();
        let thread_count = workers.min(nh);

        std::thread::scope(|s| {
            for _ in 0..thread_count {
                s.spawn(|| loop {
                    let next = {
                        let mut st = sched.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            if st.error.is_some() || st.remaining == 0 {
                                return;
                            }
                            if !st.ready.is_empty() {
                                let best_idx = st
                                    .ready
                                    .iter()
                                    .enumerate()
                                    .max_by_key(|&(_, &hu)| h_priority[hu])
                                    .map(|(idx, _)| idx)
                                    .unwrap();
                                break st.ready.swap_remove(best_idx);
                            }
                            st = wake.wait(st).unwrap_or_else(|e| e.into_inner());
                        }
                    };

                    let res = run_warm_single_flight(&units[heavy_ids[next]].cli_path);
                    let mut st = sched.lock().unwrap_or_else(|e| e.into_inner());
                    match res {
                        Ok(()) => {
                            st.remaining -= 1;
                            for &hw in &h_dependents[next] {
                                st.in_deg[hw] -= 1;
                                if st.in_deg[hw] == 0 {
                                    st.ready.push(hw);
                                }
                            }
                        }
                        Err(e) => {
                            if st.error.is_none() {
                                st.error = Some(e);
                            }
                        }
                    }
                    wake.notify_all();
                });
            }
        });

        if let Some(err) = sched.into_inner().unwrap_or_else(|e| e.into_inner()).error {
            panic!("{err}");
        }
    }

    // Sweep any remaining small leaf modules (and `target` itself) in one pass.
    if !closure_is_warm(target) {
        run_warm_single_flight(Path::new(target)).unwrap_or_else(|e| panic!("{e}"));
    }
}

fn ensure_std_warm() {
    WARM_STD.call_once(|| {
        warm_closure_parallel("lib/std/std.hthr");
    });
}

fn ensure_data_warm() {
    WARM_DATA.call_once(|| {
        warm_closure_parallel("lib/std/data/data.hthr");
    });
}

fn ensure_all_facades_warm() {
    WARM_ALL_FACADES.call_once(|| {
        warm_closure_parallel("lib/_tests/std/facades_tests.hthr");
    });
}

#[test]
fn facades_and_probe_check_clean_with_zero_warnings_under_review() {
    ensure_all_facades_warm();
    assert_clean_reviews(&[
        "lib/std/std.hthr",
        "lib/std/data/data.hthr",
        "lib/std/locale/locale.hthr",
        "lib/std/analysis/analysis.hthr",
        "lib/_tests/std/facades_tests.hthr",
        // Warm re-check of the two cyclic SCC facades stays clean with 0 warnings.
        "lib/std/locale/locale.hthr",
        "lib/std/analysis/analysis.hthr",
    ]);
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
