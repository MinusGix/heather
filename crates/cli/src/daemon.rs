//! Resident check server (`heather daemon`), thin client (`heather check --daemon`),
//! and interactive watch loop (`heather watch`).
//!
//! Keeps the elaborated prelude, parsed import/hash scan cache, verdict stores,
//! and in-RAM [`HotCache`] (canonical worlds, deltas, hashes, and previous-version
//! deltas) resident across edits so repeated checks skip process double-`exec`,
//! prelude elaboration, `.hmi` disk I/O, and dependency replays.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use heather_cache::Cache;
use heather_cache::merkle::Hash;
use heather_cache::module_image::SemanticsIdentity;
use heather_elab::{Elaborator, SemanticImage, stats};

use heather_cache::module_image::ImageFreshness;
use heather_cli::semantic::{HotCache, SemanticSession, SharedDeltaCache};
use heather_cli::{expect, loader};

use crate::{Opts, color, parse_check_args_in, roots_for_path, search_for_path};

const MAGIC: &[u8; 5] = b"HTHD\x01";
const REQ_CHECK: u8 = 1;
const REQ_STATUS: u8 = 2;
const REQ_STOP: u8 = 3;
const REQ_COMPILE_X86: u8 = 4;
const REQ_WRITE_ELF: u8 = 5;
const REQ_REFLECT: u8 = 6;
const REQ_COMPILE_OWNED: u8 = 7;
const REQ_EVAL: u8 = 8;
const EXIT_STALE_BINARY: u8 = 254;
const DEFAULT_IDLE_SECS: u64 = 1800;

/// Minimum address-space ceiling (bytes) required before auto-spawning a
/// shared background daemon. Processes launched inside tight per-child
/// resource rails (e.g. `scripts/test`'s `ulimit -v 6 GiB`, `ulimit -t 300`)
/// would pass those caps on to the long-lived daemon, causing OOM/SIGXCPU when
/// multiple parallel clients connect to it.
const MIN_AUTO_DAEMON_AS_BYTES: u64 = 16 * 1024 * 1024 * 1024;

/// Parse Linux `/proc/self/limits` to detect finite `Max cpu time` or a
/// `Max address space` below [`MIN_AUTO_DAEMON_AS_BYTES`].
fn parse_tight_rlimits(contents: &str) -> bool {
    for line in contents.lines() {
        let rest = if let Some(r) = line.strip_prefix("Max cpu time") {
            let soft = r.split_whitespace().next();
            if soft.is_some_and(|v| v != "unlimited") {
                return true;
            }
            continue;
        } else if let Some(r) = line.strip_prefix("Max address space") {
            r
        } else {
            continue;
        };
        if let Some(soft) = rest.split_whitespace().next()
            && soft != "unlimited"
            && let Ok(bytes) = soft.parse::<u64>()
            && bytes < MIN_AUTO_DAEMON_AS_BYTES
        {
            return true;
        }
    }
    false
}

fn caller_has_tight_rlimits() -> bool {
    #[cfg(target_os = "linux")]
    {
        std::fs::read_to_string("/proc/self/limits")
            .is_ok_and(|contents| parse_tight_rlimits(&contents))
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
}

/// Default Unix socket path for `heather daemon` / `heather check`.
/// Scoped by a short hash of the binary path so debug test binaries and
/// installed/release binaries run independent daemons without stepping on each
/// other, while rebuilding the same binary in place reuses its socket and
/// triggers automatic restart.
pub fn default_socket_path() -> PathBuf {
    if let Ok(path) = std::env::var("HEATHER_DAEMON_SOCKET")
        && !path.is_empty()
    {
        return PathBuf::from(path);
    }
    let tag = match std::env::current_exe() {
        Ok(exe) => {
            let hash = heather_cache::sha256::sha256(exe.to_string_lossy().as_bytes());
            format!("{:02x}{:02x}{:02x}{:02x}", hash[0], hash[1], hash[2], hash[3])
        }
        Err(_) => "default".to_string(),
    };
    let name = format!("heather-daemon-{tag}.sock");
    if let Ok(dir) = std::env::var("XDG_RUNTIME_DIR")
        && !dir.is_empty()
    {
        return PathBuf::from(dir).join(name);
    }
    PathBuf::from("/tmp").join(name)
}

/// Identifies this exact compiler binary so the client auto-restarts a daemon
/// left running from an older build.
#[cfg(target_os = "linux")]
fn current_vm_stats() -> Option<(u64, u64)> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let mut rss_kb = None;
    let mut vsz_kb = None;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            rss_kb = rest.split_whitespace().next()?.parse::<u64>().ok();
        } else if let Some(rest) = line.strip_prefix("VmSize:") {
            vsz_kb = rest.split_whitespace().next()?.parse::<u64>().ok();
        }
        if rss_kb.is_some() && vsz_kb.is_some() {
            break;
        }
    }
    Some((rss_kb?.saturating_mul(1024), vsz_kb.unwrap_or(0).saturating_mul(1024)))
}

#[cfg(not(target_os = "linux"))]
fn current_vm_stats() -> Option<(u64, u64)> {
    None
}

fn current_rss_bytes() -> Option<u64> {
    current_vm_stats().map(|(rss, _)| rss)
}

fn binary_stamp() -> String {
    let sem = SemanticsIdentity::current().short();
    let exe = std::env::current_exe().ok();
    let (path_str, len, mtime) = match exe {
        Some(p) => {
            let meta = std::fs::metadata(&p).ok();
            let len = meta.as_ref().map_or(0, |m| m.len());
            let mtime = meta
                .and_then(|m| m.modified().ok())
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0u128, |d| d.as_nanos());
            (p.display().to_string(), len, mtime)
        }
        None => (String::new(), 0, 0),
    };
    format!("{sem}:{len}:{mtime}:{path_str}")
}

fn env_is_truthy(name: &str) -> bool {
    std::env::var(name).is_ok_and(|v| !v.is_empty() && v != "0" && v != "false")
}

pub(crate) fn env_disables_daemon() -> bool {
    if env_is_truthy("HEATHER_NO_DAEMON") {
        return true;
    }
    if let Ok(v) = std::env::var("HEATHER_DAEMON")
        && (v == "0" || v.eq_ignore_ascii_case("false") || v.eq_ignore_ascii_case("off"))
    {
        return true;
    }
    false
}

/// Process-scoped env vars that configure the binary itself (limits, lexer,
/// debug self-checks, metrics, relocation audit, custom worker/timings env):
/// when any of these are set, `heather check` runs locally so the exact
/// process environment takes effect.
fn has_process_scoped_env() -> bool {
    // The list is the spec's: each variable declared `Daemon::Local` in
    // `args/spec.rs` (`heather help env` shows them).
    // `HEATHER_LIMITS=off` asks for no rail, so it scopes nothing: the test
    // runner sets it, under rails of its own, to keep a workspace's default
    // limits off its children.
    heather_cli::args::spec::process_scoped_env()
        .any(|k| std::env::var_os(k).is_some_and(|v| !(k == "HEATHER_LIMITS" && v.to_str().is_some_and(|v| v.trim() == "off"))))
}

/// Fast client entry point invoked in `main()` BEFORE `one_malloc_arena()` so
/// `heather check` (defaulting to the resident daemon), `heather daemon status`,
/// and `heather daemon stop` never pay Linux's double-`exec()` startup cost.
pub fn try_client_fast_path(args: &[String]) -> Option<ExitCode> {
    let (cmd, rest) = args.split_first()?;
    if cmd == "daemon" {
        let (sub, sub_rest) = rest.split_first()?;
        if sub == "status" {
            return Some(client_status(sub_rest));
        }
        if sub == "stop" {
            return Some(client_stop(sub_rest));
        }
        return None;
    }
    if cmd == "compile-x86" || cmd == "write-elf" || cmd == "reflect" || cmd == "compile-owned" || cmd == "eval" {
        let req = match cmd.as_str() {
            "compile-x86" => REQ_COMPILE_X86,
            "write-elf" => REQ_WRITE_ELF,
            "compile-owned" => REQ_COMPILE_OWNED,
            "eval" => REQ_EVAL,
            _ => REQ_REFLECT,
        };
        return try_native_client_fast_path(cmd, req, rest);
    }
    if cmd != "check" {
        return None;
    }
    let mut explicit_daemon = false;
    let mut no_daemon = env_disables_daemon();
    let mut socket: Option<PathBuf> = None;
    let mut has_cache = false;
    let mut has_cache_dir = false;
    let mut has_kernel_workers = false;
    let mut has_timings = false;
    let mut has_files = false;
    let mut forwarded = Vec::with_capacity(rest.len());
    let mut i = 0;
    while i < rest.len() {
        let a = &rest[i];
        if a == "--daemon" {
            explicit_daemon = true;
            no_daemon = false;
            i += 1;
            continue;
        }
        if a == "--no-daemon" {
            no_daemon = true;
            i += 1;
            continue;
        }
        // Help, and `-` (stdin is this process's, not the daemon's).
        if a == "-h" || a == "--help" || a == "-" {
            return None;
        }
        if let Some(s) = a.strip_prefix("--socket=") {
            socket = Some(PathBuf::from(s));
            i += 1;
            continue;
        }
        if a == "--socket" {
            if let Some(next) = rest.get(i + 1) {
                socket = Some(PathBuf::from(next));
                i += 2;
                continue;
            }
            eprintln!("{}: `--socket` needs a path", color::error_label(color::stderr_enabled()));
            return Some(ExitCode::from(2));
        }
        // Process-scoped flags (resource limits, the batch build planner,
        // `--fix`'s writes) run locally: each is declared `Daemon::Local` in
        // `args/spec.rs`.
        if heather_cli::args::forces_local("check", a) {
            return None;
        }
        if a == "--cache" || a == "--accept-stale-images" {
            has_cache = true;
        } else if a == "--cache-dir" || a.starts_with("--cache-dir=") {
            has_cache = true;
            has_cache_dir = true;
        } else if a == "--kernel-workers" || a.starts_with("--kernel-workers=") {
            has_kernel_workers = true;
        } else if a == "--timings"
            || a.starts_with("--timings=")
            || a == "--item-timings"
            || a.starts_with("--item-timings=")
        {
            has_timings = true;
        }
        // Track whether any positional file/dir argument was given; options with
        // a separate value argument skip their value from positional detection.
        let takes_next = heather_cli::args::takes_value("check", a);
        if takes_next {
            forwarded.push(a.clone());
            if let Some(next) = rest.get(i + 1) {
                forwarded.push(next.clone());
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if !a.starts_with('-') {
            has_files = true;
        }
        forwarded.push(a.clone());
        i += 1;
    }
    if no_daemon
        || !has_files
        || (!explicit_daemon && (has_timings || has_process_scoped_env()))
    {
        return None;
    }
    // Forward client env overrides that `parse_check_args_in` would otherwise
    // read from the daemon's own environment.
    if has_cache && !has_cache_dir && std::env::var_os("HEATHER_CACHE_DIR").is_some() {
        let dir = heather_cache::default_dir();
        forwarded.push("--cache-dir".to_string());
        forwarded.push(dir.display().to_string());
    }
    if !has_kernel_workers
        && let Ok(kw) = std::env::var("HEATHER_KERNEL_WORKERS")
        && kw.parse::<usize>().is_ok_and(|n| n > 0)
    {
        forwarded.push("--kernel-workers".to_string());
        forwarded.push(kw);
    }
    if !has_timings && let Ok(t) = std::env::var("HEATHER_TIMINGS") && !t.is_empty() {
        forwarded.push("--timings".to_string());
        forwarded.push(t);
    }
    let has_socket = socket.is_some();
    let sock = socket.unwrap_or_else(default_socket_path);
    let is_suite_sock = std::env::var_os("HEATHER_SUITE_DAEMON_SOCKET")
        .is_some_and(|s| Path::new(&s) == sock.as_path());
    let allow_railed_spawn = explicit_daemon
        || has_socket
        || (!is_suite_sock
            && std::env::var_os("HEATHER_DAEMON_SOCKET").is_some_and(|v| !v.is_empty()));
    client_request(&sock, REQ_CHECK, &forwarded, explicit_daemon, allow_railed_spawn)
}

fn try_native_client_fast_path(command: &str, req: u8, rest: &[String]) -> Option<ExitCode> {
    let mut explicit_daemon = false;
    let mut no_daemon = env_disables_daemon();
    let mut socket: Option<PathBuf> = None;
    let mut has_cache = false;
    let mut has_cache_dir = false;
    let mut has_kernel_workers = false;
    let mut has_timings = false;
    let mut has_support_dir = false;
    let mut forwarded = Vec::with_capacity(rest.len());
    let mut i = 0;
    while i < rest.len() {
        let a = &rest[i];
        if a == "--daemon" {
            explicit_daemon = true;
            no_daemon = false;
            i += 1;
            continue;
        }
        if a == "--no-daemon" {
            no_daemon = true;
            i += 1;
            continue;
        }
        // The resource rail is the process's own, as for `check`: a run
        // that asks for one runs locally under it (the daemon would refuse
        // the flag, and could not apply it to itself).
        if a == "-h" || a == "--help" || heather_cli::args::forces_local(command, a) {
            return None;
        }
        if let Some(s) = a.strip_prefix("--socket=") {
            socket = Some(PathBuf::from(s));
            i += 1;
            continue;
        }
        if a == "--socket" {
            if let Some(next) = rest.get(i + 1) {
                socket = Some(PathBuf::from(next));
                i += 2;
                continue;
            }
            eprintln!("{}: `--socket` needs a path", color::error_label(color::stderr_enabled()));
            return Some(ExitCode::from(2));
        }
        if a == "--cache" {
            has_cache = true;
        } else if a == "--cache-dir" || a.starts_with("--cache-dir=") {
            has_cache = true;
            has_cache_dir = true;
        } else if a == "--kernel-workers" || a.starts_with("--kernel-workers=") {
            has_kernel_workers = true;
        } else if a == "--support-dir" || a.starts_with("--support-dir=") {
            has_support_dir = true;
        } else if a == "--timings"
            || a.starts_with("--timings=")
            || a == "--item-timings"
            || a.starts_with("--item-timings=")
        {
            has_timings = true;
        }
        if a == "--" {
            forwarded.extend(rest[i..].iter().cloned());
            break;
        }
        let takes_next = heather_cli::args::takes_value(command, a);
        if takes_next {
            forwarded.push(a.clone());
            if let Some(next) = rest.get(i + 1) {
                forwarded.push(next.clone());
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        forwarded.push(a.clone());
        i += 1;
    }
    if no_daemon || (!explicit_daemon && (has_timings || has_process_scoped_env())) {
        return None;
    }
    if has_cache && !has_cache_dir && std::env::var_os("HEATHER_CACHE_DIR").is_some() {
        let dir = heather_cache::default_dir();
        forwarded.push("--cache-dir".to_string());
        forwarded.push(dir.display().to_string());
    }
    if !has_kernel_workers
        && let Ok(kw) = std::env::var("HEATHER_KERNEL_WORKERS")
        && kw.parse::<usize>().is_ok_and(|n| n > 0)
    {
        forwarded.push("--kernel-workers".to_string());
        forwarded.push(kw);
    }
    if !has_support_dir
        && req != REQ_WRITE_ELF
        && req != REQ_COMPILE_OWNED
        && req != REQ_EVAL
        && let Ok(dir) = std::env::var("HEATHER_LIB_DIR")
        && !dir.is_empty()
    {
        forwarded.push("--support-dir".to_string());
        forwarded.push(dir);
    }
    let has_socket = socket.is_some();
    let sock = socket.unwrap_or_else(default_socket_path);
    let is_suite_sock = std::env::var_os("HEATHER_SUITE_DAEMON_SOCKET")
        .is_some_and(|s| Path::new(&s) == sock.as_path());
    let allow_railed_spawn = explicit_daemon
        || has_socket
        || (!is_suite_sock
            && std::env::var_os("HEATHER_DAEMON_SOCKET").is_some_and(|v| !v.is_empty()));
    let resp = client_request(&sock, req, &forwarded, explicit_daemon, allow_railed_spawn);
    if resp.is_none() && is_suite_sock && !no_daemon {
        // The suite daemon died or refused the connection mid-run: serialize
        // local in-process fallback across all CLI children via a lock beside
        // the suite socket so 4+ in-flight children never OOM the host at once.
        acquire_suite_fallback_lock(&sock);
    }
    resp
}

/// Hold an exclusive process-lifetime lock beside the suite daemon socket so
/// multiple children whose daemon connection dropped fall back locally one at
/// a time instead of stacking 3-4 GiB each in parallel.
fn acquire_suite_fallback_lock(sock: &Path) {
    static LOCK_FILE: std::sync::OnceLock<std::fs::File> = std::sync::OnceLock::new();
    let _ = LOCK_FILE.get_or_init(|| {
        let mut lock_path = sock.as_os_str().to_os_string();
        lock_path.push(".fallback.lock");
        let file = std::fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lock_path)
            .or_else(|_| {
                std::fs::OpenOptions::new()
                    .create(true)
                    .read(true)
                    .write(true)
                    .truncate(false)
                    .open(std::env::temp_dir().join("heather-suite-fallback.lock"))
            })
            .expect("open suite fallback lock");
        let _ = file.lock();
        file
    });
}

fn parse_socket_opt(args: &[String]) -> Result<PathBuf, String> {
    let mut socket = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if let Some(s) = a.strip_prefix("--socket=") {
            socket = Some(PathBuf::from(s));
        } else if a == "--socket" {
            let next = it.next().ok_or("`--socket` needs a path")?;
            socket = Some(PathBuf::from(next));
        } else {
            return Err(format!("unknown option `{a}`"));
        }
    }
    Ok(socket.unwrap_or_else(default_socket_path))
}

/// Long-lived resident checking state shared by `heather daemon` and `heather watch`.
///
/// Resident in-RAM cache entry for an exact demand-first `DeclRecord` replay
/// hit in the daemon (avoids constructing an `Elaborator` or decoding `.hscc`
/// on unchanged re-checks while validating the on-disk `.hscc` file stamp).
#[derive(Clone)]
struct HotDemandEntry {
    warnings: Vec<Vec<heather_elab::Warning>>,
    deferred_tactic_modules: usize,
    exact_path: PathBuf,
    exact_stamp: FileStamp,
}

/// Thread-safe (`Sync`): concurrent `heather check` clients in `heather daemon`
/// run in parallel over shared immutable prelude state, `Arc<Cache>` stores,
/// and snapshot-merged `HotCache`s.
pub struct ResidentState {
    prelude_image: Arc<SemanticImage>,
    prelude_len: usize,
    prelude_hashes: Mutex<Option<Arc<Vec<Option<Hash>>>>>,
    scan_cache: Mutex<loader::ResidentScanCache>,
    /// Per canonical `cache_dir`: open verdict store + `(entries-v1.tsv stamp,
    /// entries-v1.d dir stamp)` at last open/save so external edits, journal
    /// appends (e.g. from `--build-worker`), and deletions reload cleanly.
    caches: Mutex<HashMap<PathBuf, (Arc<Cache>, (FileStamp, FileStamp))>>,
    in_process_cache: Arc<Cache>,
    /// Per cache scope (`Some(canonical_cache_dir)` for `--cache`, `None` for
    /// cacheless): isolated `HotCache` so fresh `--cache-dir` runs always build
    /// into their own store and never borrow from another cache directory.
    hot_by_scope: Mutex<HashMap<Option<PathBuf>, HotCache>>,
    /// Per `(canonical_cache_dir, exact_key)`: in-RAM exact demand-replay hits
    /// so unchanged demand-checked targets serve with zero elaborator setup.
    hot_demand: Mutex<HashMap<(PathBuf, [u8; 32]), HotDemandEntry>>,
    /// Cross-scope in-RAM delta cache (`SemanticsIdentity::current()`): avoids
    /// cold-elaborating shared library prefixes like `lib/std` across separate
    /// temporary `--cache-dir`s while still kernel-replaying and publishing
    /// into each caller's own store.
    shared_deltas: Arc<SharedDeltaCache>,
    /// Resident prefix snapshots of loaded native compiler worlds (`SUPPORT`,
    /// `WRITE_ELF_IMPORTS`, and recently compiled source closures) shared across
    /// concurrent `compile-x86` and `write-elf` requests.
    native_worlds: Mutex<crate::native::NativeWorldCache>,
    /// Single-flight lock serializing the first cold load of a shared base
    /// native prefix (`SUPPORT` / `WRITE_ELF_IMPORTS`) across concurrent clients.
    native_base_lock: Mutex<()>,
    last_trim: Mutex<Option<Instant>>,
    started_at: Instant,
    requests: AtomicU64,
    total_hot_hits: AtomicU64,
    fast_lane_hits: AtomicU64,
    stamp: String,
}

impl ResidentState {
    pub fn new() -> Result<Self, String> {
        let elab = Elaborator::with_prelude().map_err(|e| format!("the prelude failed to check: {e}"))?;
        let prelude_len = elab.psi().bindings.len();
        let prelude_image = Arc::new(elab.semantic_image());
        let max_worlds = std::env::var("HEATHER_DAEMON_MAX_WORLDS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .map(|n| n.clamp(1, 8))
            .unwrap_or(4);
        let shared_deltas = Arc::new(SharedDeltaCache::new());
        let default_store = heather_cli::showcase::cli_check_images();
        if default_store.join("modules-v1").is_dir() {
            let key = default_store.canonicalize().unwrap_or(default_store);
            shared_deltas.register_store(key);
        }
        Ok(Self {
            prelude_image,
            prelude_len,
            prelude_hashes: Mutex::new(None),
            scan_cache: Mutex::new(loader::ResidentScanCache::default()),
            caches: Mutex::new(HashMap::new()),
            in_process_cache: Arc::new(Cache::in_process()),
            hot_by_scope: Mutex::new(HashMap::new()),
            hot_demand: Mutex::new(HashMap::new()),
            shared_deltas,
            native_worlds: Mutex::new(crate::native::NativeWorldCache::with_limits(max_worlds, max_worlds)),
            native_base_lock: Mutex::new(()),
            last_trim: Mutex::new(None),
            started_at: Instant::now(),
            requests: AtomicU64::new(0),
            total_hot_hits: AtomicU64::new(0),
            fast_lane_hits: AtomicU64::new(0),
            stamp: binary_stamp(),
        })
    }

    fn open_cached_store(
        &self,
        cache_dir: &Path,
        err: &mut dyn Write,
    ) -> (PathBuf, Arc<Cache>) {
        let key = cache_dir.canonicalize().unwrap_or_else(|_| cache_dir.to_path_buf());
        if cache_dir.join("modules-v1").is_dir() {
            self.shared_deltas.register_store(key.clone());
        }
        let entries_path = cache_dir.join("entries-v1.tsv");
        let journal_path = cache_dir.join("entries-v1.d");
        let cur_entries_stamp = file_stamp(&entries_path);
        let cur_journal_stamp = file_stamp(&journal_path);
        let cur_stamp = (cur_entries_stamp, cur_journal_stamp);
        let existing = {
            let caches = self.caches.lock().unwrap();
            caches.get(&key).map(|(arc, saved)| (Arc::clone(arc), *saved))
        };
        if let Some((arc, saved)) = existing {
            if saved == cur_stamp {
                return (key, Arc::new(arc.fork()));
            }
            // Fast path: base file untouched, only external journal files
            // changed (e.g. `--build-worker`). Merge the tiny journal files
            // without re-reading the base file or discarding `Shared::worlds`.
            if saved.0 == cur_entries_stamp && cur_entries_stamp.is_some() {
                arc.refresh_journal();
                let stamp_now = (file_stamp(&entries_path), file_stamp(&journal_path));
                let mut caches = self.caches.lock().unwrap();
                if let Some((_, s)) = caches.get_mut(&key) {
                    *s = stamp_now;
                }
                return (key, Arc::new(arc.fork()));
            }
            let (loaded, rejected) = heather_cache::store::Store::load(
                cache_dir.to_path_buf(),
                heather_cache::KERNEL_SEMANTICS,
            )
            .map(|s| (s, None))
            .unwrap_or_else(|(s, r)| (s, Some(r)));
            if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
                let _ = writeln!(err, "{msg}");
            }
            let invalidated = rejected.is_some()
                || match (saved.0, cur_entries_stamp) {
                    (_, None) => true,
                    (Some((_, old_len)), Some((_, new_len))) => new_len < old_len,
                    (None, Some(_)) => false,
                };
            if !invalidated {
                arc.merge_store(loaded);
                let stamp_now = (file_stamp(&entries_path), file_stamp(&journal_path));
                let mut caches = self.caches.lock().unwrap();
                if let Some((_, s)) = caches.get_mut(&key) {
                    *s = stamp_now;
                }
                return (key, Arc::new(arc.fork()));
            }
            let scope = Some(key.clone());
            self.hot_by_scope.lock().unwrap().remove(&scope);
            self.native_worlds.lock().unwrap().invalidate_scope(&scope);
            let fresh = Arc::new(Cache::over(loaded));
            let stamp_now = (file_stamp(&entries_path), file_stamp(&journal_path));
            self.caches.lock().unwrap().insert(key.clone(), (Arc::clone(&fresh), stamp_now));
            return (key, Arc::new(fresh.fork()));
        }
        let (c, rejected) = Cache::open(cache_dir.to_path_buf());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            let _ = writeln!(err, "{msg}");
        }
        let arc = Arc::new(c);
        let stamp_now = (file_stamp(&entries_path), file_stamp(&journal_path));
        let mut caches = self.caches.lock().unwrap();
        if !caches.contains_key(&key) && caches.len() >= 12 {
            caches.retain(|p, _| p.exists());
            while caches.len() >= 12 {
                let Some(evict) = caches.keys().find(|p| *p != &key).cloned() else { break };
                caches.remove(&evict);
            }
        }
        let entry = caches.entry(key.clone()).or_insert_with(|| (Arc::clone(&arc), stamp_now));
        (key, Arc::new(entry.0.fork()))
    }

    fn save_cached_store(
        &self,
        cache_dir: &Path,
        key: &Path,
        store: &Cache,
        err: &mut dyn Write,
    ) {
        let entries_path = cache_dir.join("entries-v1.tsv");
        let journal_path = cache_dir.join("entries-v1.d");
        if let Err(e) = store.save() {
            let _ = writeln!(err, "cache: could not write {}: {e}", cache_dir.display());
            return;
        }
        let canonical = cache_dir.canonicalize().unwrap_or_else(|_| key.to_path_buf());
        let stamp_now = (file_stamp(&entries_path), file_stamp(&journal_path));
        let mut caches = self.caches.lock().unwrap();
        if canonical != key {
            if let Some((arc, _)) = caches.remove(key) {
                caches.insert(canonical.clone(), (arc, stamp_now));
            }
            let mut scopes = self.hot_by_scope.lock().unwrap();
            if let Some(h) = scopes.remove(&Some(key.to_path_buf())) {
                scopes.entry(Some(canonical)).or_default().merge_from(h);
            }
        } else if let Some((_, saved)) = caches.get_mut(key) {
            *saved = stamp_now;
        }
    }

    pub fn maybe_trim_memory(&self, soft_rss_bytes: u64) {
        if soft_rss_bytes == 0 {
            return;
        }
        let aggressive = {
            let mut last = self.last_trim.lock().unwrap();
            if last.is_some_and(|t| t.elapsed() < Duration::from_secs(3)) {
                return;
            }
            let Some(rss) = current_rss_bytes() else {
                return;
            };
            if rss < soft_rss_bytes {
                return;
            }
            *last = Some(Instant::now());
            rss >= soft_rss_bytes.saturating_mul(3) / 2
        };
        self.native_worlds.lock().unwrap().trim_for_memory_pressure(aggressive);
        self.shared_deltas.trim_to(if aggressive { 0 } else { 8 });
        {
            let mut caches = self.caches.lock().unwrap();
            caches.retain(|p, _| p.exists());
        }
        let mut scopes = self.hot_by_scope.lock().unwrap();
        scopes.retain(|k, _| k.as_ref().is_none_or(|p| p.exists()));
        for hot in scopes.values_mut() {
            hot.drop_states(aggressive);
        }
    }

    /// Lightweight zero-`Elaborator` fast-lane probe for native requests.
    /// Returns `Some(response)` when the request hits a cryptographically
    /// vouched replay (or fails early CLI validation before any elaboration),
    /// and `None` when it must be queued onto the heavy worker pool.
    pub fn try_vouched_native(&self, req: u8, cwd: &Path, args: &[String]) -> Option<(u8, String, String)> {
        let open_cache = |dir: &Path, err: &mut dyn Write| self.open_cached_store(dir, err);
        let save_cache = |dir: &Path, key: &Path, store: &Cache, err: &mut dyn Write| {
            self.save_cached_store(dir, key, store, err);
        };
        let ctx = crate::native::NativeDaemonCtx {
            prelude_image: &self.prelude_image,
            scan_cache: &self.scan_cache,
            worlds: &self.native_worlds,
            base_lock: &self.native_base_lock,
            open_cache: &open_cache,
            save_cache: &save_cache,
            in_process_cache: &self.in_process_cache,
            shared_deltas: &self.shared_deltas,
        };
        let resp = match req {
            REQ_COMPILE_X86 => crate::native::try_vouched_in_daemon(cwd, args, &ctx),
            REQ_WRITE_ELF => crate::native::try_write_elf_vouched_in_daemon(cwd, args, &ctx),
            REQ_COMPILE_OWNED => crate::owned::try_vouched_in_daemon(cwd, args, &ctx),
            _ => None,
        }?;
        self.requests.fetch_add(1, Ordering::Relaxed);
        self.fast_lane_hits.fetch_add(1, Ordering::Relaxed);
        Some(resp)
    }

    pub fn run_native(&self, req: u8, cwd: &Path, args: &[String]) -> (u8, String, String) {
        self.requests.fetch_add(1, Ordering::Relaxed);
        let open_cache = |dir: &Path, err: &mut dyn Write| self.open_cached_store(dir, err);
        let save_cache = |dir: &Path, key: &Path, store: &Cache, err: &mut dyn Write| {
            self.save_cached_store(dir, key, store, err);
        };
        let ctx = crate::native::NativeDaemonCtx {
            prelude_image: &self.prelude_image,
            scan_cache: &self.scan_cache,
            worlds: &self.native_worlds,
            base_lock: &self.native_base_lock,
            open_cache: &open_cache,
            save_cache: &save_cache,
            in_process_cache: &self.in_process_cache,
            shared_deltas: &self.shared_deltas,
        };
        match req {
            REQ_COMPILE_X86 => crate::native::run_in_daemon(cwd, args, &ctx),
            REQ_WRITE_ELF => crate::native::write_elf_in_daemon(cwd, args, &ctx),
            REQ_REFLECT => crate::native::reflect_in_daemon(cwd, args, &ctx),
            REQ_COMPILE_OWNED => crate::owned::run_in_daemon(cwd, args, &ctx),
            REQ_EVAL => crate::eval::run_in_daemon(cwd, args, &ctx),
            _ => (2, String::new(), "error: unknown daemon request\n".to_string()),
        }
    }

    pub fn status_line(&self) -> String {
        let uptime = self.started_at.elapsed().as_secs();
        let (hot_scopes, hot_mods, hot_worlds, hot_deltas, prev_deltas) = {
            let scopes = self.hot_by_scope.lock().unwrap();
            let mods: usize = scopes.values().map(HotCache::len).sum();
            let worlds: usize = scopes.values().map(HotCache::states_len).sum();
            let deltas: usize = scopes.values().map(HotCache::deltas_len).sum();
            let prev: usize = scopes.values().map(HotCache::previous_len).sum();
            (scopes.len(), mods, worlds, deltas, prev)
        };
        let shared_deltas = self.shared_deltas.len();
        let (nw_bases, nw_fulls, nw_states, nw_deltas) = self.native_worlds.lock().unwrap().stats();
        let (stores, verdicts) = {
            let caches = self.caches.lock().unwrap();
            let total: usize = caches.values().map(|(c, _)| c.entries()).sum();
            (caches.len(), total)
        };
        let mem = match current_vm_stats() {
            Some((rss, vsz)) => format!(", rss {} MiB, vsz {} MiB", rss / (1024 * 1024), vsz / (1024 * 1024)),
            None => String::new(),
        };
        format!(
            "running (pid {}, uptime {}s, requests {}, fast-lane hits {}, hot modules {}, hot worlds {}, previous deltas {}, total hot hits {}, semantics {}{}, hot scopes {}, hot deltas {}, shared deltas {}, native worlds {}+{} [{} states, {} deltas], stores {} [{} verdicts])",
            std::process::id(),
            uptime,
            self.requests.load(Ordering::Relaxed),
            self.fast_lane_hits.load(Ordering::Relaxed),
            hot_mods,
            hot_worlds,
            prev_deltas,
            self.total_hot_hits.load(Ordering::Relaxed),
            SemanticsIdentity::current().short(),
            mem,
            hot_scopes,
            hot_deltas,
            shared_deltas,
            nw_bases,
            nw_fulls,
            nw_states,
            nw_deltas,
            stores,
            verdicts,
        )
    }

    /// Run one `heather check` request against the resident state.
    /// Returns `(exit_code, stdout, stderr, watched_files)`.
    pub fn run_check(
        &self,
        cwd: &Path,
        args: &[String],
        stdout_color: bool,
        stderr_color: bool,
    ) -> (u8, String, String, Vec<PathBuf>) {
        self.requests.fetch_add(1, Ordering::Relaxed);
        let mut err = String::new();
        let mut watched = Vec::new();
        let (opts, files) = match parse_check_args_in(args, cwd) {
            Ok((opts, files)) if !files.is_empty() => (opts, files),
            Ok(_) => {
                let _ = write!(err, "{}", crate::usage_text());
                return (2, String::new(), err, watched);
            }
            Err(msg) => {
                let _ = writeln!(err, "{}: {msg}", color::error_label(stderr_color));
                let _ = write!(err, "{}", crate::usage_text());
                return (2, String::new(), err, watched);
            }
        };
        // Reported as the process reports (`report.rs`), into buffers the
        // client prints.
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = {
            let mut report = crate::report::Reporter::new(
                opts.format,
                &mut out,
                &mut err,
                (stdout_color, stderr_color),
                "daemon",
            )
            .with_record(crate::start_record(&opts, cwd))
            .with_max_output(opts.max_output)
            .with_all_warnings(opts.all_warnings);
            let code = self.check_files(cwd, &opts, &files, &mut report, &mut watched);
            report.end(code);
            code
        };
        watched.sort();
        watched.dedup();
        (code, String::from_utf8_lossy(&out).into_owned(), String::from_utf8_lossy(&err).into_owned(), watched)
    }

    /// The body of [`Self::run_check`]: every target, reported to `report`.
    /// Returns the exit code.
    fn check_files(
        &self,
        cwd: &Path,
        opts: &Opts,
        files: &[String],
        report: &mut crate::report::Reporter,
        watched: &mut Vec<PathBuf>,
    ) -> u8 {
        if opts.timings.is_some() {
            stats::enable();
        }
        if let Some(stats::Dest::File(path)) = &opts.timings {
            let resolved = resolve_in(cwd, path);
            if let Err(e) = stats::live_table(&resolved) {
                report.notice(&format!("timings: could not write: {e}"));
            }
        }
        let run_label = opts
            .only
            .as_ref()
            .map(|names| format!("only={}", names.join(",")))
            .unwrap_or_default();
        let run_scope = opts
            .timings
            .as_ref()
            .map(|_| stats::scope(stats::ScopeKind::Run, "", &run_label));

        let cache_dir = resolve_in(cwd, &opts.cache_dir);
        let (cache_scope, cache) = if opts.cache {
            let mut cache_err = Vec::new();
            let (key, store) = self.open_cached_store(&cache_dir, &mut cache_err);
            if !cache_err.is_empty() {
                report.notice(String::from_utf8_lossy(&cache_err).trim_end());
            }
            (Some(key), Some(store))
        } else {
            (None, None)
        };
        let own = (!opts.cache).then(|| Arc::new(self.in_process_cache.fork()));
        let mut hot = {
            let mut scopes = self.hot_by_scope.lock().unwrap();
            if scopes.len() >= 8 && !scopes.contains_key(&cache_scope) {
                scopes.retain(|k, _| k.as_ref().is_none_or(|p| p.exists()));
                if scopes.len() >= 8 {
                    let tmp = std::env::temp_dir();
                    let evict = scopes
                        .keys()
                        .find(|k| k.as_ref().is_some_and(|p| p.starts_with(&tmp)))
                        .or_else(|| scopes.keys().find(|k| *k != &cache_scope))
                        .cloned();
                    if let Some(k) = evict {
                        scopes.remove(&k);
                    }
                }
            }
            scopes.entry(cache_scope.clone()).or_default().clone()
        };
        let mut hot_dirty = false;

        let stdlib_dir = cwd.join(loader::STDLIB_DIR).canonicalize().ok();
        let mut failed = false;

        for path in files {
            let before = cache.as_ref().map(|c| c.counts());

            let root_path = resolve_in(cwd, Path::new(path));
            let search = search_for_path(&root_path, &opts.search);
            let roots = match roots_for_path(&root_path, &search) {
                Ok(roots) => roots,
                Err(msg) => {
                    report.error(loader::load_code(&msg), &msg);
                    return 2;
                }
            };
            let root_refs = roots.iter().map(PathBuf::as_path).collect::<Vec<_>>();
            // The targets: a module outside them is only imported (`report.rs`).
            let targets: std::collections::HashSet<PathBuf> =
                roots.iter().map(|r| r.canonicalize().unwrap_or_else(|_| r.clone())).collect();
            let graph = {
                let mut scan = self.scan_cache.lock().unwrap();
                match loader::load_graph_cached(&root_refs, &search, &mut scan) {
                    Ok(g) => g,
                    Err(e) if e.code() == "load/import-cycle" => {
                        drop(scan);
                        let cyclic = match loader::load_cyclic_graph(&root_refs, &search) {
                            Ok(cg) => cg,
                            Err(e2) => {
                                report.error(e2.code(), &e2.msg);
                                return 2;
                            }
                        };
                        for m in &cyclic.graph.modules {
                            watched.push(m.path.clone());
                        }
                        let lint_profiles: Vec<heather_elab::LintProfile> = cyclic
                            .graph
                            .modules
                            .iter()
                            .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
                            .collect();
                        let target_indices: Vec<usize> = cyclic
                            .graph
                            .modules
                            .iter()
                            .enumerate()
                            .filter(|(_, m)| {
                                let canonical =
                                    m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                                targets.contains(&canonical)
                            })
                            .map(|(i, _)| i)
                            .collect();
                        // Unified demand-first `DeclRecord` replay over cyclic
                        // graphs in the resident daemon (Waves B1 + F5).
                        if opts.cache
                            && !opts.expectations
                            && opts.only.is_none()
                            && !opts.deny_axioms
                            && !opts.build_only
                            && opts.build_jobs.is_none()
                            && !opts.all_warnings
                            && let Some(plan) = heather_cli::semantic::plan_cyclic_demand_replay(
                                &cache_dir,
                                opts.images,
                                &cyclic,
                                &lint_profiles,
                                &target_indices,
                                opts.review,
                                opts.meaning_check,
                            )
                        {
                            let mut root_ok = true;
                            let mut emit_target = |m: &loader::Module,
                                                   errors: Vec<heather_elab::ElabError>,
                                                   mut warns: Vec<heather_elab::Warning>| {
                                let n_exp = expect::count(&m.src);
                                let hint = (n_exp > 0 && !errors.is_empty()).then_some(n_exp);
                                if !opts.review {
                                    warns.retain(|w| !w.lint.is_review_only());
                                }
                                let shown = display_path_in(&m.path, &root_path, path);
                                report.module(&shown, &m.src, &errors, &warns, false, hint);
                                !errors.is_empty()
                            };
                            let demand_scope =
                                cache_scope.clone().unwrap_or_else(|| cache_dir.clone());
                            let resident_demand = {
                                let guard = self.hot_demand.lock().unwrap();
                                guard
                                    .get(&(demand_scope.clone(), plan.exact_key.0))
                                    .filter(|e| {
                                        e.exact_stamp.is_some()
                                            && file_stamp(&e.exact_path) == e.exact_stamp
                                    })
                                    .cloned()
                            };
                            if let Some(entry) = resident_demand {
                                for &i in &target_indices {
                                    let m = &cyclic.graph.modules[i];
                                    let warns = entry.warnings.get(i).cloned().unwrap_or_default();
                                    if emit_target(m, Vec::new(), warns) {
                                        root_ok = false;
                                        failed = true;
                                    }
                                }
                                let resident = target_indices.len();
                                self.total_hot_hits
                                    .fetch_add(resident as u64, Ordering::Relaxed);
                                self.fast_lane_hits.fetch_add(1, Ordering::Relaxed);
                                let cache_counts = Some(crate::report::CacheCounts {
                                    kernel_checked: 0,
                                    from_cache: 0,
                                    modules_replayed: target_indices.len(),
                                    relocated: 0,
                                    vouched_whole: 0,
                                    resident,
                                    deferred_tactic_modules: entry.deferred_tactic_modules,
                                });
                                report.verdict(&crate::report::Verdict {
                                    path,
                                    ok: root_ok,
                                    only: false,
                                    forced_items: 0,
                                    replayed_items: 0,
                                    expected_refusals: 0,
                                    cache: cache_counts,
                                    stale_images: opts.images == ImageFreshness::AcceptStale,
                                    decls: Vec::new(),
                                });
                                continue;
                            }
                            let mut elab = self.prelude_image.elaborator();
                            elab.set_review_lints(opts.review);
                            elab.set_meaning_check(opts.meaning_check);
                            elab.set_kernel_workers(
                                opts.kernel_workers
                                    .or_else(heather_elab::kernel_workers_from_env)
                                    .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
                            );
                            elab.set_theorem_workers(
                                heather_elab::theorem_workers_from_env()
                                    .or(opts.kernel_workers)
                                    .or_else(heather_elab::kernel_workers_from_env)
                                    .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
                            );
                            if let Some(c) = &cache {
                                c.begin_run();
                                elab.set_gate(
                                    Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>
                                );
                            }
                            let mut upstream_fallback = false;
                            let (modules_replayed, replayed_items, deferred_tactic_modules) =
                                match heather_cli::semantic::run_cyclic_demand_replay(
                                    &mut elab,
                                    &cache_dir,
                                    opts.images,
                                    &cyclic,
                                    &lint_profiles,
                                    &plan,
                                ) {
                                    heather_cli::semantic::DemandCheckOutcome::Ok {
                                        warnings,
                                        modules_replayed,
                                        replayed_items,
                                        deferred_tactic_modules,
                                    } => {
                                        let exact_path = heather_cache::decl_cache::DeclRecordCache::new(&cache_dir)
                                            .exact_path(plan.exact_key);
                                        let exact_stamp = file_stamp(&exact_path);
                                        if exact_stamp.is_some() {
                                            let mut guard = self.hot_demand.lock().unwrap();
                                            if guard.len() >= 512 {
                                                guard.clear();
                                            }
                                            guard.insert(
                                                (demand_scope, plan.exact_key.0),
                                                HotDemandEntry {
                                                    warnings: warnings.clone(),
                                                    deferred_tactic_modules,
                                                    exact_path,
                                                    exact_stamp,
                                                },
                                            );
                                        }
                                        for &i in &target_indices {
                                            let m = &cyclic.graph.modules[i];
                                            let warns =
                                                warnings.get(i).cloned().unwrap_or_default();
                                            if emit_target(m, Vec::new(), warns) {
                                                root_ok = false;
                                                failed = true;
                                            }
                                        }
                                        (modules_replayed, replayed_items, deferred_tactic_modules)
                                    }
                                    heather_cli::semantic::DemandCheckOutcome::Err {
                                        fail_pos,
                                        error,
                                    } => {
                                        if target_indices.contains(&fail_pos) {
                                            let m = &cyclic.graph.modules[fail_pos];
                                            emit_target(m, vec![error], Vec::new());
                                            root_ok = false;
                                            failed = true;
                                        } else {
                                            upstream_fallback = true;
                                        }
                                        (0, 0, 0)
                                    }
                                };
                            if !upstream_fallback {
                                let cache_counts = match (&cache, before) {
                                    (Some(c), Some(before)) => {
                                        let n = c.counts().since(&before);
                                        Some(crate::report::CacheCounts {
                                            kernel_checked: n.checked,
                                            from_cache: n.hits,
                                            modules_replayed,
                                            relocated: 0,
                                            vouched_whole: n.replay_hits,
                                            resident: 0,
                                            deferred_tactic_modules,
                                        })
                                    }
                                    _ => None,
                                };
                                report.verdict(&crate::report::Verdict {
                                    path,
                                    ok: root_ok,
                                    only: false,
                                    forced_items: 0,
                                    replayed_items,
                                    expected_refusals: 0,
                                    cache: cache_counts,
                                    stale_images: opts.images == ImageFreshness::AcceptStale,
                                    decls: Vec::new(),
                                });
                                continue;
                            }
                        }
                        let mut elab = self.prelude_image.elaborator();
                        elab.set_review_lints(opts.review);
                        elab.set_meaning_check(opts.meaning_check);
                        elab.set_kernel_workers(
                            opts.kernel_workers
                                .or_else(heather_elab::kernel_workers_from_env)
                                .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
                        );
                        if let Some(c) = &own {
                            c.begin_run();
                            elab.set_gate(Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>);
                        }
                        if let Some(c) = &cache {
                            c.begin_run();
                            let store = Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>;
                            elab.set_gate(store);
                        }
                        let mut is_acyclic = vec![false; cyclic.graph.modules.len()];
                        let mut acyclic_order: Vec<usize> = Vec::new();
                        for scc in &cyclic.sccs {
                            if scc.len() == 1 {
                                let i = scc[0];
                                if cyclic.graph.imports[i]
                                    .iter()
                                    .all(|&d| d == i || is_acyclic[d])
                                {
                                    is_acyclic[i] = true;
                                    acyclic_order.push(i);
                                }
                            }
                        }
                        let mut root_ok = true;
                        let mut refusals_matched = 0usize;
                        let mut mod_failed = vec![false; cyclic.graph.modules.len()];
                        let decl_cache = opts.cache.then(|| {
                            heather_cache::decl_cache::DeclRecordCache::new(&cache_dir)
                        });
                        let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
                        let mut modules_replayed = 0usize;
                        let mut replayed_items = 0usize;

                        let mut emit_cyclic = |m: &loader::Module,
                                               errors: Vec<heather_elab::ElabError>,
                                               mut warns: Vec<heather_elab::Warning>,
                                               notices: &[heather_cli::semantic::CacheNotice],
                                               pre_matched: usize| {
                            for notice in notices {
                                report.cache_notice(notice);
                            }
                            let mut hint = None;
                            let errs = if pre_matched > 0 {
                                refusals_matched += pre_matched;
                                errors
                            } else if opts.expectations {
                                let verdict = expect::judge(&m.src, errors);
                                refusals_matched += verdict.matched;
                                verdict.errors
                            } else {
                                let n = expect::count(&m.src);
                                if n > 0 && !errors.is_empty() {
                                    hint = Some(n);
                                }
                                errors
                            };
                            if !opts.review {
                                warns.retain(|w| !w.lint.is_review_only());
                            }
                            let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                            let target = targets.contains(&canonical);
                            let shown = display_path_in(&m.path, &root_path, path);
                            report.module(
                                &shown,
                                &m.src,
                                &errs,
                                &warns,
                                !target,
                                hint,
                            );
                            !errs.is_empty()
                        };

                        let mut handled_acyclic = vec![false; cyclic.graph.modules.len()];
                        if opts.cache && !acyclic_order.is_empty() {
                            let base_hashes = self.prelude_hashes.lock().unwrap().clone();
                            let mut semantic = SemanticSession::new(Some(cache_dir.clone()))
                                .with_base(Arc::clone(&self.prelude_image), self.prelude_len, base_hashes)
                                .with_freshness(opts.images);
                            if opts.expectations {
                                semantic = semantic.with_expectations();
                            }
                            let common_pos = acyclic_order.iter().position(|&i| {
                                cyclic.graph.modules[i].name == heather_elab::COMMON_MODULE
                            });
                            let acyclic_pos: HashMap<usize, usize> = acyclic_order
                                .iter()
                                .enumerate()
                                .map(|(pos, &i)| (i, pos))
                                .collect();
                            let acyclic_imports: Vec<Vec<String>> = acyclic_order
                                .iter()
                                .enumerate()
                                .map(|(pos, &i)| {
                                    let m = &cyclic.graph.modules[i];
                                    let mut imps: Vec<String> = cyclic.graph.imports[i]
                                        .iter()
                                        .filter(|&&d| acyclic_pos.get(&d).is_some_and(|&dp| dp < pos))
                                        .map(|&d| cyclic.graph.modules[d].name.clone())
                                        .collect();
                                    let common = heather_elab::COMMON_MODULE;
                                    if common_pos.is_some_and(|c| c < pos)
                                        && m.name != common
                                        && !imps.iter().any(|d| d == common)
                                    {
                                        imps.push(common.to_string());
                                    }
                                    imps
                                })
                                .collect();
                            semantic.expect_load(
                                acyclic_order.iter().zip(&acyclic_imports).map(|(&i, imps)| {
                                    (cyclic.graph.modules[i].name.as_str(), imps.as_slice())
                                }),
                            );
                            for (pos, &i) in acyclic_order.iter().enumerate() {
                                let m = &cyclic.graph.modules[i];
                                let outcome = semantic.check_with_imports(
                                    &mut elab,
                                    m,
                                    lint_profiles[i],
                                    Some(&acyclic_imports[pos]),
                                );
                                let blocked = semantic.blocked_by_import(&m.name);
                                if blocked {
                                    emit_cyclic(m, Vec::new(), Vec::new(), &outcome.notices, 0);
                                    mod_failed[i] = true;
                                    root_ok = false;
                                    failed = true;
                                } else if emit_cyclic(
                                    m,
                                    outcome.errors,
                                    outcome.warnings,
                                    &outcome.notices,
                                    outcome.expected_refusals,
                                ) {
                                    mod_failed[i] = true;
                                    root_ok = false;
                                    failed = true;
                                }
                                handled_acyclic[i] = true;
                            }
                            modules_replayed += semantic.hits();
                            replayed_items += semantic.replayed_items();
                        }

                        let mut clean_identities = if opts.cache {
                            heather_cli::semantic::probe_cyclic_clean_closure(
                                &cache_dir,
                                opts.images,
                                &cyclic,
                                &lint_profiles,
                            )
                        } else {
                            vec![None; cyclic.graph.modules.len()]
                        };

                        for scc in &cyclic.sccs {
                            if scc.len() == 1 && handled_acyclic[scc[0]] {
                                continue;
                            }
                            let blocked = scc.iter().any(|&i| {
                                cyclic.graph.imports[i]
                                    .iter()
                                    .any(|&d| !scc.contains(&d) && mod_failed[d])
                            });
                            if blocked {
                                for &i in scc {
                                    mod_failed[i] = true;
                                }
                                root_ok = false;
                                failed = true;
                                continue;
                            }
                            let scc_has_expectations = opts.expectations
                                && scc
                                    .iter()
                                    .any(|&i| expect::count(&cyclic.graph.modules[i].src) > 0);
                            if let Some(dcache) =
                                decl_cache.as_ref().filter(|_| !scc_has_expectations)
                            {
                                let specs: Vec<(&str, &str, heather_elab::LintProfile)> = scc
                                    .iter()
                                    .map(|&i| {
                                        let m = &cyclic.graph.modules[i];
                                        (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                                    })
                                    .collect();
                                let upstream = psi_index.world_digest(&elab);
                                let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
                                    &specs,
                                    &upstream,
                                    opts.review,
                                    opts.meaning_check,
                                );
                                let scc_id = heather_cache::decl_cache::SccId::compute(&specs);
                                if let Some(bundle) = dcache.load_exact(exact_key, opts.images)
                                    && let Ok(per_mod_warns) =
                                        heather_cache::decl_cache::replay_exact_scc(
                                            &mut elab,
                                            &bundle,
                                            &mut psi_index,
                                        )
                                {
                                    modules_replayed += scc.len();
                                    let _ = heather_cli::semantic::save_cyclic_scc_clean_stamp(
                                        dcache,
                                        &cyclic,
                                        &lint_profiles,
                                        scc,
                                        &mut clean_identities,
                                    );
                                    for (pos, &i) in scc.iter().enumerate() {
                                        let m = &cyclic.graph.modules[i];
                                        let warns =
                                            per_mod_warns.get(pos).cloned().unwrap_or_default();
                                        if emit_cyclic(m, Vec::new(), warns, &[], 0) {
                                            mod_failed[i] = true;
                                            root_ok = false;
                                            failed = true;
                                        }
                                    }
                                    continue;
                                }
                                let prev_bundle = dcache.load_latest(scc_id, opts.images);
                                let res = match &prev_bundle {
                                    Some(prev) => {
                                        let mut prov =
                                            heather_cache::decl_cache::IncrementalDeclProvider::new(
                                                prev,
                                                &mut psi_index,
                                            );
                                        elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                                    }
                                    None => elab.elab_cyclic_modules_cached(&specs, None, true),
                                };
                                match res {
                                    Ok(outcome) => {
                                        elab.take_omega_reports();
                                        replayed_items += outcome.replayed_items;
                                        let _ = dcache.save(
                                            exact_key,
                                            scc_id,
                                            &outcome,
                                            &elab,
                                            &mut psi_index,
                                        );
                                        let scc_names: Vec<&str> = scc
                                            .iter()
                                            .map(|&i| cyclic.graph.modules[i].name.as_str())
                                            .collect();
                                        let _ = dcache.save_module_records(
                                            &outcome,
                                            &scc_names,
                                            &elab,
                                            &mut psi_index,
                                        );
                                        let _ = heather_cli::semantic::save_cyclic_scc_clean_stamp(
                                            dcache,
                                            &cyclic,
                                            &lint_profiles,
                                            scc,
                                            &mut clean_identities,
                                        );
                                        for (pos, &i) in scc.iter().enumerate() {
                                            let m = &cyclic.graph.modules[i];
                                            let warns = outcome
                                                .warnings
                                                .get(pos)
                                                .cloned()
                                                .unwrap_or_default();
                                            if emit_cyclic(m, Vec::new(), warns, &[], 0) {
                                                mod_failed[i] = true;
                                                root_ok = false;
                                                failed = true;
                                            }
                                        }
                                    }
                                    Err((fail_pos, err)) => {
                                        elab.take_omega_reports();
                                        elab.take_warnings();
                                        let fail_idx = scc[fail_pos];
                                        let m = &cyclic.graph.modules[fail_idx];
                                        if emit_cyclic(m, vec![err], Vec::new(), &[], 0) {
                                            root_ok = false;
                                            failed = true;
                                        }
                                        for &i in scc {
                                            mod_failed[i] = true;
                                        }
                                    }
                                }
                            } else if scc.len() == 1 {
                                let i = scc[0];
                                let m = &cyclic.graph.modules[i];
                                elab.set_lint_profile(lint_profiles[i]);
                                let errors = elab.check_module_source(&m.name, &m.src);
                                elab.take_omega_reports();
                                let warns = elab.take_warnings();
                                if emit_cyclic(m, errors, warns, &[], 0) {
                                    mod_failed[i] = true;
                                    root_ok = false;
                                    failed = true;
                                }
                            } else {
                                let specs: Vec<(&str, &str, heather_elab::LintProfile)> = scc
                                    .iter()
                                    .map(|&i| {
                                        let m = &cyclic.graph.modules[i];
                                        (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                                    })
                                    .collect();
                                match elab.elab_cyclic_modules_with_profiles(&specs) {
                                    Ok(per_mod_warns) => {
                                        elab.take_omega_reports();
                                        for (pos, &i) in scc.iter().enumerate() {
                                            let m = &cyclic.graph.modules[i];
                                            let warns =
                                                per_mod_warns.get(pos).cloned().unwrap_or_default();
                                            if emit_cyclic(m, Vec::new(), warns, &[], 0) {
                                                mod_failed[i] = true;
                                                root_ok = false;
                                                failed = true;
                                            }
                                        }
                                    }
                                    Err((fail_pos, err)) => {
                                        elab.take_omega_reports();
                                        elab.take_warnings();
                                        let fail_idx = scc[fail_pos];
                                        let m = &cyclic.graph.modules[fail_idx];
                                        if emit_cyclic(m, vec![err], Vec::new(), &[], 0) {
                                            root_ok = false;
                                            failed = true;
                                        }
                                        for &i in scc {
                                            mod_failed[i] = true;
                                        }
                                    }
                                }
                            }
                        }
                        if root_ok && opts.deny_axioms {
                            let violations = elab.axiom_violations();
                            if !violations.is_empty() {
                                root_ok = false;
                                failed = true;
                                for violation in violations {
                                    let names = violation
                                        .axioms
                                        .iter()
                                        .map(|a| a.axiom.as_str())
                                        .collect::<Vec<_>>()
                                        .join(", ");
                                    report.error(
                                        "check/forbidden-axiom",
                                        &format!(
                                            "`{}` depends on forbidden axiom{} {names}",
                                            violation.target,
                                            if violation.axioms.len() == 1 { "" } else { "s" },
                                        ),
                                    );
                                }
                            }
                        }
                        let cache_counts = match (&cache, before) {
                            (Some(c), Some(before)) => {
                                let n = c.counts().since(&before);
                                Some(crate::report::CacheCounts {
                                    kernel_checked: n.checked,
                                    from_cache: n.hits,
                                    modules_replayed,
                                    relocated: 0,
                                    vouched_whole: n.replay_hits,
                                    resident: 0,
                                    deferred_tactic_modules: 0,
                                })
                            }
                            _ => None,
                        };
                        let shown_root = match &opts.scratch {
                            Some(s) if s.file == *path => s.shown,
                            _ => path.as_str(),
                        };
                        report.verdict(&crate::report::Verdict {
                            path: shown_root,
                            ok: root_ok,
                            only: false,
                            forced_items: 0,
                            replayed_items,
                            expected_refusals: refusals_matched,
                            cache: cache_counts,
                            stale_images: opts.images == ImageFreshness::AcceptStale,
                            decls: Vec::new(),
                        });
                        continue;
                    }
                    Err(e) => {
                        report.error(e.code(), &e.msg);
                        return 2;
                    }
                }
            };
            let modules = &graph.graph.modules;
            let raw_imports = &graph.graph.raw_imports;
            let src_hashes = &graph.src_hashes;
            for m in modules {
                watched.push(m.path.clone());
            }

            let mut root_ok = true;
            let only: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> = opts
                .only
                .iter()
                .flatten()
                .map(|spec| crate::split_only_spec(spec, modules))
                .fold(Default::default(), |mut map, (module, name)| {
                    map.entry(module).or_default().insert(name);
                    map
                });

            let only_modules: HashSet<String> = only.keys().cloned().collect();
            let base_hashes = self.prelude_hashes.lock().unwrap().clone();
            let mut semantic = SemanticSession::new(opts.cache.then(|| cache_dir.clone()))
                .with_base(Arc::clone(&self.prelude_image), self.prelude_len, base_hashes)
                .retain_hot()
                .with_freshness(opts.images)
                .with_only(only.clone())
                .with_only_fallback(opts.only_fallback);
            if !opts.deny_axioms {
                semantic = semantic.without_process_world();
            }
            if opts.expectations {
                semantic = semantic.with_expectations();
            }
            if opts.timings.is_none() {
                semantic = semantic.with_shared_deltas(Arc::clone(&self.shared_deltas));
            }

            let mut forced_items = 0;
            let mut refusals_matched = 0;
            let mut checked_whole: std::collections::BTreeSet<String> = Default::default();
            let mut forced_kernel_checks: Option<Arc<std::sync::atomic::AtomicUsize>> = None;

            let lint_profiles: Vec<heather_elab::LintProfile> =
                modules.iter().map(|m| m.lint_profile_with(stdlib_dir.as_deref())).collect();
            let common_at = modules.iter().position(|m| m.name == heather_elab::COMMON_MODULE);
            let imports: Vec<Vec<String>> = modules
                .iter()
                .enumerate()
                .map(|(i, m)| {
                    let mut imps: Vec<String> = raw_imports[i]
                        .iter()
                        .filter(|d| modules[i..].iter().all(|later| later.name != **d))
                        .cloned()
                        .collect();
                    let common = heather_elab::COMMON_MODULE;
                    if common_at.is_some_and(|c| c < i)
                        && m.name != common
                        && !imps.iter().any(|d| d == common)
                    {
                        imps.push(common.to_string());
                    }
                    imps
                })
                .collect();
            let position: HashMap<&str, usize> =
                modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
            let tactic_only = heather_cli::semantic::tactic_only_mask(modules, &imports, |i, m| {
                let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                targets.contains(&canonical)
                    || only_modules.contains(&m.name)
                    || (opts.review && i + 1 == modules.len())
            });

            let mut emit_outcome = |m: &loader::Module, outcome: heather_cli::semantic::ModuleOutcome, blocked: bool| {
                for notice in &outcome.notices {
                    if notice.kind == heather_cli::semantic::CacheNoticeKind::CheckedWhole {
                        checked_whole.insert(notice.module.clone());
                    }
                    report.cache_notice(notice);
                }
                forced_items += outcome.forced_items;
                if blocked {
                    root_ok = false;
                    failed = true;
                    return;
                }
                let mut hint = None;
                let errs = if outcome.expected_refusals > 0 {
                    refusals_matched += outcome.expected_refusals;
                    outcome.errors
                } else if opts.expectations {
                    let verdict = expect::judge(&m.src, outcome.errors);
                    refusals_matched += verdict.matched;
                    verdict.errors
                } else {
                    let n = expect::count(&m.src);
                    if n > 0 && !outcome.errors.is_empty() {
                        hint = Some(n);
                    }
                    outcome.errors
                };
                let warns = outcome.warnings;
                let shown = display_path_in(&m.path, &root_path, path);
                let imported = !targets.contains(&m.path.canonicalize().unwrap_or_else(|_| m.path.clone()));
                report.module(&shown, &m.src, &errs, &warns, imported, hint);
                if !errs.is_empty() {
                    root_ok = false;
                    failed = true;
                }
            };

            // Fast zero-elaborator resident sweep: resolve every module already
            // hot in RAM (in topological order) without even instantiating the
            // prelude `Elaborator` or spawning a thread pool.
            let n = modules.len();
            let mut outcomes: Vec<Option<(heather_cli::semantic::ModuleOutcome, bool)>> =
                (0..n).map(|_| None).collect();
            let mut done_flags = vec![false; n];
            let mut total_done = 0usize;
            let mut next_emit = 0usize;

            if !opts.deny_axioms && opts.only.is_none() {
                for i in 0..n {
                    let deps_done = imports[i]
                        .iter()
                        .all(|d| position.get(d.as_str()).is_none_or(|&j| done_flags[j]));
                    if !deps_done {
                        continue;
                    }
                    if tactic_only[i]
                        && semantic.try_defer_tactic_module(
                            &modules[i],
                            lint_profiles[i],
                            Some(&imports[i]),
                            Some(&src_hashes[i]),
                        )
                    {
                        outcomes[i] = Some((
                            heather_cli::semantic::ModuleOutcome {
                                errors: Vec::new(),
                                warnings: Vec::new(),
                                replayed: false,
                                replayed_items: 0,
                                forced_items: 0,
                                expected_refusals: 0,
                                notices: Vec::new(),
                            },
                            false,
                        ));
                        done_flags[i] = true;
                        total_done += 1;
                        continue;
                    }
                    if let Some(outcome) = semantic.try_resident_fast(
                        &modules[i],
                        lint_profiles[i],
                        &imports[i],
                        &src_hashes[i],
                        opts.review,
                        opts.meaning_check,
                        &mut hot,
                    ) {
                        let blocked = semantic.blocked_by_import(&modules[i].name);
                        outcomes[i] = Some((outcome, blocked));
                        done_flags[i] = true;
                        total_done += 1;
                    }
                }
            }

            let target_indices: Vec<usize> = modules
                .iter()
                .enumerate()
                .filter(|(_, m)| {
                    let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                    targets.contains(&canonical)
                })
                .map(|(i, _)| i)
                .collect();

            // Unified demand-first `DeclRecord` replay in the resident daemon:
            // when the target missed RAM/disk `.hmi` but every upstream module
            // already has a verified clean `.hmi` or `DeclRecordCache` clean
            // stamp on disk, elaborate ONLY the target and replay ONLY
            // demanded declarations from `DeclRecordCache`.
            if total_done < n
                && opts.cache
                && !opts.expectations
                && opts.only.is_none()
                && !opts.deny_axioms
                && !opts.build_only
                && opts.build_jobs.is_none()
                && !opts.all_warnings
                && let Some(plan) = heather_cli::semantic::plan_demand_replay(
                    &cache_dir,
                    opts.images,
                    modules,
                    &lint_profiles,
                    &tactic_only,
                    &target_indices,
                    opts.review,
                    opts.meaning_check,
                )
            {
                let mut emit_target = |m: &loader::Module,
                                       errors: Vec<heather_elab::ElabError>,
                                       mut warns: Vec<heather_elab::Warning>| {
                    let n_exp = expect::count(&m.src);
                    let hint = (n_exp > 0 && !errors.is_empty()).then_some(n_exp);
                    if !opts.review {
                        warns.retain(|w| !w.lint.is_review_only());
                    }
                    let shown = display_path_in(&m.path, &root_path, path);
                    report.module(&shown, &m.src, &errors, &warns, false, hint);
                    !errors.is_empty()
                };
                // Fast zero-elaborator resident hit for an exact demand bundle
                // already verified in this daemon process.
                let demand_scope = cache_scope.clone().unwrap_or_else(|| cache_dir.clone());
                let resident_demand = {
                    let guard = self.hot_demand.lock().unwrap();
                    guard
                        .get(&(demand_scope.clone(), plan.exact_key.0))
                        .filter(|e| e.exact_stamp.is_some() && file_stamp(&e.exact_path) == e.exact_stamp)
                        .cloned()
                };
                if let Some(entry) = resident_demand {
                    for &i in &target_indices {
                        let m = &modules[i];
                        let warns = entry.warnings.get(i).cloned().unwrap_or_default();
                        if emit_target(m, Vec::new(), warns) {
                            root_ok = false;
                            failed = true;
                        }
                    }
                    let resident = semantic.hot_hits() + target_indices.len();
                    self.total_hot_hits.fetch_add(resident as u64, Ordering::Relaxed);
                    self.fast_lane_hits.fetch_add(1, Ordering::Relaxed);
                    let cache_counts = Some(crate::report::CacheCounts {
                        kernel_checked: 0,
                        from_cache: 0,
                        modules_replayed: target_indices.len(),
                        relocated: 0,
                        vouched_whole: 0,
                        resident,
                        deferred_tactic_modules: entry.deferred_tactic_modules,
                    });
                    report.verdict(&crate::report::Verdict {
                        path,
                        ok: root_ok,
                        only: false,
                        forced_items: 0,
                        replayed_items: 0,
                        expected_refusals: 0,
                        cache: cache_counts,
                        stale_images: opts.images == ImageFreshness::AcceptStale,
                        decls: Vec::new(),
                    });
                    continue;
                }
                let mut elab = self.prelude_image.elaborator();
                elab.set_review_lints(opts.review);
                elab.set_meaning_check(opts.meaning_check);
                elab.set_kernel_workers(
                    opts.kernel_workers
                        .or_else(heather_elab::kernel_workers_from_env)
                        .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
                );
                elab.set_theorem_workers(
                    heather_elab::theorem_workers_from_env()
                        .or(opts.kernel_workers)
                        .or_else(heather_elab::kernel_workers_from_env)
                        .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
                );
                if let Some(c) = &cache {
                    c.begin_run();
                    elab.set_gate(Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>);
                }
                let (modules_replayed, replayed_items, deferred_tactic_modules) =
                    match heather_cli::semantic::run_demand_replay(
                        &mut elab,
                        &cache_dir,
                        opts.images,
                        modules,
                        &lint_profiles,
                        &target_indices,
                        &plan,
                    ) {
                        heather_cli::semantic::DemandCheckOutcome::Ok {
                            warnings,
                            modules_replayed,
                            replayed_items,
                            deferred_tactic_modules,
                        } => {
                            let exact_path =
                                heather_cache::decl_cache::DeclRecordCache::new(&cache_dir)
                                    .exact_path(plan.exact_key);
                            let exact_stamp = file_stamp(&exact_path);
                            if exact_stamp.is_some() {
                                let mut guard = self.hot_demand.lock().unwrap();
                                if guard.len() >= 512 {
                                    guard.clear();
                                }
                                guard.insert(
                                    (demand_scope, plan.exact_key.0),
                                    HotDemandEntry {
                                        warnings: warnings.clone(),
                                        deferred_tactic_modules,
                                        exact_path,
                                        exact_stamp,
                                    },
                                );
                            }
                            for &i in &target_indices {
                                let m = &modules[i];
                                let warns = warnings.get(i).cloned().unwrap_or_default();
                                if emit_target(m, Vec::new(), warns) {
                                    root_ok = false;
                                    failed = true;
                                }
                            }
                            (modules_replayed, replayed_items, deferred_tactic_modules)
                        }
                        heather_cli::semantic::DemandCheckOutcome::Err { fail_pos, error } => {
                            let m = &modules[fail_pos];
                            if target_indices.contains(&fail_pos) {
                                emit_target(m, vec![error], Vec::new());
                            } else {
                                let shown = display_path_in(&m.path, &root_path, path);
                                report.module(&shown, &m.src, &[error], &[], true, None);
                            }
                            root_ok = false;
                            failed = true;
                            (0, 0, 0)
                        }
                    };
                let cache_counts = match (&cache, before) {
                    (Some(c), Some(before)) => {
                        let n = c.counts().since(&before);
                        Some(crate::report::CacheCounts {
                            kernel_checked: n.checked,
                            from_cache: n.hits,
                            modules_replayed,
                            relocated: 0,
                            vouched_whole: n.replay_hits,
                            resident: 0,
                            deferred_tactic_modules,
                        })
                    }
                    _ => None,
                };
                report.verdict(&crate::report::Verdict {
                    path,
                    ok: root_ok,
                    only: false,
                    forced_items: 0,
                    replayed_items,
                    expected_refusals: 0,
                    cache: cache_counts,
                    stale_images: opts.images == ImageFreshness::AcceptStale,
                    decls: Vec::new(),
                });
                continue;
            }

            // Demand-cone `--only` checking in the resident daemon.
            if total_done < n
                && opts.cache
                && opts.only.is_some()
                && !opts.expectations
                && !opts.deny_axioms
                && !opts.build_only
                && opts.build_jobs.is_none()
                && !opts.all_warnings
                && !opts.fix
                && !opts.meaning_check
                && let Some(plan) = heather_cli::semantic::plan_demand_only(
                    &cache_dir,
                    opts.images,
                    modules,
                    &lint_profiles,
                    &target_indices,
                    &only,
                )
            {
                let mut elab = self.prelude_image.elaborator();
                elab.set_review_lints(opts.review);
                elab.set_meaning_check(opts.meaning_check);
                elab.set_kernel_workers(
                    opts.kernel_workers
                        .or_else(heather_elab::kernel_workers_from_env)
                        .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
                );
                elab.set_theorem_workers(
                    heather_elab::theorem_workers_from_env()
                        .or(opts.kernel_workers)
                        .or_else(heather_elab::kernel_workers_from_env)
                        .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
                );
                if let Some(c) = &cache {
                    c.begin_run();
                    let store = Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>;
                    let except_names: std::collections::BTreeSet<String> =
                        only.values().flatten().cloned().collect();
                    let (gate, counter) =
                        heather_cli::semantic::CountingExceptGate::new(store, except_names);
                    elab.set_gate(Arc::new(gate));
                    forced_kernel_checks = Some(counter);
                }
                let outcome = heather_cli::semantic::run_demand_only(
                    &mut elab,
                    &cache_dir,
                    opts.images,
                    modules,
                    &lint_profiles,
                    &only,
                    &plan,
                );
                let decls = heather_cli::semantic::demand_only_decls(&only, modules, &outcome);
                let forced_count = plan.required_items.len();
                let replayed_items = match outcome {
                    heather_cli::semantic::DemandCheckOutcome::Ok {
                        warnings,
                        replayed_items,
                        ..
                    } => {
                        for &i in &target_indices {
                            let m = &modules[i];
                            let mut warns = warnings.get(i).cloned().unwrap_or_default();
                            if !opts.review {
                                warns.retain(|w| !w.lint.is_review_only());
                            }
                            let shown = display_path_in(&m.path, &root_path, path);
                            report.module(&shown, &m.src, &[], &warns, false, None);
                        }
                        replayed_items
                    }
                    heather_cli::semantic::DemandCheckOutcome::Err { fail_pos, error } => {
                        let m = &modules[fail_pos];
                        let is_target = target_indices.contains(&fail_pos);
                        let shown = display_path_in(&m.path, &root_path, path);
                        report.module(&shown, &m.src, &[error], &[], !is_target, None);
                        root_ok = false;
                        failed = true;
                        0
                    }
                };
                let extra_checked = forced_kernel_checks
                    .as_ref()
                    .map_or(0, |a| a.load(Ordering::Relaxed));
                let cache_counts = match (&cache, before) {
                    (Some(c), Some(before)) => {
                        let n = c.counts().since(&before);
                        Some(crate::report::CacheCounts {
                            kernel_checked: n.checked + extra_checked,
                            from_cache: n.hits,
                            modules_replayed: 0,
                            relocated: 0,
                            vouched_whole: n.replay_hits,
                            resident: 0,
                            deferred_tactic_modules: 0,
                        })
                    }
                    _ => None,
                };
                report.verdict(&crate::report::Verdict {
                    path,
                    ok: root_ok,
                    only: true,
                    forced_items: forced_count,
                    replayed_items,
                    expected_refusals: 0,
                    cache: cache_counts,
                    stale_images: opts.images == ImageFreshness::AcceptStale,
                    decls,
                });
                continue;
            }

            while next_emit < n && outcomes[next_emit].is_some() {
                let (o, blk) = outcomes[next_emit].take().unwrap();
                emit_outcome(&modules[next_emit], o, blk);
                next_emit += 1;
            }

            let mut elab_opt: Option<Elaborator> = None;
            if total_done < n || opts.deny_axioms {
                let deny_axioms_keys: Option<Vec<(String, [u8; 32])>> = (opts.deny_axioms
                    && opts.only.is_none()
                    && !opts.review
                    && !opts.meaning_check
                    && !opts.expectations
                    && opts.timings.is_none()
                    && n >= 2)
                    .then(|| {
                        modules
                            .iter()
                            .zip(src_hashes.iter())
                            .map(|(m, h)| (m.name.clone(), *h))
                            .collect()
                    });
                let mut restored_prefix = 0usize;
                let mut prefix_warnings: Vec<(usize, Vec<heather_elab::Warning>)> = Vec::new();
                let mut elab = if let Some(keys) = &deny_axioms_keys {
                    // Reuse any resident prefix `0..prefix_len` of `0..n-1` from
                    // `native_worlds` so `--deny-axioms` checks over large
                    // stdlib/native closures (e.g. `native_lift_obj`, `native_dropin`)
                    // skip replaying ~100 unchanged modules from prelude while
                    // preserving every prefix warning and always checking root `n - 1`.
                    let best = self
                        .native_worlds
                        .lock()
                        .unwrap()
                        .find_longest_prefix(&cache_scope, opts.images, &keys[..n - 1]);
                    if let Some((prefix_len, snap)) = best
                        && prefix_len > 0
                    {
                        let mut restored = SemanticSession::from_snapshot(
                            &snap.session,
                            opts.cache.then(|| cache_dir.clone()),
                            opts.images,
                        )
                        .retain_hot();
                        if opts.timings.is_none() {
                            restored = restored.with_shared_deltas(Arc::clone(&self.shared_deltas));
                        }
                        semantic = restored;
                        for (idx, warns) in &snap.warnings {
                            if *idx < prefix_len && !warns.is_empty() {
                                emit_outcome(
                                    &modules[*idx],
                                    heather_cli::semantic::ModuleOutcome {
                                        errors: Vec::new(),
                                        warnings: warns.clone(),
                                        replayed: true,
                                        replayed_items: 0,
                                        forced_items: 0,
                                        expected_refusals: 0,
                                        notices: Vec::new(),
                                    },
                                    false,
                                );
                                prefix_warnings.push((*idx, warns.clone()));
                            }
                        }
                        for flag in &mut done_flags[..prefix_len] {
                            *flag = true;
                        }
                        total_done = prefix_len;
                        next_emit = prefix_len;
                        restored_prefix = prefix_len;
                        snap.image.elaborator()
                    } else {
                        self.prelude_image.elaborator()
                    }
                } else {
                    self.prelude_image.elaborator()
                };
                elab.set_review_lints(opts.review);
                elab.set_meaning_check(opts.meaning_check);
                elab.set_kernel_workers(
                    opts.kernel_workers
                        .or_else(heather_elab::kernel_workers_from_env)
                        .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
                );
                if let Some(c) = &own {
                    c.begin_run();
                    elab.set_gate(Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>);
                }
                if let Some(c) = &cache {
                    c.begin_run();
                    let store = Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>;
                    let gate: Arc<dyn heather_elab::gate::KernelGate> = if opts.only.is_some() {
                        let except_names: std::collections::BTreeSet<String> =
                            only.values().flatten().cloned().collect();
                        let (g, counter) =
                            heather_cli::semantic::CountingExceptGate::new(store, except_names);
                        forced_kernel_checks = Some(counter);
                        Arc::new(g)
                    } else {
                        store
                    };
                    elab.set_gate(gate);
                }

                let missing_names: HashSet<&str> = (0..n)
                    .filter(|&i| !done_flags[i])
                    .map(|i| modules[i].name.as_str())
                    .collect();
                semantic.set_hot_previous(hot.previous_for(&missing_names));

                let remaining_count = n - total_done;
                let max_module_workers: usize = if opts.deny_axioms
                    || opts.only.is_some()
                    || remaining_count <= 1
                    || opts.kernel_workers == Some(1)
                {
                    1
                } else {
                    std::env::var("HEATHER_MODULE_WORKERS")
                        .ok()
                        .and_then(|s| s.parse::<usize>().ok())
                        .map(|n| n.max(1))
                        .unwrap_or_else(|| {
                            std::thread::available_parallelism()
                                .map_or(1, |n| n.get())
                                .min(8)
                        })
                };

                if max_module_workers > 1 {
                    let total_budget = elab.kernel_workers().max(1);
                    let total_thm_budget = elab.theorem_workers().max(1);
                    let mut remaining_deps = vec![0usize; n];
                    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
                    for i in 0..n {
                        if done_flags[i] {
                            continue;
                        }
                        for d in &imports[i] {
                            if let Some(&j) = position.get(d.as_str())
                                && j != i
                                && !done_flags[j]
                            {
                                remaining_deps[i] += 1;
                                dependents[j].push(i);
                            }
                        }
                    }
                    let mut chain = vec![0usize; n];
                    for i in (0..n).rev() {
                        if done_flags[i] {
                            continue;
                        }
                        chain[i] = modules[i].src.len()
                            + dependents[i].iter().map(|&d| chain[d]).max().unwrap_or(0);
                    }
                    let mut ready_queue: Vec<usize> = (0..n)
                        .filter(|&i| !done_flags[i] && remaining_deps[i] == 0)
                        .collect();
                    let mut in_flight = 0usize;
                    let collect_timings = heather_elab::stats::collecting();

                    std::thread::scope(|scope| {
                        let (tx, rx) = std::sync::mpsc::channel::<
                            Result<heather_cli::semantic::CompletedModule, Box<dyn std::any::Any + Send>>,
                        >();
                        while total_done < n {
                            while in_flight < max_module_workers && !ready_queue.is_empty() {
                                let pick_pos = if ready_queue.len() >= 2 {
                                    ready_queue
                                        .iter()
                                        .enumerate()
                                        .max_by_key(|&(_, &i)| (chain[i], std::cmp::Reverse(i)))
                                        .map(|(pos, _)| pos)
                                        .unwrap_or(0)
                                } else {
                                    0
                                };
                                let i = ready_queue.swap_remove(pick_pos);
                                if tactic_only[i]
                                    && semantic.try_defer_tactic_module(
                                        &modules[i],
                                        lint_profiles[i],
                                        Some(&imports[i]),
                                        Some(&src_hashes[i]),
                                    )
                                {
                                    outcomes[i] = Some((
                                        heather_cli::semantic::ModuleOutcome {
                                            errors: Vec::new(),
                                            warnings: Vec::new(),
                                            replayed: false,
                                            replayed_items: 0,
                                            forced_items: 0,
                                            expected_refusals: 0,
                                            notices: Vec::new(),
                                        },
                                        false,
                                    ));
                                    done_flags[i] = true;
                                    total_done += 1;
                                    for &d in &dependents[i] {
                                        remaining_deps[d] -= 1;
                                        if remaining_deps[d] == 0 {
                                            ready_queue.push(d);
                                        }
                                    }
                                    while next_emit < n && outcomes[next_emit].is_some() {
                                        let (o, blk) = outcomes[next_emit].take().unwrap();
                                        emit_outcome(&modules[next_emit], o, blk);
                                        next_emit += 1;
                                    }
                                    continue;
                                }
                                let wave = (in_flight + ready_queue.len() + 1).min(max_module_workers);
                                let worker_kw = (total_budget / wave).max(1);
                                let worker_tw = (total_thm_budget / wave).max(1);
                                match semantic.prepare_parallel_resident(
                                    &mut elab,
                                    i,
                                    &modules[i],
                                    lint_profiles[i],
                                    Some(&imports[i]),
                                    Some(&src_hashes[i]),
                                    Some(&mut hot),
                                    worker_kw,
                                ) {
                                    heather_cli::semantic::ParallelPlan::Done(outcome) => {
                                        let blocked = semantic.blocked_by_import(&modules[i].name);
                                        outcomes[i] = Some((outcome, blocked));
                                        done_flags[i] = true;
                                        total_done += 1;
                                        for &d in &dependents[i] {
                                            remaining_deps[d] -= 1;
                                            if remaining_deps[d] == 0 {
                                                ready_queue.push(d);
                                            }
                                        }
                                        while next_emit < n && outcomes[next_emit].is_some() {
                                            let (o, blk) = outcomes[next_emit].take().unwrap();
                                            emit_outcome(&modules[next_emit], o, blk);
                                            next_emit += 1;
                                        }
                                    }
                                    heather_cli::semantic::ParallelPlan::Serial => {
                                        let outcome = semantic.check_resident(
                                            &mut elab,
                                            &modules[i],
                                            lint_profiles[i],
                                            Some(&imports[i]),
                                            Some(&src_hashes[i]),
                                            Some(&mut hot),
                                        );
                                        let blocked = semantic.blocked_by_import(&modules[i].name);
                                        outcomes[i] = Some((outcome, blocked));
                                        done_flags[i] = true;
                                        total_done += 1;
                                        for &d in &dependents[i] {
                                            remaining_deps[d] -= 1;
                                            if remaining_deps[d] == 0 {
                                                ready_queue.push(d);
                                            }
                                        }
                                        while next_emit < n && outcomes[next_emit].is_some() {
                                            let (o, blk) = outcomes[next_emit].take().unwrap();
                                            emit_outcome(&modules[next_emit], o, blk);
                                            next_emit += 1;
                                        }
                                    }
                                    heather_cli::semantic::ParallelPlan::Spawn(prepared) => {
                                        let prepared = prepared.with_theorem_workers(worker_tw);
                                        let tx = tx.clone();
                                        std::thread::Builder::new()
                                            .name("module-worker".into())
                                            .stack_size(heather_elab::DECODE_THREAD_STACK)
                                            .spawn_scoped(scope, move || {
                                                heather_elab::mark_thread_has_decode_stack();
                                                let done = std::panic::catch_unwind(
                                                    std::panic::AssertUnwindSafe(move || {
                                                        prepared.execute(collect_timings)
                                                    }),
                                                );
                                                let _ = tx.send(done);
                                            })
                                            .expect("spawn module worker");
                                        in_flight += 1;
                                    }
                                }
                            }
                            if total_done == n || in_flight == 0 {
                                break;
                            }
                            let done = match rx.recv().expect("module worker finished") {
                                Ok(done) => done,
                                Err(panic) => std::panic::resume_unwind(panic),
                            };
                            in_flight -= 1;
                            let idx = done.index;
                            let outcome = semantic.commit_parallel(done);
                            let blocked = semantic.blocked_by_import(&modules[idx].name);
                            outcomes[idx] = Some((outcome, blocked));
                            done_flags[idx] = true;
                            total_done += 1;
                            for &d in &dependents[idx] {
                                remaining_deps[d] -= 1;
                                if remaining_deps[d] == 0 {
                                    ready_queue.push(d);
                                }
                            }
                            while next_emit < n && outcomes[next_emit].is_some() {
                                let (o, blk) = outcomes[next_emit].take().unwrap();
                                emit_outcome(&modules[next_emit], o, blk);
                                next_emit += 1;
                            }
                        }
                    });
                } else {
                    let mut prefix_had_errors = false;
                    let mut serial_checked = 0usize;
                    for i in 0..n {
                        if done_flags[i] {
                            continue;
                        }
                        let m = &modules[i];
                        if tactic_only[i]
                            && semantic.try_defer_tactic_module(
                                m,
                                lint_profiles[i],
                                Some(&imports[i]),
                                Some(&src_hashes[i]),
                            )
                        {
                            outcomes[i] = Some((
                                heather_cli::semantic::ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings: Vec::new(),
                                    replayed: false,
                                    replayed_items: 0,
                                    forced_items: 0,
                                    expected_refusals: 0,
                                    notices: Vec::new(),
                                },
                                false,
                            ));
                            done_flags[i] = true;
                            while next_emit < n && outcomes[next_emit].is_some() {
                                let (o, blk) = outcomes[next_emit].take().unwrap();
                                emit_outcome(&modules[next_emit], o, blk);
                                next_emit += 1;
                            }
                            continue;
                        }
                        let outcome = semantic.check_resident(
                            &mut elab,
                            m,
                            lint_profiles[i],
                            Some(&imports[i]),
                            Some(&src_hashes[i]),
                            Some(&mut hot),
                        );
                        let blocked = semantic.blocked_by_import(&m.name);
                        if i + 1 < n {
                            if !outcome.warnings.is_empty() {
                                prefix_warnings.push((i, outcome.warnings.clone()));
                            }
                            if !outcome.errors.is_empty() || blocked {
                                prefix_had_errors = true;
                            }
                        }
                        outcomes[i] = Some((outcome, blocked));
                        done_flags[i] = true;
                        while next_emit < n && outcomes[next_emit].is_some() {
                            let (o, blk) = outcomes[next_emit].take().unwrap();
                            emit_outcome(&modules[next_emit], o, blk);
                            next_emit += 1;
                        }
                        serial_checked += 1;
                        if opts.deny_axioms && serial_checked % 8 == 0 {
                            semantic.trim_states(6, false);
                        }
                        if i + 2 == n
                            && n >= 8
                            && restored_prefix < n - 1
                            && !prefix_had_errors
                            && let Some(keys) = &deny_axioms_keys
                        {
                            semantic.trim_states(4, false);
                            let deps_snap = crate::native::NativeWorldSnapshot {
                                cache_scope: cache_scope.clone(),
                                freshness: opts.images,
                                modules: keys[..n - 1].to_vec(),
                                image: Arc::new(elab.semantic_image()),
                                session: semantic.snapshot_compact(2, false),
                                warnings: prefix_warnings.clone(),
                            };
                            self.native_worlds.lock().unwrap().insert_full(deps_snap);
                        }
                    }
                }
                {
                    let mut ph = self.prelude_hashes.lock().unwrap();
                    if ph.is_none() {
                        *ph = semantic.base_hashes();
                    }
                }
                semantic.export_hot(&mut hot, opts.review, opts.meaning_check);
                hot_dirty = true;
                elab_opt = Some(elab);
            }
            self.total_hot_hits
                .fetch_add(semantic.hot_hits() as u64, Ordering::Relaxed);

            if root_ok && opts.only.is_some() {
                let unmet = semantic.only_unmet();
                if !unmet.is_empty() {
                    root_ok = false;
                    failed = true;
                    report.error(
                        "check/only-unmet",
                        &format!(
                            "--only named {} that no module of the closure declares",
                            unmet.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "),
                        ),
                    );
                }
            }
            if root_ok && opts.deny_axioms
                && let Some(elab) = &elab_opt
            {
                let violations = elab.axiom_violations();
                if !violations.is_empty() {
                    root_ok = false;
                    failed = true;
                    for violation in violations {
                        let names = violation
                            .axioms
                            .iter()
                            .map(|a| a.axiom.as_str())
                            .collect::<Vec<_>>()
                            .join(", ");
                        report.error(
                            "check/forbidden-axiom",
                            &format!(
                                "`{}` depends on forbidden axiom{} {names}",
                                violation.target,
                                if violation.axioms.len() == 1 { "" } else { "s" },
                            ),
                        );
                    }
                }
            }

            let extra_checked = forced_kernel_checks
                .as_ref()
                .map_or(0, |a| a.load(Ordering::Relaxed));
            let cache_counts = match (&cache, before) {
                (Some(c), Some(before)) => {
                    let n = c.counts().since(&before);
                    Some(crate::report::CacheCounts {
                        kernel_checked: n.checked + extra_checked,
                        from_cache: n.hits,
                        modules_replayed: semantic.hits(),
                        relocated: semantic.relocated(),
                        vouched_whole: n.replay_hits,
                        resident: semantic.hot_hits(),
                        deferred_tactic_modules: semantic.deferred_tactic_modules(),
                    })
                }
                _ => None,
            };
            report.verdict(&crate::report::Verdict {
                path,
                ok: root_ok,
                only: opts.only.is_some() && !only_modules.iter().all(|m| checked_whole.contains(m)),
                forced_items,
                replayed_items: semantic.replayed_items(),
                expected_refusals: refusals_matched,
                cache: cache_counts,
                stale_images: opts.images == ImageFreshness::AcceptStale,
                decls: semantic
                    .only_statuses()
                    .into_iter()
                    .map(|(module, name, status)| (format!("{module}::{name}"), status.as_str()))
                    .collect(),
            });
        }

        drop(run_scope);
        if let Some(dest) = &opts.timings {
            let resolved_dest = match dest {
                stats::Dest::File(p) => stats::Dest::File(resolve_in(cwd, p)),
                stats::Dest::Stderr => stats::Dest::Stderr,
            };
            if let Err(e) = stats::dump(&resolved_dest, &stats::take_rows()) {
                report.notice(&format!("timings: could not write: {e}"));
            }
        }
        if hot_dirty {
            let mut scopes = self.hot_by_scope.lock().unwrap();
            scopes.entry(cache_scope.clone()).or_default().merge_from(hot);
        }
        if let (Some(c), Some(key)) = (&cache, &cache_scope) {
            let mut cache_err = Vec::new();
            self.save_cached_store(&cache_dir, key, c, &mut cache_err);
            if !cache_err.is_empty() {
                report.notice(String::from_utf8_lossy(&cache_err).trim_end());
            }
        }
        if failed { 1 } else { 0 }
    }
}

fn resolve_in(cwd: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        cwd.join(path)
    }
}

fn display_path_in(module_path: &Path, root_path: &Path, root_arg: &str) -> String {
    match root_path.canonicalize() {
        Ok(c) if c == module_path => root_arg.to_string(),
        Ok(c) if c.is_dir() => match module_path.strip_prefix(&c) {
            Ok(rel) => Path::new(root_arg).join(rel).display().to_string(),
            Err(_) => module_path.display().to_string(),
        },
        _ => module_path.display().to_string(),
    }
}

// ---------------------------------------------------------------------------
// Wire framing (length-prefixed binary over Unix domain sockets)
// ---------------------------------------------------------------------------

fn write_u32(w: &mut impl Write, v: u32) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn read_u32(r: &mut impl Read) -> std::io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn write_bytes(w: &mut impl Write, b: &[u8]) -> std::io::Result<()> {
    write_u32(w, b.len() as u32)?;
    w.write_all(b)
}

fn read_bytes(r: &mut impl Read) -> std::io::Result<Vec<u8>> {
    let len = read_u32(r)? as usize;
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    Ok(buf)
}

fn write_str(w: &mut impl Write, s: &str) -> std::io::Result<()> {
    write_bytes(w, s.as_bytes())
}

fn read_str(r: &mut impl Read) -> std::io::Result<String> {
    let bytes = read_bytes(r)?;
    String::from_utf8(bytes).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

fn write_response(w: &mut impl Write, code: u8, stdout: &str, stderr: &str) -> std::io::Result<()> {
    w.write_all(MAGIC)?;
    w.write_all(&[code])?;
    write_str(w, stdout)?;
    write_str(w, stderr)?;
    w.flush()
}

fn read_response(r: &mut impl Read) -> std::io::Result<(u8, String, String)> {
    let mut magic = [0u8; 5];
    r.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "invalid daemon response magic",
        ));
    }
    let mut code = [0u8; 1];
    r.read_exact(&mut code)?;
    let stdout = read_str(r)?;
    let stderr = read_str(r)?;
    Ok((code[0], stdout, stderr))
}

const EXIT_INTERNAL_PANIC: u8 = 101;

fn panic_payload_message(payload: &(dyn std::any::Any + Send)) -> &str {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.as_str()
    } else {
        "unknown panic"
    }
}

fn panic_error_response(payload: &(dyn std::any::Any + Send)) -> (u8, String, String) {
    let msg = panic_payload_message(payload);
    (
        EXIT_INTERNAL_PANIC,
        String::new(),
        format!("internal error: daemon worker panicked: {msg}\n"),
    )
}

fn run_request_catching_panic<F>(f: F) -> (u8, String, String)
where
    F: FnOnce() -> (u8, String, String),
{
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(resp) => resp,
        Err(panic) => panic_error_response(&*panic),
    }
}

// ---------------------------------------------------------------------------
// `heather daemon` server + client (Unix domain sockets)
// ---------------------------------------------------------------------------

#[cfg(unix)]
struct SocketGuard(PathBuf);

#[cfg(unix)]
impl Drop for SocketGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Entry point for `heather daemon [--socket <path>] [--idle-secs <n>] [status | stop]`.
pub fn run_daemon(args: &[String]) -> ExitCode {
    if let Some((sub, rest)) = args.split_first() {
        if sub == "status" {
            return client_status(rest);
        }
        if sub == "stop" {
            return client_stop(rest);
        }
    }
    #[cfg(not(unix))]
    {
        let _ = args;
        eprintln!("daemon: Unix domain sockets are required for `heather daemon`");
        ExitCode::from(2)
    }
    #[cfg(unix)]
    serve_unix(args)
}

#[cfg(unix)]
fn serve_unix(args: &[String]) -> ExitCode {
    use std::os::unix::net::{UnixListener, UnixStream};

    let stderr_color = color::stderr_enabled();
    let mut socket: Option<PathBuf> = None;
    let mut idle_secs: u64 = DEFAULT_IDLE_SECS;
    let mut quiet = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if let Some(s) = a.strip_prefix("--socket=") {
            socket = Some(PathBuf::from(s));
        } else if a == "--socket" {
            let Some(next) = it.next() else {
                eprintln!("{}: `--socket` needs a path", color::error_label(stderr_color));
                return ExitCode::from(2);
            };
            socket = Some(PathBuf::from(next));
        } else if let Some(s) = a.strip_prefix("--idle-secs=") {
            match s.parse::<u64>() {
                Ok(n) => idle_secs = n,
                Err(_) => {
                    eprintln!("{}: `--idle-secs` needs an integer", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
            }
        } else if a == "--idle-secs" {
            match it.next().and_then(|s| s.parse::<u64>().ok()) {
                Some(n) => idle_secs = n,
                None => {
                    eprintln!("{}: `--idle-secs` needs an integer", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
            }
        } else if a == "--quiet" {
            quiet = true;
        } else {
            eprintln!("{}: unknown option `{a}`", color::error_label(stderr_color));
            return ExitCode::from(2);
        }
    }
    let socket_path = socket.unwrap_or_else(default_socket_path);
    if socket_path.exists() {
        if UnixStream::connect(&socket_path).is_ok() {
            if !quiet {
                eprintln!(
                    "{}: daemon is already running at {}",
                    color::error_label(stderr_color),
                    socket_path.display()
                );
            }
            return ExitCode::from(if quiet { 0 } else { 2 });
        }
        let _ = std::fs::remove_file(&socket_path);
    }
    if let Some(parent) = socket_path.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = std::fs::create_dir_all(parent);
    }

    let state = match ResidentState::new() {
        Ok(s) => Arc::new(s),
        Err(msg) => {
            eprintln!("{}: {msg}", color::internal_error_label(stderr_color));
            return ExitCode::from(2);
        }
    };

    let listener = match UnixListener::bind(&socket_path) {
        Ok(l) => l,
        Err(e) if quiet && e.kind() == std::io::ErrorKind::AddrInUse && UnixStream::connect(&socket_path).is_ok() => {
            // Another concurrent auto-spawned daemon bound the socket first.
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            eprintln!(
                "{}: cannot bind {}: {e}",
                color::error_label(stderr_color),
                socket_path.display()
            );
            return ExitCode::from(2);
        }
    };
    let _guard = SocketGuard(socket_path.clone());
    if !quiet {
        eprintln!("heather daemon listening on {}", socket_path.display());
    }

    // Bounded concurrent client worker tracking (serves parallel clients such
    // as `tests/library.rs` / `tests/native_linked.rs` concurrently on shared
    // RAM state while capping live Elaborator forks to keep RSS bounded).
    let max_workers = if let Ok(w) = std::env::var("HEATHER_DAEMON_WORKERS")
        && let Ok(n) = w.parse::<usize>()
        && n > 0
    {
        n.clamp(1, 8)
    } else if caller_has_tight_rlimits() {
        1
    } else {
        std::thread::available_parallelism()
            .map_or(2, |n| n.get())
            .clamp(2, 6)
    };
    let soft_rss_bytes: u64 = std::env::var("HEATHER_DAEMON_SOFT_RSS_MB")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .map(|mb| mb.saturating_mul(1024 * 1024))
        .unwrap_or(4096 * 1024 * 1024);
    let fast_workers = if caller_has_tight_rlimits() { 1 } else { 2 };
    struct DaemonJob {
        req: u8,
        cwd: String,
        args: Vec<String>,
        colors: [u8; 2],
        stream: UnixStream,
        dedupe_key: Option<String>,
        retry_fast_lane: bool,
    }
    struct FastPoolState {
        queue: std::collections::VecDeque<DaemonJob>,
        active: usize,
        closed: bool,
    }
    struct HeavyPoolState {
        queue: HeavyQueue<DaemonJob>,
        active: usize,
        active_native: usize,
        closed: bool,
    }
    let fast_pool = Arc::new((
        Mutex::new(FastPoolState {
            queue: std::collections::VecDeque::new(),
            active: 0,
            closed: false,
        }),
        Condvar::new(),
    ));
    let heavy_pool = Arc::new((
        Mutex::new(HeavyPoolState {
            queue: HeavyQueue::new(),
            active: 0,
            active_native: 0,
            closed: false,
        }),
        Condvar::new(),
    ));

    // Zero-latency idle watchdog: main thread blocks directly in `accept()`;
    // watchdog sleeps 10s at a time and sends REQ_STOP if idle past timeout.
    let last_activity = Arc::new(Mutex::new(Instant::now()));
    let shutting_down = Arc::new(AtomicBool::new(false));
    if idle_secs > 0 {
        let last = Arc::clone(&last_activity);
        let stop_flag = Arc::clone(&shutting_down);
        let fast_watch = Arc::clone(&fast_pool);
        let heavy_watch = Arc::clone(&heavy_pool);
        let sock = socket_path.clone();
        let timeout = Duration::from_secs(idle_secs);
        std::thread::spawn(move || {
            while !stop_flag.load(Ordering::Relaxed) {
                std::thread::sleep(Duration::from_secs(10));
                if stop_flag.load(Ordering::Relaxed) {
                    break;
                }
                let fast_busy = {
                    let st = fast_watch.0.lock().unwrap();
                    st.active > 0 || !st.queue.is_empty()
                };
                let heavy_busy = {
                    let st = heavy_watch.0.lock().unwrap();
                    st.active > 0 || !st.queue.is_empty()
                };
                let elapsed = last.lock().unwrap().elapsed();
                if !fast_busy && !heavy_busy && elapsed >= timeout {
                    if let Ok(mut stream) = UnixStream::connect(&sock) {
                        let _ = stream.write_all(MAGIC);
                        let _ = stream.write_all(&[REQ_STOP]);
                        let _ = stream.flush();
                    }
                    break;
                }
            }
        });
    }

    // Fast-lane worker pool: serves zero-`Elaborator` vouched replay hits for
    // `compile-x86`, `write-elf`, and `compile-owned` in ~3ms without stalling
    // behind multi-second elaborations or refusals on the heavy pool. Any miss
    // is handed off immediately to the heavy pool's `native` queue.
    let mut fast_handles = Vec::with_capacity(fast_workers);
    for worker_id in 0..fast_workers {
        let fast_w = Arc::clone(&fast_pool);
        let heavy_w = Arc::clone(&heavy_pool);
        let state_w = Arc::clone(&state);
        let last_w = Arc::clone(&last_activity);
        let handle = std::thread::Builder::new()
            .name(format!("daemon-fast-{worker_id}"))
            .stack_size(4 * 1024 * 1024)
            .spawn(move || loop {
                let job = {
                    let (lock, cvar) = &*fast_w;
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    while st.queue.is_empty() && !st.closed {
                        st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                    }
                    match st.queue.pop_front() {
                        Some(job) => {
                            st.active += 1;
                            job
                        }
                        None => break,
                    }
                };
                struct FastActiveGuard<'a>(&'a (Mutex<FastPoolState>, Condvar));
                impl Drop for FastActiveGuard<'_> {
                    fn drop(&mut self) {
                        let (lock, cvar) = self.0;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        st.active = st.active.saturating_sub(1);
                        cvar.notify_all();
                    }
                }
                let _active_guard = FastActiveGuard(&fast_w);
                let probe = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    state_w.try_vouched_native(job.req, Path::new(&job.cwd), &job.args)
                }));
                match probe {
                    Ok(Some((code, stdout, stderr))) => {
                        let mut stream = job.stream;
                        *last_w.lock().unwrap_or_else(|e| e.into_inner()) = Instant::now();
                        let _ = write_response(&mut stream, code, &stdout, &stderr);
                    }
                    Ok(None) => {
                        let (lock, cvar) = &*heavy_w;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        let key = job.dedupe_key.clone();
                        st.queue.push_native(job, key);
                        cvar.notify_one();
                    }
                    Err(panic) => {
                        let mut stream = job.stream;
                        *last_w.lock().unwrap_or_else(|e| e.into_inner()) = Instant::now();
                        let (code, stdout, stderr) = panic_error_response(&*panic);
                        let _ = write_response(&mut stream, code, &stdout, &stderr);
                    }
                }
            })
            .expect("spawn daemon fast-lane worker");
        fast_handles.push(handle);
    }

    // Persistent fixed-size heavy worker pool: reusing `max_workers` threads
    // across all elaborating requests avoids abandoned per-thread mimalloc
    // segments and repeated `DecodeWorker` churn while prioritizing lightweight
    // `REQ_CHECK` / `REQ_EVAL` requests ahead of heavy native misses.
    let mut worker_handles = Vec::with_capacity(max_workers);
    for worker_id in 0..max_workers {
        let pool_w = Arc::clone(&heavy_pool);
        let state_w = Arc::clone(&state);
        let last_w = Arc::clone(&last_activity);
        let handle = std::thread::Builder::new()
            .name(format!("daemon-worker-{worker_id}"))
            .stack_size(heather_elab::DECODE_THREAD_STACK)
            .spawn(move || loop {
                heather_elab::mark_thread_has_decode_stack();
                let (job, active_key, is_native) = {
                    let (lock, cvar) = &*pool_w;
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    loop {
                        let rss = current_vm_stats().map(|(rss, _)| rss);
                        let native_cap = native_concurrency_limit(max_workers, soft_rss_bytes, rss);
                        let allow_native = st.active_native < native_cap;
                        if let Some((mut job, key, waited_for_dup, is_native)) =
                            st.queue.pop_ready_with_native_limit(allow_native)
                        {
                            if waited_for_dup {
                                job.retry_fast_lane = true;
                            }
                            st.active += 1;
                            if is_native {
                                st.active_native += 1;
                            }
                            break (job, key, is_native);
                        }
                        if st.closed && st.queue.is_empty() {
                            return;
                        }
                        st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                    }
                };
                struct HeavyActiveGuard<'a> {
                    pool: &'a (Mutex<HeavyPoolState>, Condvar),
                    active_key: Option<String>,
                    is_native: bool,
                }
                impl Drop for HeavyActiveGuard<'_> {
                    fn drop(&mut self) {
                        // Reset thread-local timing/COW collectors before this pooled
                        // worker handles another request so `--timings` on one request
                        // never leaks instrumentation or accumulated rows into later ones.
                        stats::disable();
                        let _ = stats::take_rows();
                        let _ = stats::take_cow_sites();
                        stats::reset_kernel_ns();
                        let (lock, cvar) = self.pool;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        st.queue.finish_native(self.active_key.as_deref());
                        st.active = st.active.saturating_sub(1);
                        if self.is_native {
                            st.active_native = st.active_native.saturating_sub(1);
                        }
                        cvar.notify_all();
                    }
                }
                let _active_guard = HeavyActiveGuard {
                    pool: &pool_w,
                    active_key,
                    is_native,
                };
                let DaemonJob { req, cwd, args, colors, mut stream, retry_fast_lane, .. } = job;
                let (code, stdout, stderr) = run_request_catching_panic(|| match req {
                    REQ_CHECK => {
                        let (code, stdout, stderr, _) = state_w.run_check(
                            Path::new(&cwd),
                            &args,
                            colors[0] != 0,
                            colors[1] != 0,
                        );
                        (code, stdout, stderr)
                    }
                    _ => {
                        if retry_fast_lane
                            && let Some(resp) = state_w.try_vouched_native(req, Path::new(&cwd), &args)
                        {
                            resp
                        } else {
                            // Shed cached `HotCache` / older world states before starting a
                            // heavy native world load so transitions (e.g. library.rs ->
                            // native_owned.rs) never stack both working sets in RAM.
                            state_w.maybe_trim_memory(soft_rss_bytes);
                            state_w.run_native(req, Path::new(&cwd), &args)
                        }
                    }
                });
                *last_w.lock().unwrap_or_else(|e| e.into_inner()) = Instant::now();
                let _ = write_response(&mut stream, code, &stdout, &stderr);
                let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    state_w.maybe_trim_memory(soft_rss_bytes);
                }));
            })
            .expect("spawn daemon worker");
        worker_handles.push(handle);
    }

    for incoming in listener.incoming() {
        let mut stream = match incoming {
            Ok(s) => s,
            Err(_) => continue,
        };
        *last_activity.lock().unwrap() = Instant::now();
        let mut magic = [0u8; 5];
        if stream.read_exact(&mut magic).is_err() || &magic != MAGIC {
            continue;
        }
        let mut kind = [0u8; 1];
        if stream.read_exact(&mut kind).is_err() {
            continue;
        }
        match kind[0] {
            REQ_STATUS => {
                let line = format!("{}\n", state.status_line());
                let _ = write_response(&mut stream, 0, &line, "");
            }
            REQ_STOP => {
                let _ = write_response(&mut stream, 0, "stopped\n", "");
                shutting_down.store(true, Ordering::Relaxed);
                break;
            }
            req @ (REQ_CHECK | REQ_COMPILE_X86 | REQ_WRITE_ELF | REQ_REFLECT | REQ_COMPILE_OWNED | REQ_EVAL) => {
                let Ok(client_stamp) = read_str(&mut stream) else { continue };
                let Ok(cwd_str) = read_str(&mut stream) else { continue };
                let mut colors = [0u8; 2];
                if stream.read_exact(&mut colors).is_err() {
                    continue;
                }
                let Ok(argc) = read_u32(&mut stream) else { continue };
                let mut req_args = Vec::with_capacity(argc as usize);
                let mut ok = true;
                for _ in 0..argc {
                    match read_str(&mut stream) {
                        Ok(a) => req_args.push(a),
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                if client_stamp != state.stamp {
                    let _ = write_response(&mut stream, EXIT_STALE_BINARY, "", "");
                    shutting_down.store(true, Ordering::Relaxed);
                    break;
                }
                let dedupe_key = native_dedupe_key(req, &cwd_str, &req_args);
                let job = DaemonJob {
                    req,
                    cwd: cwd_str,
                    args: req_args,
                    colors,
                    stream,
                    dedupe_key,
                    retry_fast_lane: false,
                };
                match req {
                    REQ_COMPILE_X86 | REQ_WRITE_ELF | REQ_COMPILE_OWNED => {
                        let (lock, cvar) = &*fast_pool;
                        let mut st = lock.lock().unwrap();
                        st.queue.push_back(job);
                        cvar.notify_one();
                    }
                    REQ_CHECK => {
                        let (lock, cvar) = &*heavy_pool;
                        let mut st = lock.lock().unwrap();
                        st.queue.push_check(job);
                        cvar.notify_one();
                    }
                    _ => {
                        let (lock, cvar) = &*heavy_pool;
                        let mut st = lock.lock().unwrap();
                        let key = job.dedupe_key.clone();
                        st.queue.push_native(job, key);
                        cvar.notify_one();
                    }
                }
            }
            _ => {}
        }
    }
    // Drain fast-lane workers first so any fast-lane misses finish enqueueing
    // onto `heavy_pool` before `heavy_pool` closes.
    {
        let (lock, cvar) = &*fast_pool;
        let mut st = lock.lock().unwrap();
        st.closed = true;
        cvar.notify_all();
    }
    for handle in fast_handles {
        let _ = handle.join();
    }
    {
        let (lock, cvar) = &*heavy_pool;
        let mut st = lock.lock().unwrap();
        st.closed = true;
        cvar.notify_all();
    }
    for handle in worker_handles {
        let _ = handle.join();
    }
    ExitCode::SUCCESS
}

/// Compute a conservative single-flight deduplication key for concurrent
/// identical native certification requests (e.g. multiple `compile-owned` calls
/// compiling the same `(file, function, budget)` with different `--arg`s).
/// Returns `None` when the request cannot be safely deduplicated (e.g. missing
/// cache, `--no-certify`, or `--timings`).
fn native_dedupe_key(req: u8, cwd: &str, args: &[String]) -> Option<String> {
    if !matches!(req, REQ_COMPILE_OWNED | REQ_WRITE_ELF | REQ_COMPILE_X86) {
        return None;
    }
    let cwd_path = Path::new(cwd);
    let mut positional: Vec<&str> = Vec::new();
    let mut cache_dir: Option<String> = None;
    let mut has_cache = false;
    let mut accept_stale = false;
    let mut stack = String::new();
    let mut symbol = String::new();
    let mut entries: Vec<String> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--no-certify" => return None,
            "--timings" | "--item-timings" => return None,
            _ if a.starts_with("--timings=") || a.starts_with("--item-timings=") => return None,
            "--cache" => has_cache = true,
            "--accept-stale-images" => accept_stale = true,
            "--cache-dir" => {
                has_cache = true;
                let v = it.next()?;
                cache_dir = Some(resolve_in(cwd_path, Path::new(v)).display().to_string());
            }
            "--stack" => {
                stack = it.next()?.clone();
            }
            "--symbol" => {
                symbol = it.next()?.clone();
            }
            "--entry" => {
                entries.push(it.next()?.clone());
            }
            "-o" | "--elf" | "--asm" | "--arg" | "-L" | "--kernel-workers" | "--world" | "--support-dir" | "--socket" => {
                let _ = it.next();
            }
            "--" => break,
            _ if a.starts_with('-') => {}
            _ => positional.push(a.as_str()),
        }
    }
    if !has_cache || positional.is_empty() {
        return None;
    }
    let src = resolve_in(cwd_path, Path::new(positional[0]));
    let src_key = src.canonicalize().unwrap_or(src).display().to_string();
    let cache_key = cache_dir.unwrap_or_else(|| resolve_in(cwd_path, &heather_cache::default_dir()).display().to_string());
    let fresh = if accept_stale { "stale" } else { "exact" };
    match req {
        REQ_COMPILE_OWNED => {
            let func = *positional.get(1)?;
            Some(format!("owned|{fresh}|{cache_key}|{src_key}|{func}|{stack}"))
        }
        REQ_WRITE_ELF => {
            let sym = positional.get(1).copied().unwrap_or("main::source");
            Some(format!("elf|{fresh}|{cache_key}|{src_key}|{sym}|{stack}"))
        }
        REQ_COMPILE_X86 => {
            let func = *positional.get(1)?;
            Some(format!("x86|{fresh}|{cache_key}|{src_key}|{func}|{symbol}|{stack}|{}", entries.join(",")))
        }
        _ => None,
    }
}

struct NativeQueueItem<T> {
    item: T,
    dedupe_key: Option<String>,
    waited_for_dup: bool,
}

/// Priority queue for the heavy daemon worker pool: favors lightweight
/// `REQ_CHECK` / `REQ_EVAL` jobs ahead of heavy native compilations while
/// capping consecutive check pops at 3 so native jobs never starve, and
/// single-flight deduplicates concurrent identical native certifications so
/// sibling calls wait for the first to mint its voucher rather than checking
/// the same certificate twice in parallel.
struct HeavyQueue<T> {
    check: std::collections::VecDeque<T>,
    native: std::collections::VecDeque<NativeQueueItem<T>>,
    in_flight: HashSet<String>,
    consecutive_checks: usize,
}

impl<T> HeavyQueue<T> {
    fn new() -> Self {
        Self {
            check: std::collections::VecDeque::new(),
            native: std::collections::VecDeque::new(),
            in_flight: HashSet::new(),
            consecutive_checks: 0,
        }
    }

    fn push_check(&mut self, item: T) {
        self.check.push_back(item);
    }

    fn push_native(&mut self, item: T, dedupe_key: Option<String>) {
        self.native.push_back(NativeQueueItem {
            item,
            dedupe_key,
            waited_for_dup: false,
        });
    }

    fn is_empty(&self) -> bool {
        self.check.is_empty() && self.native.is_empty()
    }

    fn finish_native(&mut self, dedupe_key: Option<&str>) {
        if let Some(k) = dedupe_key {
            self.in_flight.remove(k);
        }
    }

    fn pop_ready_native(&mut self) -> Option<(T, Option<String>, bool)> {
        let mut ready_pos = None;
        for (i, entry) in self.native.iter_mut().enumerate() {
            if let Some(k) = &entry.dedupe_key
                && self.in_flight.contains(k)
            {
                entry.waited_for_dup = true;
                continue;
            }
            ready_pos = Some(i);
            break;
        }
        let pos = ready_pos?;
        let entry = self.native.remove(pos)?;
        if let Some(k) = &entry.dedupe_key {
            self.in_flight.insert(k.clone());
        }
        Some((entry.item, entry.dedupe_key, entry.waited_for_dup))
    }

    #[cfg(test)]
    fn pop_ready(&mut self) -> Option<(T, Option<String>, bool)> {
        self.pop_ready_with_native_limit(true)
            .map(|(item, key, waited, _)| (item, key, waited))
    }

    fn pop_ready_with_native_limit(&mut self, allow_native: bool) -> Option<(T, Option<String>, bool, bool)> {
        if !self.check.is_empty() && (!allow_native || self.native.is_empty() || self.consecutive_checks < 3) {
            self.consecutive_checks += 1;
            return self.check.pop_front().map(|item| (item, None, false, false));
        }
        if allow_native && let Some((item, key, waited)) = self.pop_ready_native() {
            self.consecutive_checks = 0;
            return Some((item, key, waited, true));
        }
        if let Some(item) = self.check.pop_front() {
            self.consecutive_checks = 0;
            return Some((item, None, false, false));
        }
        None
    }
}

/// Dynamic cap on concurrent heavy native jobs inside the resident daemon:
/// on small hosts (`soft_rss_bytes <= 5 GiB`), cap to at most 2 concurrent
/// cold native certifications (never 3, which stacks ~9-10 GiB RSS and hits the
/// 18 GiB address-space rail) and drop to 1 once RSS passes 75% of soft RSS;
/// on larger hosts, run up to `max_workers` and drop to 1 once RSS >= soft RSS.
/// Lightweight `REQ_CHECK` jobs and `fast_pool` vouched hits are unaffected.
fn native_concurrency_limit(max_workers: usize, soft_rss_bytes: u64, current_rss_bytes: Option<u64>) -> usize {
    let small_host = soft_rss_bytes <= 5120 * 1024 * 1024;
    let base_cap = if small_host { max_workers.min(2) } else { max_workers };
    let Some(rss) = current_rss_bytes else {
        return base_cap.max(1);
    };
    let throttle_at = if small_host {
        soft_rss_bytes.saturating_mul(3) / 4
    } else {
        soft_rss_bytes
    };
    if rss >= throttle_at {
        1
    } else {
        base_cap.max(1)
    }
}

#[cfg(unix)]
fn spawn_background_daemon(socket: &Path) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| format!("cannot locate heather binary: {e}"))?;
    let mut cmd = Command::new(exe);
    cmd.arg("daemon")
        .arg("--quiet")
        .arg("--socket")
        .arg(socket)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    cmd.spawn().map_err(|e| format!("cannot start heather daemon: {e}"))?;
    Ok(())
}

#[cfg(unix)]
fn connect_or_spawn(
    socket: &Path,
    allow_railed_spawn: bool,
) -> Result<std::os::unix::net::UnixStream, String> {
    use std::os::unix::net::UnixStream;
    if let Ok(stream) = UnixStream::connect(socket) {
        return Ok(stream);
    }
    if !allow_railed_spawn && caller_has_tight_rlimits() {
        return Err("skipping implicit daemon spawn under tight resource limits".to_string());
    }
    spawn_background_daemon(socket)?;
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if let Ok(stream) = UnixStream::connect(socket) {
            return Ok(stream);
        }
        if Instant::now() >= deadline {
            return Err(format!("timed out waiting for heather daemon on {}", socket.display()));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

#[cfg(unix)]
fn send_request(
    stream: &mut std::os::unix::net::UnixStream,
    req: u8,
    stamp: &str,
    cwd: &str,
    stdout_color: bool,
    stderr_color: bool,
    args: &[String],
) -> std::io::Result<(u8, String, String)> {
    let mut buf = Vec::with_capacity(256);
    buf.extend_from_slice(MAGIC);
    buf.push(req);
    write_str(&mut buf, stamp)?;
    write_str(&mut buf, cwd)?;
    buf.push(u8::from(stdout_color));
    buf.push(u8::from(stderr_color));
    write_u32(&mut buf, args.len() as u32)?;
    for a in args {
        write_str(&mut buf, a)?;
    }
    stream.write_all(&buf)?;
    stream.flush()?;
    read_response(stream)
}

fn client_request(
    socket: &Path,
    req: u8,
    args: &[String],
    explicit: bool,
    allow_railed_spawn: bool,
) -> Option<ExitCode> {
    #[cfg(not(unix))]
    {
        let _ = (socket, req, args, allow_railed_spawn);
        if explicit {
            eprintln!("daemon: Unix domain sockets are required for `--daemon`");
            Some(ExitCode::from(2))
        } else {
            None
        }
    }
    #[cfg(unix)]
    {
        let stdout_color = color::stdout_enabled();
        let stderr_color = color::stderr_enabled();
        let cwd = match std::env::current_dir() {
            Ok(d) => d.display().to_string(),
            Err(e) => {
                if explicit {
                    eprintln!("{}: cannot read current directory: {e}", color::error_label(stderr_color));
                    return Some(ExitCode::from(2));
                }
                return None;
            }
        };
        let stamp = binary_stamp();
        for attempt in 0..2 {
            let mut stream = match connect_or_spawn(socket, allow_railed_spawn) {
                Ok(s) => s,
                Err(msg) => {
                    if explicit {
                        eprintln!("{}: {msg}", color::error_label(stderr_color));
                        return Some(ExitCode::from(2));
                    }
                    // Implicit default daemon could not bind/connect (e.g. restricted sandbox):
                    // fall back transparently to local in-process check.
                    return None;
                }
            };
            match send_request(&mut stream, req, &stamp, &cwd, stdout_color, stderr_color, args) {
                Ok((EXIT_STALE_BINARY, _, _)) if attempt == 0 => {
                    // Old daemon noticed binary mismatch and is exiting; wait briefly for socket unlink.
                    let deadline = Instant::now() + Duration::from_secs(2);
                    while socket.exists() && Instant::now() < deadline {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    continue;
                }
                Ok((code, out, err)) => {
                    if !out.is_empty() {
                        let _ = std::io::stdout().write_all(out.as_bytes());
                        let _ = std::io::stdout().flush();
                    }
                    if !err.is_empty() {
                        let _ = std::io::stderr().write_all(err.as_bytes());
                        let _ = std::io::stderr().flush();
                    }
                    return Some(ExitCode::from(code));
                }
                Err(_) if attempt == 0 => {
                    // Daemon died mid-connect; retry once and auto-spawn.
                    let _ = std::fs::remove_file(socket);
                    continue;
                }
                Err(e) => {
                    if explicit {
                        eprintln!("{}: daemon communication failed: {e}", color::error_label(stderr_color));
                        return Some(ExitCode::from(2));
                    }
                    return None;
                }
            }
        }
        if explicit { Some(ExitCode::from(2)) } else { None }
    }
}

fn client_status(args: &[String]) -> ExitCode {
    #[cfg(not(unix))]
    {
        let _ = args;
        eprintln!("daemon: Unix domain sockets are required");
        ExitCode::from(2)
    }
    #[cfg(unix)]
    {
        use std::os::unix::net::UnixStream;
        let stderr_color = color::stderr_enabled();
        let socket = match parse_socket_opt(args) {
            Ok(s) => s,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        };
        let mut stream = match UnixStream::connect(&socket) {
            Ok(s) => s,
            Err(_) => {
                println!("not running ({})", socket.display());
                return ExitCode::from(1);
            }
        };
        if stream.write_all(MAGIC).is_err()
            || stream.write_all(&[REQ_STATUS]).is_err()
            || stream.flush().is_err()
        {
            println!("not running ({})", socket.display());
            return ExitCode::from(1);
        }
        match read_response(&mut stream) {
            Ok((code, out, err)) => {
                print!("{out}");
                eprint!("{err}");
                ExitCode::from(code)
            }
            Err(_) => {
                println!("not running ({})", socket.display());
                ExitCode::from(1)
            }
        }
    }
}

fn client_stop(args: &[String]) -> ExitCode {
    #[cfg(not(unix))]
    {
        let _ = args;
        eprintln!("daemon: Unix domain sockets are required");
        ExitCode::from(2)
    }
    #[cfg(unix)]
    {
        use std::os::unix::net::UnixStream;
        let stderr_color = color::stderr_enabled();
        let socket = match parse_socket_opt(args) {
            Ok(s) => s,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        };
        let mut stream = match UnixStream::connect(&socket) {
            Ok(s) => s,
            Err(_) => {
                println!("not running ({})", socket.display());
                return ExitCode::SUCCESS;
            }
        };
        let _ = stream.write_all(MAGIC);
        let _ = stream.write_all(&[REQ_STOP]);
        let _ = stream.flush();
        match read_response(&mut stream) {
            Ok((code, out, err)) => {
                print!("{out}");
                eprint!("{err}");
                ExitCode::from(code)
            }
            Err(_) => ExitCode::SUCCESS,
        }
    }
}

// ---------------------------------------------------------------------------
// `heather watch` — in-process resident watch loop
// ---------------------------------------------------------------------------

type FileStamp = Option<(SystemTime, u64)>;

fn file_stamp(path: &Path) -> FileStamp {
    let meta = std::fs::metadata(path).ok()?;
    let mtime = meta.modified().ok()?;
    Some((mtime, meta.len()))
}

pub fn run_watch(args: &[String]) -> ExitCode {
    let stdout_color = color::stdout_enabled();
    let stderr_color = color::stderr_enabled();
    let mut interval_ms: u64 = 100;
    let mut check_args = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if let Some(s) = a.strip_prefix("--interval-ms=") {
            match s.parse::<u64>() {
                Ok(n) if n > 0 => interval_ms = n,
                _ => {
                    eprintln!("{}: `--interval-ms` needs a positive integer", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
            }
            i += 1;
            continue;
        }
        if a == "--interval-ms" {
            match args.get(i + 1).and_then(|s| s.parse::<u64>().ok()) {
                Some(n) if n > 0 => {
                    interval_ms = n;
                    i += 2;
                    continue;
                }
                _ => {
                    eprintln!("{}: `--interval-ms` needs a positive integer", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
            }
        }
        check_args.push(a.clone());
        i += 1;
    }

    let cwd = match std::env::current_dir() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{}: cannot read current directory: {e}", color::error_label(stderr_color));
            return ExitCode::from(2);
        }
    };
    let state = match ResidentState::new() {
        Ok(s) => s,
        Err(msg) => {
            eprintln!("{}: {msg}", color::internal_error_label(stderr_color));
            return ExitCode::from(2);
        }
    };

    let mut stamps: HashMap<PathBuf, FileStamp> = HashMap::new();
    let poll = Duration::from_millis(interval_ms);
    loop {
        let t0 = Instant::now();
        let (code, out, err, watched) = state.run_check(&cwd, &check_args, stdout_color, stderr_color);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if !out.is_empty() {
            print!("{out}");
        }
        if !err.is_empty() {
            eprint!("{err}");
        }
        if code == 2 && watched.is_empty() {
            return ExitCode::from(2);
        }
        eprintln!(
            "[watch] finished in {elapsed_ms:.1} ms — watching {} file{} (Ctrl-C to stop)",
            watched.len(),
            if watched.len() == 1 { "" } else { "s" }
        );
        stamps.clear();
        for p in watched {
            stamps.insert(p.clone(), file_stamp(&p));
        }
        loop {
            std::thread::sleep(poll);
            let changed = stamps.iter().any(|(p, prev)| file_stamp(p) != *prev);
            if changed {
                // Brief debounce so atomic editor save-and-rename settles.
                std::thread::sleep(Duration::from_millis(20));
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::parse_tight_rlimits;

    // A native command given a resource rail runs locally, even where a
    // daemon is asked for: the daemon refused `--limits` as an unknown
    // option, which failed every `scripts/linked` compile while one ran.
    #[test]
    fn a_native_command_with_limits_runs_locally() {
        for limits in [&["--limits", "dev"][..], &["--limits=dev,cpu=60"]] {
            for (command, req) in [("compile-x86", super::REQ_COMPILE_X86), ("write-elf", super::REQ_WRITE_ELF), ("reflect", super::REQ_REFLECT), ("compile-owned", super::REQ_COMPILE_OWNED), ("eval", super::REQ_EVAL)] {
                let args: Vec<String> = ["m.hthr", "f", "--daemon"].iter().chain(limits).map(|a| a.to_string()).collect();
                assert!(super::try_native_client_fast_path(command, req, &args).is_none(), "{args:?}");
            }
        }
    }

    #[test]
    fn parse_tight_rlimits_detects_cpu_and_address_space_caps() {
        let unlimited = "\
Limit                     Soft Limit           Hard Limit           Units
Max cpu time              unlimited            unlimited            seconds
Max address space         unlimited            unlimited            bytes
";
        assert!(!parse_tight_rlimits(unlimited));

        let cpu_capped = "\
Limit                     Soft Limit           Hard Limit           Units
Max cpu time              300                  300                  seconds
Max address space         unlimited            unlimited            bytes
";
        assert!(parse_tight_rlimits(cpu_capped));

        let as_capped_6gib = "\
Limit                     Soft Limit           Hard Limit           Units
Max cpu time              unlimited            unlimited            seconds
Max address space         6442450944           6442450944           bytes
";
        assert!(parse_tight_rlimits(as_capped_6gib));

        let as_generous_32gib = "\
Limit                     Soft Limit           Hard Limit           Units
Max cpu time              unlimited            unlimited            seconds
Max address space         34359738368          34359738368          bytes
";
        assert!(!parse_tight_rlimits(as_generous_32gib));
    }

    #[test]
    fn heavy_queue_prioritizes_checks_without_starving_native() {
        let mut q = super::HeavyQueue::new();
        q.push_native("n1", Some("k1".into()));
        q.push_native("n2", Some("k2".into()));
        q.push_check("c1");
        q.push_check("c2");
        q.push_check("c3");
        q.push_check("c4");
        q.push_check("c5");
        let mut order = Vec::new();
        while let Some((item, key, _)) = q.pop_ready() {
            order.push(item);
            q.finish_native(key.as_deref());
        }
        assert_eq!(order, vec!["c1", "c2", "c3", "n1", "c4", "c5", "n2"]);
    }

    #[test]
    fn heavy_queue_deduplicates_concurrent_identical_native_jobs() {
        let mut q = super::HeavyQueue::new();
        q.push_native("ident_1", Some("owned:ident".into()));
        q.push_native("ident_2", Some("owned:ident".into()));
        q.push_native("sum_1", Some("owned:sum".into()));

        // Worker 1 takes ident_1 (marks owned:ident in-flight).
        let (j1, k1, w1) = q.pop_ready().unwrap();
        assert_eq!((j1, w1), ("ident_1", false));

        // Worker 2 skips ident_2 (duplicate in-flight) and takes sum_1 instead.
        let (j2, k2, w2) = q.pop_ready().unwrap();
        assert_eq!((j2, w2), ("sum_1", false));

        // While ident_1 is still in-flight, ident_2 stays held.
        assert!(q.pop_ready().is_none());
        assert!(!q.is_empty());

        // Once ident_1 finishes, ident_2 becomes ready and marked for fast-lane retry.
        q.finish_native(k1.as_deref());
        q.finish_native(k2.as_deref());
        let (j3, k3, w3) = q.pop_ready().unwrap();
        assert_eq!((j3, w3), ("ident_2", true));
        q.finish_native(k3.as_deref());
        assert!(q.is_empty());
    }

    #[test]
    fn native_dedupe_key_matches_same_owned_function_with_different_args() {
        let a: Vec<String> = [
            "examples/owned-native/kernels.hthr", "ident_end",
            "--elf", "/tmp/a", "--arg", "str:foo", "--cache-dir", "target/cli-check-images", "--accept-stale-images",
        ].into_iter().map(String::from).collect();
        let b: Vec<String> = [
            "examples/owned-native/kernels.hthr", "ident_end",
            "--asm", "/tmp/b.s", "--cache-dir", "target/cli-check-images", "--accept-stale-images",
        ].into_iter().map(String::from).collect();
        let c: Vec<String> = [
            "examples/owned-native/kernels.hthr", "ident_end",
            "--stack", "65536", "--cache-dir", "target/cli-check-images", "--accept-stale-images",
        ].into_iter().map(String::from).collect();
        assert_eq!(
            super::native_dedupe_key(super::REQ_COMPILE_OWNED, "/repo", &a),
            super::native_dedupe_key(super::REQ_COMPILE_OWNED, "/repo", &b),
        );
        assert_ne!(
            super::native_dedupe_key(super::REQ_COMPILE_OWNED, "/repo", &a),
            super::native_dedupe_key(super::REQ_COMPILE_OWNED, "/repo", &c),
        );
    }

    #[test]
    fn native_concurrency_limit_throttles_under_rss_pressure() {
        let mib = 1024 * 1024;
        // Small host (4608 MiB soft RSS, 3 workers): cap at 2 below 75% (3456 MiB), 1 above.
        assert_eq!(super::native_concurrency_limit(3, 4608 * mib, Some(2000 * mib)), 2);
        assert_eq!(super::native_concurrency_limit(3, 4608 * mib, Some(3500 * mib)), 1);
        // Large host (8192 MiB soft RSS, 6 workers): allow all 6 below soft RSS, 1 above.
        assert_eq!(super::native_concurrency_limit(6, 8192 * mib, Some(6000 * mib)), 6);
        assert_eq!(super::native_concurrency_limit(6, 8192 * mib, Some(8200 * mib)), 1);
    }

    #[test]
    fn heavy_queue_still_serves_checks_when_native_is_throttled() {
        let mut q = super::HeavyQueue::new();
        q.push_native("n1", Some("k1".into()));
        q.push_check("c1");
        let (j1, _, _, is_nat) = q.pop_ready_with_native_limit(false).unwrap();
        assert_eq!((j1, is_nat), ("c1", false));
        assert!(q.pop_ready_with_native_limit(false).is_none());
        let (j2, k2, _, is_nat2) = q.pop_ready_with_native_limit(true).unwrap();
        assert_eq!((j2, is_nat2), ("n1", true));
        q.finish_native(k2.as_deref());
    }

    #[cfg(unix)]
    #[test]
    fn daemon_worker_panic_replies_promptly_and_keeps_serving() {
        use std::os::unix::net::UnixStream;
        use std::sync::{Arc, Condvar, Mutex};
        use std::time::Duration;

        struct Pool {
            queue: super::HeavyQueue<(UnixStream, bool)>,
            active: usize,
            active_native: usize,
            closed: bool,
        }
        let pool = Arc::new((
            Mutex::new(Pool {
                queue: super::HeavyQueue::new(),
                active: 0,
                active_native: 0,
                closed: false,
            }),
            Condvar::new(),
        ));
        let worker_pool = Arc::clone(&pool);
        let worker = std::thread::spawn(move || loop {
            let (mut stream, should_panic, active_key, is_native) = {
                let (lock, cvar) = &*worker_pool;
                let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                loop {
                    if let Some(((s, p), key, _, is_nat)) = st.queue.pop_ready_with_native_limit(true) {
                        st.active += 1;
                        if is_nat {
                            st.active_native += 1;
                        }
                        break (s, p, key, is_nat);
                    }
                    if st.closed && st.queue.is_empty() {
                        return;
                    }
                    st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                }
            };
            struct Guard<'a> {
                pool: &'a (Mutex<Pool>, Condvar),
                key: Option<String>,
                is_native: bool,
            }
            impl Drop for Guard<'_> {
                fn drop(&mut self) {
                    let (lock, cvar) = self.pool;
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    st.queue.finish_native(self.key.as_deref());
                    st.active = st.active.saturating_sub(1);
                    if self.is_native {
                        st.active_native = st.active_native.saturating_sub(1);
                    }
                    cvar.notify_all();
                }
            }
            let _guard = Guard { pool: &worker_pool, key: active_key, is_native };
            let (code, stdout, stderr) = super::run_request_catching_panic(|| {
                if should_panic {
                    panic!("simulated subst.rs invariant failure");
                }
                (0, "ok\n".to_string(), String::new())
            });
            let _ = super::write_response(&mut stream, code, &stdout, &stderr);
        });

        // 1. Panicking native request with a dedupe key must reply with exit code 101 promptly
        //    and release its dedupe key + active counters.
        let (mut client1, server1) = UnixStream::pair().unwrap();
        client1.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let (mut client2, server2) = UnixStream::pair().unwrap();
        client2.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        {
            let (lock, cvar) = &*pool;
            let mut st = lock.lock().unwrap();
            st.queue.push_native((server1, true), Some("same-key".into()));
            st.queue.push_native((server2, false), Some("same-key".into()));
            cvar.notify_all();
        }
        let (code1, out1, err1) = super::read_response(&mut client1).expect("panicking request must reply");
        assert_eq!(code1, super::EXIT_INTERNAL_PANIC);
        assert!(out1.is_empty());
        assert!(err1.contains("simulated subst.rs invariant failure"), "stderr: {err1}");

        // 2. Second request with the SAME dedupe key must not hang and must succeed cleanly.
        let (code2, out2, err2) = super::read_response(&mut client2).expect("subsequent request must not hang");
        assert_eq!(code2, 0);
        assert_eq!(out2, "ok\n");
        assert!(err2.is_empty());

        {
            let (lock, cvar) = &*pool;
            let mut st = lock.lock().unwrap();
            st.closed = true;
            cvar.notify_all();
        }
        worker.join().unwrap();
        let st = pool.0.lock().unwrap();
        assert_eq!(st.active, 0);
        assert_eq!(st.active_native, 0);
    }

    #[test]
    fn scoped_module_worker_panic_propagates_without_deadlocking_rx() {
        let (done_tx, done_rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                std::thread::scope(|scope| {
                    let (tx, rx) = std::sync::mpsc::channel::<
                        Result<usize, Box<dyn std::any::Any + Send>>,
                    >();
                    let tx_w = tx.clone();
                    scope.spawn(move || {
                        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> usize {
                            panic!("simulated module-worker panic");
                        }));
                        let _ = tx_w.send(res);
                    });
                    // Coordinator intentionally still holds `tx` (just like `run_check` / `check`).
                    let _keep_tx_alive = &tx;
                    match rx.recv().expect("worker channel") {
                        Ok(v) => v,
                        Err(panic) => std::panic::resume_unwind(panic),
                    }
                })
            }));
            let _ = done_tx.send(outcome.is_err());
        });
        let panicked = done_rx
            .recv_timeout(std::time::Duration::from_secs(5))
            .expect("module-worker panic must not deadlock coordinator rx.recv()");
        assert!(panicked);
    }
}
