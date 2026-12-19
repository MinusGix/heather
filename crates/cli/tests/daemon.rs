//! End-to-end integration tests for the resident check daemon (`heather daemon`
//! and `heather check --daemon`).

#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

struct TestEnv {
    dir: PathBuf,
    sock: PathBuf,
}

impl TestEnv {
    fn new(tag: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "heather-daemon-test-{tag}-{}-{nanos}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).expect("create temp test dir");
        let sock = dir.join("heather.sock");
        Self { dir, sock }
    }

    fn run(&self, cwd: &Path, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(cwd)
            .args(args)
            .output()
            .expect("run heather")
    }

    fn sock_str(&self) -> String {
        self.sock.display().to_string()
    }
}

impl Drop for TestEnv {
    fn drop(&mut self) {
        let _ = Command::new(env!("CARGO_BIN_EXE_heather"))
            .args(["daemon", "stop", "--socket", &self.sock_str()])
            .output();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

#[test]
fn daemon_lifecycle_warm_hits_edits_and_dependency_invalidation() {
    let env = TestEnv::new("lifecycle");
    let sock = env.sock_str();
    let cache = env.dir.join("cache");
    let cache_str = cache.display().to_string();

    // 1. Before auto-start, `daemon status` reports not running (exit 1).
    let st0 = env.run(&env.dir, &["daemon", "status", "--socket", &sock]);
    assert_eq!(st0.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&st0.stdout).contains("not running"),
        "stdout: {}",
        String::from_utf8_lossy(&st0.stdout)
    );

    // 2. Write a two-module workspace: base.hthr + top.hthr.
    let base_path = env.dir.join("base.hthr");
    let top_path = env.dir.join("top.hthr");
    std::fs::write(
        &base_path,
        "inductive MyBool { tt, ff }\nfn flip(b: MyBool) -> MyBool { match b { tt => ff, ff => tt } }\n",
    )
    .unwrap();
    std::fs::write(
        &top_path,
        "import base;\ntheorem flip_tt(): flip(tt) = ff { refl }\ntheorem flip_ff(): flip(ff) = tt { refl }\n",
    )
    .unwrap();

    // 3. First `check --daemon --cache-dir` auto-spawns the daemon and checks cleanly.
    let out1 = env.run(
        &env.dir,
        &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "top.hthr"],
    );
    assert_eq!(out1.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out1.stderr));
    let s1 = String::from_utf8_lossy(&out1.stdout);
    assert!(s1.contains("top.hthr: ok (cache)"), "{s1}");

    // 4. Second check hits the resident HotCache for both modules.
    let out2 = env.run(
        &env.dir,
        &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "top.hthr"],
    );
    assert_eq!(out2.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out2.stderr));
    let s2 = String::from_utf8_lossy(&out2.stdout);
    assert!(s2.contains("2 semantic modules replayed") && s2.contains("(2 resident)"), "{s2}");

    // 5. Sub-millisecond edit introducing a type error must immediately fail (exit 1).
    std::fs::write(
        &top_path,
        "import base;\ntheorem flip_tt(): flip(tt) = tt { refl }\n",
    )
    .unwrap();
    let out_err = env.run(
        &env.dir,
        &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "top.hthr"],
    );
    assert_eq!(out_err.status.code(), Some(1));
    assert!(out_err.stdout.is_empty(), "stdout: {}", String::from_utf8_lossy(&out_err.stdout));
    let err_txt = String::from_utf8_lossy(&out_err.stderr);
    assert!(err_txt.contains("error["), "{err_txt}");

    // 6. Fix the error and add a new lemma: should recover and slice-replay unchanged declarations.
    std::fs::write(
        &top_path,
        "import base;\ntheorem flip_tt(): flip(tt) = ff { refl }\ntheorem flip_ff(): flip(ff) = tt { refl }\ntheorem flip_twice(): flip(flip(tt)) = tt { refl }\n",
    )
    .unwrap();
    let out_fix = env.run(
        &env.dir,
        &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "top.hthr"],
    );
    assert_eq!(out_fix.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out_fix.stderr));
    let s_fix = String::from_utf8_lossy(&out_fix.stdout);
    assert!(s_fix.contains("top.hthr: ok (cache)"), "{s_fix}");

    // 7. Mutate dependency `base.hthr` to break `top.hthr`; daemon must invalidate and refuse.
    std::fs::write(
        &base_path,
        "inductive MyBool { tt, ff }\nfn flip(b: MyBool) -> MyBool { match b { tt => tt, ff => ff } }\n",
    )
    .unwrap();
    let out_dep_err = env.run(
        &env.dir,
        &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "top.hthr"],
    );
    assert_eq!(out_dep_err.status.code(), Some(1));
    let dep_err_txt = String::from_utf8_lossy(&out_dep_err.stderr);
    assert!(dep_err_txt.contains("top.hthr") && dep_err_txt.contains("NotConvertible"), "{dep_err_txt}");

    // Restore `base.hthr`.
    std::fs::write(
        &base_path,
        "inductive MyBool { tt, ff }\nfn flip(b: MyBool) -> MyBool { match b { tt => ff, ff => tt } }\n",
    )
    .unwrap();

    // 8. Add a new module `extra.hthr` and import it from `top.hthr`:
    //    verifies ResidentScanCache detects directory mtime + import graph changes.
    std::fs::write(&env.dir.join("extra.hthr"), "inductive Unit2 { mk }\n").unwrap();
    std::fs::write(
        &top_path,
        "import base;\nimport extra;\ntheorem unit_refl(): mk = mk { refl }\ntheorem flip_tt(): flip(tt) = ff { refl }\n",
    )
    .unwrap();
    let out_new_imp = env.run(
        &env.dir,
        &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "top.hthr"],
    );
    assert_eq!(
        out_new_imp.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out_new_imp.stderr)
    );

    // 9. Cacheless `--daemon` run (no `--cache`) must report bare `ok`, not `(cache)`.
    let out_cl = env.run(&env.dir, &["check", "--daemon", "--socket", &sock, "top.hthr"]);
    assert_eq!(out_cl.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out_cl.stderr));
    assert_eq!(String::from_utf8_lossy(&out_cl.stdout), "top.hthr: ok\n");

    // 10. Status reports running; stop shuts daemon down and removes the socket.
    let st1 = env.run(&env.dir, &["daemon", "status", "--socket", &sock]);
    assert_eq!(st1.status.code(), Some(0));
    let st1_out = String::from_utf8_lossy(&st1.stdout);
    assert!(st1_out.contains("running (pid"), "{st1_out}");

    let stop = env.run(&env.dir, &["daemon", "stop", "--socket", &sock]);
    assert_eq!(stop.status.code(), Some(0));
    // Give the daemon a brief moment to unlink its socket on drop.
    for _ in 0..50 {
        if !env.sock.exists() {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    assert!(!env.sock.exists(), "socket should be removed on stop");
}

#[test]
fn daemon_uses_each_clients_cache_directory() {
    let env = TestEnv::new("cache-dir");
    std::fs::write(env.dir.join("solo.hthr"), "theorem id_nat(n: Nat): n = n { refl }\n").unwrap();
    let run = |cmd: &str, args: &[&str], xdg: &Path| {
        let out = Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&env.dir)
            .args([cmd, "--daemon", "--socket", &env.sock_str(), "--cache"])
            .args(args)
            .env_remove("HEATHER_CACHE_DIR")
            .env("XDG_CACHE_HOME", xdg)
            .env("HOME", env.dir.join("home"))
            .output()
            .expect("run daemon client");
        assert!(out.status.success(), "{cmd}: {}", String::from_utf8_lossy(&out.stderr));
    };

    // The daemon inherits only its first client's environment.
    run("check", &["solo.hthr"], &env.dir.join("first"));
    assert!(env.dir.join("first/heather").is_dir());
    run("check", &["solo.hthr"], &env.dir.join("second"));
    assert!(env.dir.join("second/heather").is_dir());
    run("check", &["--cache-dir", "explicit", "solo.hthr"], &env.dir.join("unused"));
    assert!(env.dir.join("explicit").is_dir());
    assert!(!env.dir.join("unused").exists());
    // Relative XDG roots are ignored. Eval uses the native client path.
    let stdlib = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std");
    run("eval", &["-L", stdlib, "solo.hthr", "--", "Zero"], Path::new("relative"));
    assert!(env.dir.join("home/.cache/heather").is_dir());
}

#[test]
fn check_uses_daemon_by_default_and_no_daemon_opts_out() {
    let env = TestEnv::new("default");
    let sock = env.sock_str();
    let cache = env.dir.join("cache");
    let cache_str = cache.display().to_string();
    let file = env.dir.join("solo.hthr");
    std::fs::write(&file, "theorem id_nat(n: Nat): n = n { refl }\n").unwrap();

    // 1. `--no-daemon` must run locally without spawning a daemon on the socket.
    let no_d = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&env.dir)
        .env("HEATHER_DAEMON_SOCKET", &sock)
        .args(["check", "--no-daemon", "solo.hthr"])
        .output()
        .expect("run heather --no-daemon");
    assert_eq!(no_d.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&no_d.stderr));
    assert!(!env.sock.exists(), "--no-daemon must not start a daemon");

    // 2. Plain `heather check` (no `--daemon` flag) auto-spawns the daemon by default.
    let run1 = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&env.dir)
        .env("HEATHER_DAEMON_SOCKET", &sock)
        .args(["check", "--cache-dir", &cache_str, "solo.hthr"])
        .output()
        .expect("run default heather check");
    assert_eq!(run1.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&run1.stderr));
    assert!(env.sock.exists(), "default `heather check` should start the daemon");

    // 3. Second plain `heather check` hits the resident daemon cache.
    let run2 = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&env.dir)
        .env("HEATHER_DAEMON_SOCKET", &sock)
        .args(["check", "--cache-dir", &cache_str, "solo.hthr"])
        .output()
        .expect("run second default heather check");
    assert_eq!(run2.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&run2.stderr));
    let s2 = String::from_utf8_lossy(&run2.stdout);
    assert!(s2.contains("(1 resident)"), "expected resident hit on default check: {s2}");
}

#[test]
fn daemon_serves_concurrent_clients_safely() {
    let env = TestEnv::new("concurrent");
    let sock = env.sock_str();
    let cache = env.dir.join("cache");
    let cache_str = cache.display().to_string();

    std::fs::write(
        env.dir.join("shared_base.hthr"),
        "fn base_val(n: Nat) -> Nat { Succ(n) }\n",
    )
    .unwrap();
    for i in 0..4 {
        std::fs::write(
            env.dir.join(format!("leaf_{i}.hthr")),
            format!(
                "import shared_base;\ntheorem leaf_{i}_ok(): shared_base::base_val({i}) = {} {{ refl }}\n",
                i + 1
            ),
        )
        .unwrap();
    }

    // Warm the daemon with shared_base once, then launch 4 concurrent check clients.
    let w = env.run(&env.dir, &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "shared_base.hthr"]);
    assert_eq!(w.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&w.stderr));

    for wave in 0..2 {
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4)
                .map(|i| {
                    let dir = &env.dir;
                    let sock = &sock;
                    let cache_str = &cache_str;
                    scope.spawn(move || {
                        let file = format!("leaf_{i}.hthr");
                        let out = Command::new(env!("CARGO_BIN_EXE_heather"))
                            .current_dir(dir)
                            .args(["check", "--daemon", "--socket", sock, "--cache-dir", cache_str, &file])
                            .output()
                            .expect("run concurrent heather check");
                        (i, out)
                    })
                })
                .collect();
            for h in handles {
                let (i, out) = h.join().unwrap();
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert_eq!(out.status.code(), Some(0), "wave {wave} leaf_{i} stderr: {stderr}");
                assert!(stdout.contains(&format!("leaf_{i}.hthr: ok")), "wave {wave} leaf_{i} stdout: {stdout}");
                if wave == 1 {
                    assert!(stdout.contains("(2 resident)"), "wave 1 leaf_{i} expected 2 resident hits: {stdout}");
                }
            }
        });
    }
}

/// Resident daemon defers tactic-only modules in the zero-elaborator sweep and
/// materializes them on demand when the tactic importer is edited.
#[test]
fn daemon_defers_tactic_only_modules_and_materializes_on_edit() {
    let env = TestEnv::new("lazy-tactic");
    let sock = env.sock_str();
    let cache_dir = env.dir.join("cache");
    let cache_str = cache_dir.to_string_lossy().into_owned();

    std::fs::write(env.dir.join("t_dep.hthr"), "fn dep_val() -> Nat { 5 }\n").unwrap();
    std::fs::write(env.dir.join("t_mid.hthr"), "import t_dep;\nfn mid_val() -> Nat { dep_val() }\n").unwrap();
    std::fs::write(
        env.dir.join("user.hthr"),
        "import t_mid for tactics;\ntheorem one(): 1 = 1 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        env.dir.join("client.hthr"),
        "import user;\ntheorem use_one(): one() = one() { refl }\n",
    )
    .unwrap();

    // Cold daemon check warms disk cache and HotCache.
    let c1 = env.run(&env.dir, &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "client.hthr"]);
    assert_eq!(c1.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&c1.stderr));

    // Warm daemon check resolves `user` + `client` from HotCache while skipping
    // both tactic-only modules in the zero-elaborator sweep.
    let c2 = env.run(&env.dir, &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "client.hthr"]);
    assert_eq!(c2.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&c2.stderr));
    let s2 = String::from_utf8_lossy(&c2.stdout);
    assert!(
        s2.contains("(2 resident)") && s2.contains("(2 tactic-only skipped)"),
        "{s2}"
    );

    // Edit `user.hthr`: daemon materializes `t_dep` + `t_mid` on demand and succeeds.
    std::fs::write(
        env.dir.join("user.hthr"),
        "import t_mid for tactics;\ntheorem one(): 1 = 1 { refl }\ntheorem two(): 2 = 2 { refl }\n",
    )
    .unwrap();
    let c3 = env.run(&env.dir, &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "client.hthr"]);
    assert_eq!(c3.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&c3.stderr));
    let s3 = String::from_utf8_lossy(&c3.stdout);
    assert!(!s3.contains("tactic-only skipped"), "{s3}");

    // Warm again: both tactic-only modules skipped in zero-elaborator sweep again.
    let c4 = env.run(&env.dir, &["check", "--daemon", "--socket", &sock, "--cache-dir", &cache_str, "client.hthr"]);
    assert_eq!(c4.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&c4.stderr));
    let s4 = String::from_utf8_lossy(&c4.stdout);
    assert!(s4.contains("(2 resident)") && s4.contains("(2 tactic-only skipped)"), "{s4}");
}

#[test]
fn native_snapshots_share_a_cycle_and_invalidate_on_dependency_edits() {
    let env = TestEnv::new("native-cycle");
    let sock = env.sock_str();
    // Eval imports these helpers but displays our own type directly.
    for helper in ["bool", "nat", "list", "option", "char", "string"] {
        std::fs::write(env.dir.join(format!("{helper}.hthr")), "").unwrap();
    }
    let base = env.dir.join("base.hthr");
    std::fs::write(&base, "import peer; inductive Flag { On, Off } fn seed() -> Flag { On }").unwrap();
    std::fs::write(env.dir.join("peer.hthr"), "import base; fn other() -> Nat { 2 }").unwrap();
    for name in ["leaf", "sibling"] {
        std::fs::write(env.dir.join(format!("{name}.hthr")),
            format!("import base; fn {name}() -> Flag {{ seed() }}")).unwrap();
    }
    let eval = |name: &str| env.run(&env.dir, &[
        "eval", &format!("{name}.hthr"), &format!("{name}()"), "-L", ".",
        "--daemon", "--socket", &sock, "--cache-dir", "cache",
    ]);
    let value = |name, expected| {
        let out = eval(name);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
    };
    value("leaf", "On");
    let status = env.run(&env.dir, &["daemon", "status", "--socket", &sock]);
    assert!(String::from_utf8_lossy(&status.stdout).contains("native worlds 1+1"), "{status:?}");
    value("leaf", "On");
    value("sibling", "On");
    std::fs::write(&base, "import peer; inductive Flag { On, Off } fn seed() -> Flag { Off }").unwrap();
    value("sibling", "Off");
    value("leaf", "Off");
    std::fs::write(&base, "import peer; inductive Flag { On, Off } fn seed() -> Flag { bogus }").unwrap();
    let out = eval("leaf");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("bogus"), "{out:?}");
}

#[test]
fn request_timings_follow_a_miss_to_the_worker_and_reset() {
    let env = TestEnv::new("timing");
    let sock = env.sock_str();
    let path = env.dir.join("requests.tsv");
    let run = |args: &[&str]| Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&env.dir)
        .env("HEATHER_DAEMON_TIMINGS", &path)
        .args(args).output().unwrap();
    // The file is deliberately absent. A request without a cache goes to
    // the heavy worker, then fails before any library needs elaborating.
    let missing = run(&["native", "owned", "--daemon", "--socket", &sock, "--run", "--arg", "str:private",
        "missing.hthr", "read"]);
    assert!(!missing.status.success(), "{missing:?}");
    std::fs::write(env.dir.join("small.hthr"), "fn id(x: Nat) -> Nat { x }").unwrap();
    let checked = run(&["check", "--daemon", "--socket", &sock, "small.hthr"]);
    assert!(checked.status.success(), "{checked:?}");
    let local = run(&["check", "--no-daemon", "small.hthr"]);
    assert!(local.status.success(), "{local:?}");
    let log = std::fs::read_to_string(&path).unwrap();
    assert!(!log.contains("str:private"));
    let rows: Vec<_> = log.lines().map(|line| line.split('\t').collect::<Vec<_>>()).collect();
    assert_eq!(rows.len(), 4, "{log}");
    assert!(rows.iter().all(|row| row.len() == 12), "{log}");
    assert_eq!(&rows[1][2..8], ["compile-owned", "missing.hthr", "read", "miss", "no-cache", "error"]);
    assert!(rows[1][11].contains("sources="), "{log}");
    assert_eq!(&rows[2][2..8], ["check", "small.hthr", "", "direct", "", "ok"]);
    assert_eq!(&rows[3][2..8], ["check", "small.hthr", "", "local", "", "ok"]);
    assert_eq!(&rows[3][8..10], ["0", "0"]);
    assert_eq!(rows[1][1], rows[2][1], "the daemon recorded both requests");
    assert_ne!(rows[2][1], rows[3][1], "the standalone invocation recorded itself");
    for row in &rows[1..] {
        assert!(row[8..11].iter().all(|us| us.parse::<u64>().is_ok()), "{log}");
    }
    let phases = std::fs::read_to_string(path.with_extension("phases.tsv")).unwrap();
    assert!(!phases.contains("str:private"));
    let events: Vec<_> = phases.lines().map(|line| line.split('\t').collect::<Vec<_>>()).collect();
    assert_eq!(events.len(), 3, "{phases}");
    assert_eq!(&events[0][5..], ["request_id", "phase_id", "phase", "event", "request_us", "phase_us", "module"]);
    let (start, end) = (&events[1], &events[2]);
    assert_eq!(&start[..5], &rows[1][..5]);
    assert_eq!(&start[..8], &end[..8]);
    assert_eq!(&start[7..9], ["sources", "start"]);
    assert_eq!(start[10], "0");
    assert_eq!(end[8], "finish");
    assert!(start[9].parse::<u64>().unwrap() <= end[9].parse::<u64>().unwrap());
    assert_eq!(rows[1][11], format!("sources={}", end[10]));
}

#[test]
fn interrupted_native_build_keeps_phase_start_without_a_finished_request() {
    use std::os::unix::fs::OpenOptionsExt;
    use std::time::{Duration, Instant};

    let env = TestEnv::new("interrupted");
    let path = env.dir.join("requests.tsv");
    let fifo = env.dir.join("blocked.hthr");
    // The scanner visits support imports before the root. Empty files
    // suffice since this build never reaches elaboration.
    for module in heather_cli::linked::OWNED_IMPORTS {
        std::fs::write(env.dir.join(format!("{module}.hthr")), "").unwrap();
    }
    assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
    let mut child = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&env.dir)
        .env("HEATHER_DAEMON_TIMINGS", &path)
        .args(["native", "owned", "--no-daemon", "--no-certify", "blocked.hthr", "read"])
        .spawn().unwrap();
    // Synchronize on the reader, independently of the trace. Keeping the
    // writer open without sending bytes blocks the compiler inside sources.
    let started = Instant::now();
    let _writer = loop {
        match std::fs::File::options().write(true).custom_flags(libc::O_NONBLOCK).open(&fifo) {
            Ok(file) => break file,
            Err(e) if e.raw_os_error() == Some(libc::ENXIO) && started.elapsed() < Duration::from_secs(30) => {
                assert_eq!(child.try_wait().unwrap(), None, "compiler exited before reading the source");
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("opening the source FIFO: {e}");
            }
        }
    };
    child.kill().unwrap();
    assert!(!child.wait().unwrap().success());
    let phases = std::fs::read_to_string(path.with_extension("phases.tsv")).unwrap();
    assert_eq!(phases.lines().count(), 2, "{phases}");
    let row: Vec<_> = phases.lines().nth(1).unwrap().split('\t').collect();
    assert_eq!(row[1], child.id().to_string());
    assert_eq!(&row[2..5], ["compile-owned", "blocked.hthr", "read"]);
    assert_eq!(&row[7..9], ["sources", "start"]);
    assert_eq!(std::fs::read_to_string(path).unwrap().lines().count(), 1);
}
