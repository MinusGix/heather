//! A run that stops for a reason other than its verdict says so
//! (docs/infrastructure/cli-design.md §8, `src/rails.rs`): at the CPU rail
//! and the memory rail with exit 3 and a coded diagnostic naming the
//! declaration that was running, at an interrupt with exit 130; and its
//! record says how it ended.
//!
//! Each run checks the standard library from a scratch workspace whose
//! search path is the checkout's, so it is long enough to be stopped.

#![cfg(target_os = "linux")]

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn workspace(tag: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-rails-{tag}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(dir.join(".heather")).unwrap();
    let root = Path::new(ROOT).canonicalize().unwrap();
    let config = format!(
        "[paths]\nsearch = [\"{}\", \"{}\"]\n",
        root.join("lib/std").display(),
        root.join("lib").display()
    );
    std::fs::write(dir.join(".heather/config.toml"), config).unwrap();
    dir
}

fn heather(dir: &Path, args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(dir).args(args);
    for var in ["HEATHER_RUNS", "HEATHER_LIMITS", "HEATHER_LIMITS_INHERITED", "HEATHER_FORMAT", "HEATHER_DAEMON_SOCKET"] {
        cmd.env_remove(var);
    }
    cmd.env("HEATHER_NO_DAEMON", "1");
    cmd.env("HOME", dir.join(".home"));
    cmd
}

/// The standard library, as a directory target.
fn library() -> String {
    Path::new(ROOT).canonicalize().unwrap().join("lib/std").display().to_string()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The newest record's `end.json`.
fn last_end(dir: &Path) -> String {
    let runs = dir.join("target/heather/runs");
    let newest = std::fs::read_dir(&runs)
        .unwrap()
        .flatten()
        .max_by_key(|e| e.metadata().and_then(|m| m.modified()).ok())
        .expect("a record");
    std::fs::read_to_string(newest.path().join("end.json")).unwrap_or_default()
}

#[test]
fn the_cpu_rail_is_reported_with_exit_3_and_what_was_running() {
    let dir = workspace("cpu");
    let lib = library();
    // Five CPU-seconds: the soft limit, at three, warns the run, which
    // reports before the hard one could kill it.
    let out: Output = heather(&dir, &["check", "--limits", "cpu=5", "--format", "json", &lib]).output().unwrap();
    assert_eq!(out.status.code(), Some(3), "{}", text(&out.stderr));
    let stdout = text(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    let end = lines.last().unwrap();
    assert!(end.starts_with("{\"v\":1,\"event\":\"end\",\"status\":\"stopped\",\"exit\":3,\"code\":\"rail/cpu\",\"run\":\"r-"), "{end}");
    let stop = lines[lines.len() - 2];
    assert!(stop.contains("\"code\":\"rail/cpu\""), "{stop}");
    assert!(stop.contains("stopped at the CPU rail (5 CPU-s, from --limits) while checking `"), "{stop}");
    assert!(last_end(&dir).starts_with("{\"exit\":3,\"code\":\"rail/cpu\","), "{}", last_end(&dir));
    std::fs::remove_dir_all(&dir).ok();
}

/// Runs the library check, waits until a declaration has begun, and sends
/// `signal`.
fn signalled(dir: &Path, limits: &str, signal: &str) -> Output {
    let lib = library();
    let child = heather(dir, &["check", "--limits", limits, &lib])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // A record's events file exists once the run has begun reporting; give
    // it a moment more to be inside a declaration.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
    loop {
        let begun = std::fs::read_dir(dir.join("target/heather/runs")).is_ok_and(|mut d| d.next().is_some());
        if begun || std::time::Instant::now() > deadline {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    std::thread::sleep(std::time::Duration::from_millis(500));
    let sent = Command::new("kill").args([signal, &child.id().to_string()]).status().unwrap();
    assert!(sent.success());
    child.wait_with_output().unwrap()
}

#[test]
fn an_abort_under_an_address_space_limit_is_the_memory_rail() {
    // What an allocation the limit refused does is abort; the signal is
    // that abort, sent from outside.
    let dir = workspace("memory");
    let out = signalled(&dir, "memory=8G,cpu=300", "-ABRT");
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(3), "{stderr}");
    assert!(stderr.contains("error[rail/memory]: stopped at the memory rail (8.0 GiB of address space, from --limits)"), "{stderr}");
    assert!(stderr.contains("  = help: if this is expected to be large: `--limits memory=16G,cpu=300`"), "{stderr}");
    assert!(stderr.contains("  = help: `heather explain rail/memory`"), "{stderr}");
    assert!(last_end(&dir).starts_with("{\"exit\":3,\"code\":\"rail/memory\","), "{}", last_end(&dir));
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn an_interrupt_ends_the_run_with_130_and_says_so() {
    let dir = workspace("int");
    let out = signalled(&dir, "cpu=300", "-INT");
    let stderr = text(&out.stderr);
    assert_eq!(out.status.code(), Some(130), "{stderr}");
    assert!(stderr.contains("\ninterrupted while checking `"), "{stderr}");
    assert!(stderr.contains("heather show run:r-"), "{stderr}");
    assert!(last_end(&dir).starts_with("{\"exit\":130,\"code\":\"interrupted\","), "{}", last_end(&dir));
    std::fs::remove_dir_all(&dir).ok();
}
