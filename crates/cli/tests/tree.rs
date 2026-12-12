//! The command tree's second half (docs/infrastructure/cli-design.md §3, §7.6,
//! §9): old names as aliases, `fix --dry-run --diff`, `heather x` and
//! `check --plan`. `build`/`run` are read at the front door
//! (`args/tests.rs`); running one compiles a whole `owned fn` closure,
//! which is the native suites' work.
//!
//! Every workspace here is a temporary directory outside the checkout.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const CONFIG: &str = "\
[paths]
search = [\".\"]

[x]
hello = { run = \"scripts/hello\", about = \"say the arguments back\" }
";

fn workspace(tag: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-tree-{tag}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(dir.join(".heather")).unwrap();
    std::fs::create_dir_all(dir.join("scripts")).unwrap();
    std::fs::write(dir.join(".heather/config.toml"), CONFIG).unwrap();
    std::fs::write(dir.join("scripts/hello"), "#!/bin/sh\necho \"hello from $(pwd): $*\"\nexit 7\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(dir.join("scripts/hello"), std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    dir
}

fn heather_in(dir: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(dir).args(args).stdin(Stdio::null());
    for var in ["HEATHER_RUNS", "HEATHER_LIMITS", "HEATHER_LIMITS_INHERITED", "HEATHER_FORMAT", "HEATHER_DAEMON_SOCKET"] {
        cmd.env_remove(var);
    }
    cmd.env("HEATHER_NO_DAEMON", "1");
    cmd.env("HOME", dir.join(".home"));
    cmd.output().expect("run heather")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn an_old_name_keeps_working_and_says_its_new_one_on_stderr() {
    let dir = workspace("alias");
    std::fs::write(dir.join("f.cnf"), "p cnf 1 1\n1 0\n").unwrap();
    let old = heather_in(&dir, &["sat", "f.cnf"]);
    let new = heather_in(&dir, &["dev", "sat", "f.cnf"]);
    assert_eq!(old.status.code(), new.status.code(), "{}", text(&old.stderr));
    assert_eq!(text(&old.stdout), text(&new.stdout));
    assert!(text(&old.stderr).contains("note: `heather sat` is now `heather dev sat`; the old name keeps working"), "{}", text(&old.stderr));
    assert!(!text(&new.stderr).contains("note:"), "{}", text(&new.stderr));
    // Help for the old name is the new command's.
    let help = heather_in(&dir, &["help", "compile-x86"]);
    assert!(text(&help.stdout).contains("heather native x86"), "{}", text(&help.stdout));
}

#[test]
fn fix_dry_run_diff_shows_the_change_and_writes_nothing() {
    let dir = workspace("fix");
    let src = "\
theorem nested_rw(a: Nat, b: Nat, c: Nat, p: a = b, q: b = c): a = c {
    rewrite(p, rewrite(q, refl))
}
";
    std::fs::write(dir.join("main.hthr"), src).unwrap();
    let out = heather_in(&dir, &["fix", "--review", "--dry-run", "--diff", "main.hthr"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let stdout = text(&out.stdout);
    assert!(stdout.contains("--- a/main.hthr\n+++ b/main.hthr\n@@ -1,3 +1,3 @@"), "{stdout}");
    assert!(stdout.contains("-    rewrite(p, rewrite(q, refl))\n+    rewrite(p, q, refl)\n"), "{stdout}");
    assert!(stdout.contains("dry run: nothing written"), "{stdout}");
    assert_eq!(std::fs::read_to_string(dir.join("main.hthr")).unwrap(), src);

    // Without `--dry-run` it is written, and the diff is what was written.
    let out = heather_in(&dir, &["fix", "--review", "--diff", "main.hthr"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stdout).contains("+    rewrite(p, q, refl)"), "{}", text(&out.stdout));
    assert!(std::fs::read_to_string(dir.join("main.hthr")).unwrap().contains("rewrite(p, q, refl)"));
    let again = heather_in(&dir, &["fix", "--review", "main.hthr"]);
    assert!(text(&again.stdout).contains("fix: nothing to fix"), "{}", text(&again.stdout));
}

#[test]
fn x_lists_the_tasks_and_runs_one_from_the_root_with_its_arguments() {
    let dir = workspace("x");
    let list = heather_in(&dir, &["x"]);
    assert_eq!(list.status.code(), Some(0));
    assert!(text(&list.stdout).contains("hello"), "{}", text(&list.stdout));
    assert!(text(&list.stdout).contains("say the arguments back"), "{}", text(&list.stdout));

    // From a subdirectory: the script is found from the root, runs where it
    // was asked from, and its exit status is the run's.
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    let out = heather_in(&dir.join("sub"), &["x", "hello", "a b", "--help"]);
    assert_eq!(out.status.code(), Some(7), "{}", text(&out.stderr));
    assert!(text(&out.stdout).trim_end().ends_with("sub: a b --help"), "{}", text(&out.stdout));

    let out = heather_in(&dir, &["x", "helo"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(text(&out.stderr).contains("error[cli/unknown-task]"), "{}", text(&out.stderr));
    assert!(text(&out.stderr).contains("did you mean `heather x hello`?"), "{}", text(&out.stderr));
}

#[test]
fn plan_counts_what_would_replay_and_runs_nothing() {
    let dir = workspace("plan");
    std::fs::write(dir.join("a.hthr"), "fn one() -> Nat { Succ(Zero) }\n").unwrap();
    std::fs::write(dir.join("b.hthr"), "import a;\nfn two() -> Nat { Succ(one()) }\n").unwrap();
    let out = heather_in(&dir, &["check", "--plan", "b.hthr"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let stdout = text(&out.stdout);
    assert!(stdout.contains("plan: 2 modules — 0 replayed, 2 elaborated"), "{stdout}");
    assert!(stdout.contains("last:  no recorded check of these targets here"), "{stdout}");

    // After a cached check, the plan replays both and quotes that run's cost.
    let check = heather_in(&dir, &["check", "--cache", "b.hthr"]);
    assert_eq!(check.status.code(), Some(0), "{}", text(&check.stderr));
    let out = heather_in(&dir, &["check", "--cache", "--plan", "b.hthr"]);
    let stdout = text(&out.stdout);
    assert!(stdout.contains("plan: 2 modules — 2 replayed, 0 elaborated"), "{stdout}");
    assert!(stdout.contains("(`heather check --cache b.hthr`) took"), "{stdout}");
}
