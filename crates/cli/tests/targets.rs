//! Target selectors, `heather goals`, `check -e`/stdin and `help agents`
//! (docs/infrastructure/cli-design.md §7, §9): what an agent types to say
//! what to check, and what it reads back.
//!
//! Every workspace here is a temporary directory outside the checkout, with
//! the fixtures it needs copied in and itself as the search path.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");

const CONFIG: &str = "[paths]\nsearch = [\".\"]\n\n[runs]\nkeep = 5\n";

/// A fresh workspace with `bad.hthr`, `good.hthr`, `helper.hthr` and
/// `root.hthr` (which imports `helper`).
fn workspace(tag: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-targets-{tag}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(dir.join(".heather")).unwrap();
    std::fs::write(dir.join(".heather/config.toml"), CONFIG).unwrap();
    for f in ["bad.hthr", "good.hthr", "helper.hthr", "root.hthr"] {
        std::fs::copy(Path::new(FIXTURES).join(f), dir.join(f)).unwrap();
    }
    dir
}

fn command_in(dir: &Path, args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(dir).args(args);
    for var in ["HEATHER_RUNS", "HEATHER_LIMITS", "HEATHER_LIMITS_INHERITED", "HEATHER_FORMAT", "HEATHER_DAEMON_SOCKET"] {
        cmd.env_remove(var);
    }
    cmd.env("HEATHER_NO_DAEMON", "1");
    cmd.env("HOME", dir.join(".home"));
    cmd
}

fn heather_in(dir: &Path, args: &[&str]) -> Output {
    command_in(dir, args).stdin(Stdio::null()).output().expect("run heather")
}

/// `heather <args>` with `input` on stdin.
fn heather_with_stdin(dir: &Path, args: &[&str], input: &str) -> Output {
    let mut child = command_in(dir, args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run heather");
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    child.wait_with_output().unwrap()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn a_module_name_is_the_file_import_would_find() {
    let dir = workspace("module");
    let out = heather_in(&dir, &["check", "helper"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stdout).contains("helper.hthr: ok"), "{}", text(&out.stdout));
    // What it was read as is said once, on stderr.
    assert!(text(&out.stderr).contains("targets: heather check helper.hthr"), "{}", text(&out.stderr));

    let out = heather_in(&dir, &["check", "helpr"]);
    assert_eq!(out.status.code(), Some(2));
    let err = text(&out.stderr);
    assert!(err.contains("error[cli/unknown-target]"), "{err}");
    assert!(err.contains("did you mean the module `helper`?"), "{err}");
}

#[test]
fn a_declaration_target_needs_the_cache_and_names_one_declaration() {
    let dir = workspace("decl");
    let out = heather_in(&dir, &["check", "good::double"]);
    assert_eq!(out.status.code(), Some(2));
    let err = text(&out.stderr);
    assert!(err.contains("error[cli/target-needs-cache]"), "{err}");
    assert!(err.contains("-P inner"), "{err}");

    // A cold store has no prefix to replay: plain `--only` says what to
    // run, and a declaration target runs it, checking the module whole.
    let out = heather_in(&dir, &["check", "--cache", "--cache-dir", "cold", "--only", "double", "good.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("error[check/only-no-image]"), "{}", text(&out.stderr));
    let out = heather_in(&dir, &["check", "--cache-dir", "store", "good::double"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stderr).contains("module `good` has no stored image to probe"), "{}", text(&out.stderr));
    assert!(text(&out.stdout).contains("good.hthr: ok (cache)"), "{}", text(&out.stdout));

    let warm = heather_in(&dir, &["check", "--cache-dir", "store", "good.hthr"]);
    assert_eq!(warm.status.code(), Some(0), "{}", text(&warm.stderr));
    let out = heather_in(&dir, &["check", "--cache-dir", "store", "good::double"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stderr).contains("--only good::double --only-fallback good.hthr"), "{}", text(&out.stderr));
    assert!(text(&out.stdout).contains("good.hthr: ok (only)"), "{}", text(&out.stdout));

    // A line inside a declaration names it; one between declarations does not.
    let out = heather_in(&dir, &["check", "--cache-dir", "store", "good.hthr:4"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stderr).contains("--only double --only-fallback good.hthr"), "{}", text(&out.stderr));
    let out = heather_in(&dir, &["check", "--cache-dir", "store", "good.hthr:8"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(text(&out.stderr).contains("line 8 of `good.hthr` is not inside a declaration"), "{}", text(&out.stderr));

    // A misspelt declaration is refused before anything is checked.
    let out = heather_in(&dir, &["check", "--cache-dir", "store", "good::dubble"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(text(&out.stderr).contains("`good::double`"), "{}", text(&out.stderr));
}

#[test]
fn changed_names_the_files_git_sees_changed() {
    let dir = workspace("changed");
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&dir)
            .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
            .args(args)
            .output()
            .expect("git");
        assert!(out.status.success(), "git {args:?}: {}", text(&out.stderr));
    };
    git(&["init", "-q"]);
    git(&["add", "good.hthr", "helper.hthr"]);
    git(&["commit", "-q", "-m", "base"]);
    // `root.hthr` is untracked; `helper.hthr` is edited; `good.hthr` is not.
    std::fs::write(dir.join("helper.hthr"), "fn triple(n: Nat) -> Nat { Succ(Succ(Succ(n))) }\n").unwrap();
    let out = heather_in(&dir, &["check", "@changed"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    let stdout = text(&out.stdout);
    let all = format!("{stdout}{}", text(&out.stderr));
    assert!(stdout.contains("helper.hthr: ok") && stdout.contains("root.hthr: ok"), "{all}");
    assert!(all.contains("bad.hthr: 3 errors"), "the untracked failing file is checked too: {all}");
    assert!(!all.contains("good.hthr"), "{all}");
}

/// A declaration target in a module that fails elsewhere says how the
/// target itself fared: checked, or refused (docs/infrastructure/cli-design.md
/// §11.1.8). The module's verdict and the exit code stay the module's.
#[test]
fn a_declaration_target_is_judged_apart_from_its_module() {
    let dir = workspace("decl-verdict");
    // A module that never checked: the target is checked with the rest.
    let out = heather_in(&dir, &["check", "--format", "short", "--cache-dir", "store", "bad::id_nat"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    let stdout = text(&out.stdout);
    assert!(
        stdout.contains("bad.hthr: FAILED — 3 errors; `bad::id_nat` itself checked; the module's errors are in other declarations"),
        "{stdout}"
    );
    let out = heather_in(&dir, &["check", "--format", "short", "--cache-dir", "store", "bad::broken", "bad::id_nat"]);
    assert!(text(&out.stdout).contains("; `bad::broken` refused, `bad::id_nat` checked"), "{}", text(&out.stdout));

    // A module whose image is stored, broken after it: the probe replays
    // the prefix, elaborates the target and the edit, and tells them apart.
    let warm = heather_in(&dir, &["check", "--cache-dir", "store", "good.hthr"]);
    assert_eq!(warm.status.code(), Some(0), "{}", text(&warm.stderr));
    let mut src = std::fs::read_to_string(dir.join("good.hthr")).unwrap();
    src.push_str("\ntheorem wrong(): double(1) = 3 { refl }\n");
    std::fs::write(dir.join("good.hthr"), src).unwrap();
    let out = heather_in(&dir, &["check", "--json", "--cache-dir", "store", "good::double"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    let stdout = text(&out.stdout);
    let verdict = stdout.lines().find(|l| l.contains("\"event\":\"verdict\"")).unwrap_or_else(|| panic!("{stdout}"));
    assert!(verdict.contains("\"status\":\"failed\""), "{verdict}");
    assert!(verdict.contains("\"decls\":[{\"name\":\"good::double\",\"status\":\"ok\"}]"), "{verdict}");
    let out = heather_in(&dir, &["check", "--format", "short", "--cache-dir", "store", "good::wrong"]);
    assert!(text(&out.stdout).contains("good.hthr: FAILED — 1 error; `good::wrong` refused"), "{}", text(&out.stdout));
}

#[test]
fn goals_prints_each_open_goal_with_its_context() {
    let dir = workspace("goals");
    let out = heather_in(&dir, &["goals", "bad.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let stdout = text(&out.stdout);
    assert!(stdout.contains("in `open_goal`"), "{stdout}");
    assert!(stdout.contains("  ?later : id_nat(n) = id_nat(n)"), "{stdout}");
    assert!(stdout.contains("      n : Nat"), "{stdout}");
    assert!(stdout.contains("bad.hthr: FAILED"), "{stdout}");

    let short = heather_in(&dir, &["goals", "--format", "short", "bad.hthr"]);
    assert_eq!(short.status.code(), Some(1));
    let stdout = text(&short.stdout);
    let goal = stdout.lines().find(|l| l.contains("?later")).unwrap_or_else(|| panic!("{stdout}"));
    assert!(goal.starts_with("bad.hthr:") && goal.contains("?later : id_nat(n) = id_nat(n) (in open_goal;"), "{goal}");

    let ok = heather_in(&dir, &["goals", "good.hthr"]);
    assert_eq!(ok.status.code(), Some(0), "{}", text(&ok.stderr));
}

#[test]
fn source_from_e_or_stdin_is_a_module_of_its_own() {
    let dir = workspace("source");
    let out = heather_in(&dir, &["check", "-e", "theorem t(): triple(0) = 3 { refl }", "--import", "helper"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stdout).contains("<-e>: ok"), "{}", text(&out.stdout));

    // Diagnostics point into `<-e>`; a later line keeps its number.
    let out = heather_in(&dir, &["check", "--format", "short", "-e", "theorem t():\n  1 = 2 { refl }"]);
    assert_eq!(out.status.code(), Some(1));
    let stdout = text(&out.stdout);
    assert!(stdout.contains("<-e>:2:11: error[conv/mismatch]"), "{stdout}");

    let out = heather_with_stdin(&dir, &["goals", "-", "--import", "helper"], "theorem u(): triple(1) = 4 {\n  ?later\n}\n");
    assert_eq!(out.status.code(), Some(1));
    let stdout = text(&out.stdout);
    assert!(stdout.contains("<stdin>:2:3: in `u`") && stdout.contains("?later : triple(1) = 4"), "{stdout}");

    // The source is nowhere to check again.
    let again = heather_in(&dir, &["check", "@failed"]);
    assert_eq!(again.status.code(), Some(2));
    assert!(text(&again.stderr).contains("every recorded check here was of `-e` or stdin source"), "{}", text(&again.stderr));

    for args in [
        &["check", "--import", "helper", "good.hthr"][..],
        &["check", "-e", "x", "good.hthr"],
        &["check", "-e", "x", "-"],
        &["check", "--fix", "-e", "x"],
    ] {
        let out = heather_in(&dir, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(text(&out.stderr).contains("error[cli/source-conflict]"), "{args:?}: {}", text(&out.stderr));
    }
}

#[test]
fn help_agents_reads_whole_and_names_this_workspace() {
    let dir = workspace("help");
    std::fs::write(
        dir.join(".heather/config.toml"),
        format!("{CONFIG}\n[profile.agent]\nformat = \"short\"\nmax-output = \"16KiB\"\n\n[x]\ntest = {{ run = \"scripts/test\" }}\n"),
    )
    .unwrap();
    let out = heather_in(&dir, &["help", "agents"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let help = text(&out.stdout);
    assert!(help.lines().count() < 150, "{help}");
    for needle in ["heather check -P agent <target>", "heather show run:last#d3", "@failed, @changed", "130", "-P agent", "scripts/test"] {
        assert!(help.contains(needle), "{needle}: {help}");
    }
}
