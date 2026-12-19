//! Run records, `heather show`, `--max-output` and `@failed`
//! (docs/infrastructure/cli-design.md §4.2, §6.4, §6.5): a `check` inside a
//! workspace keeps its whole event stream, so what a bounded run held back
//! is fetched rather than computed again.
//!
//! Every workspace here is a temporary directory outside the checkout, with
//! the fixtures it needs copied in.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");

/// A fresh workspace with `bad.hthr`, `good.hthr` and `warning.hthr`, and
/// `config` as its `.heather/config.toml`.
fn workspace(tag: &str, config: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-runs-{tag}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(dir.join(".heather")).unwrap();
    std::fs::write(dir.join(".heather/config.toml"), config).unwrap();
    for f in ["bad.hthr", "good.hthr", "warning.hthr"] {
        std::fs::copy(Path::new(FIXTURES).join(f), dir.join(f)).unwrap();
    }
    dir
}

const PLAIN: &str = "[paths]\nsearch = []\n";

/// `heather <args>` in `dir`, recording (the runner sets `HEATHER_RUNS=off`).
fn heather_in(dir: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(dir).args(args);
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

/// The ids of the records, oldest first.
fn records(dir: &Path) -> Vec<String> {
    let out = heather_in(dir, &["show", "runs", "--format", "json"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    text(&out.stdout)
        .lines()
        .map(|l| {
            let at = l.find("\"id\":\"").unwrap() + 6;
            l[at..at + 8].to_string()
        })
        .collect()
}

#[test]
fn a_check_keeps_its_whole_event_stream_whatever_it_printed() {
    let dir = workspace("record", PLAIN);
    let out = heather_in(&dir, &["check", "--format", "short", "bad.hthr", "good.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let ids = records(&dir);
    assert_eq!(ids.len(), 1, "{ids:?}");
    let run = dir.join("target/heather/runs").join(&ids[0]);
    let cmd = std::fs::read_to_string(run.join("cmd.json")).unwrap();
    let cmd: serde_json::Value = serde_json::from_str(&cmd).unwrap();
    assert_eq!(cmd["argv"], serde_json::json!(["check", "--format", "short", "bad.hthr", "good.hthr"]));
    let workspace = cmd["settings"].as_array().unwrap().iter().find(|s| s["name"] == "workspace")
        .expect("the recorded workspace setting");
    assert_eq!(workspace["value"], dir.canonicalize().unwrap().to_str().unwrap());
    let end = std::fs::read_to_string(run.join("end.json")).unwrap();
    assert!(end.starts_with("{\"exit\":1,\"code\":null,"), "{end}");
    // The record is JSON whatever the format: three diagnostics, two
    // verdicts and the end, which names the run.
    let events = std::fs::read_to_string(run.join("events.jsonl")).unwrap();
    assert_eq!(events.lines().filter(|l| l.contains("\"event\":\"diagnostic\"")).count(), 3, "{events}");
    assert_eq!(events.lines().filter(|l| l.contains("\"event\":\"verdict\"")).count(), 2, "{events}");
    assert!(events.lines().last().unwrap().contains(&format!("\"run\":\"{}\"", ids[0])), "{events}");

    // `show` prints it again, in any format, from the record alone.
    let short = heather_in(&dir, &["show", "run:last", "--format", "short"]);
    assert_eq!(short.status.code(), Some(0), "{}", text(&short.stderr));
    let printed = text(&out.stdout);
    let shown = text(&short.stdout);
    for line in printed.lines() {
        assert!(shown.contains(line), "`show --format short` lacks `{line}`:\n{shown}");
    }
    let json = heather_in(&dir, &["show", &format!("run:{}", &ids[0][2..6]), "--format", "json"]);
    assert_eq!(text(&json.stdout), events, "an id's prefix names the run, and JSON is the record itself");
    let human = text(&heather_in(&dir, &["show"]).stdout);
    assert!(human.contains("error[elab/unsolved-goals]: unsolved goals in `open_goal`"), "{human}");
    assert!(human.contains("  = d3, in bad::open_goal"), "{human}");
    assert!(human.contains(&format!("run {}: heather check --format short bad.hthr good.hthr — exit 1", ids[0])), "{human}");
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn one_diagnostic_or_the_goals_are_fetched_by_reference() {
    let dir = workspace("refs", PLAIN);
    heather_in(&dir, &["check", "bad.hthr"]);
    let one = heather_in(&dir, &["show", "run:last#d2"]);
    let shown = text(&one.stdout);
    assert!(shown.starts_with("error[conv/mismatch]: the kernel rejected `unchecked`"), "{shown}");
    assert!(!shown.contains("open_goal"), "only d2: {shown}");
    let goals = text(&heather_in(&dir, &["show", "run:last#goals"]).stdout);
    assert_eq!(goals, "bad.hthr:21:5: in `open_goal` (d3)\n  ?later : id_nat(n) = id_nat(n)\n      n : Nat\n\n");
    let untimed = heather_in(&dir, &["show", "run:last#timings"]);
    assert_eq!(untimed.status.code(), Some(2));
    assert!(text(&untimed.stderr).contains("wrote no timings table"), "{}", text(&untimed.stderr));
    heather_in(&dir, &["check", "--timings", "t.tsv", "good.hthr"]);
    let timed = text(&heather_in(&dir, &["show", "run:last#timings", "--top", "1"]).stdout);
    let lines: Vec<&str> = timed.lines().collect();
    assert_eq!(lines.len(), 3, "a heading, the slowest declaration, the table: {timed}");
    assert!(lines[0].contains("total ms") && lines[1].contains("::"), "{timed}");
    assert!(lines[2].starts_with("table: ") && lines[2].contains("t.tsv"), "{timed}");
    heather_in(&dir, &["check", "bad.hthr"]);
    let missing = heather_in(&dir, &["show", "run:last#d9"]);
    assert_eq!(missing.status.code(), Some(2));
    assert!(text(&missing.stderr).starts_with("error[cli/unknown-run]: run r-"), "{}", text(&missing.stderr));
    let nothing = heather_in(&dir, &["show", "run:-5"]);
    assert_eq!(nothing.status.code(), Some(2));
    assert!(text(&nothing.stderr).contains("no run `run:-5`; 3 recorded"), "{}", text(&nothing.stderr));
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn max_output_holds_whole_diagnostics_back_and_says_where_they_are() {
    let dir = workspace("max", PLAIN);
    let out = heather_in(&dir, &["check", "--format", "short", "--max-output", "100", "bad.hthr"]);
    assert_eq!(out.status.code(), Some(1), "the cap never changes the exit code");
    let stdout = text(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    // d1's line is longer than the cap; nothing after a held-back
    // diagnostic is printed, so the cut is a prefix.
    assert!(lines.iter().all(|l| !l.contains("error[")), "{stdout}");
    assert!(stdout.contains("bad.hthr: FAILED — 3 errors"), "the verdict is always printed: {stdout}");
    let id = &records(&dir)[0];
    assert!(
        stdout.contains("note: 3 more diagnostics (") && stdout.contains(&format!("`heather show run:{id}` prints them")),
        "{stdout}"
    );
    let all = heather_in(&dir, &["show", "--format", "short"]);
    assert_eq!(text(&all.stdout).matches("error[").count(), 3, "the record kept them all");

    // A cap the first diagnostics fit prints those.
    let some = text(&heather_in(&dir, &["check", "--format", "short", "--max-output", "1KiB", "bad.hthr"]).stdout);
    assert!(some.contains("(d3)") && !some.contains("note:"), "{some}");

    // A profile of the workspace may set it, as the design's agent profile does.
    std::fs::write(dir.join(".heather/config.toml"), format!("{PLAIN}[profile.tight]\nmax-output = \"100\"\n")).unwrap();
    let profiled = text(&heather_in(&dir, &["check", "-P", "tight", "--format", "short", "bad.hthr"]).stdout);
    assert!(profiled.contains("note: 3 more diagnostics"), "{profiled}");
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn failed_checks_again_what_the_last_check_refused() {
    let dir = workspace("failed", PLAIN);
    heather_in(&dir, &["check", "bad.hthr", "good.hthr"]);
    let again = heather_in(&dir, &["check", "--format", "short", "@failed"]);
    assert_eq!(again.status.code(), Some(1));
    let stderr = text(&again.stderr);
    assert!(stderr.starts_with("@failed (r-"), "{stderr}");
    assert!(stderr.contains("): heather check --format short bad.hthr\n"), "only the refused target: {stderr}");
    assert!(stderr.contains("  refused: bad::broken, bad::unchecked, bad::open_goal"), "{stderr}");
    let stdout = text(&again.stdout);
    assert!(!stdout.contains("good.hthr"), "{stdout}");

    // Once the last check refused nothing, there is nothing to name.
    heather_in(&dir, &["check", "good.hthr"]);
    let none = heather_in(&dir, &["check", "@failed"]);
    assert_eq!(none.status.code(), Some(2));
    assert!(text(&none.stderr).starts_with("error[cli/nothing-failed]: the last `check` (r-"), "{}", text(&none.stderr));
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn records_are_pruned_to_keep_and_off_records_nothing() {
    let dir = workspace("keep", &format!("{PLAIN}[runs]\nkeep = 2\n"));
    for _ in 0..3 {
        heather_in(&dir, &["check", "good.hthr"]);
    }
    assert_eq!(records(&dir).len(), 2);
    std::fs::write(dir.join(".heather/config.toml"), format!("{PLAIN}[runs]\nkeep = 0\n")).unwrap();
    std::fs::remove_dir_all(dir.join("target")).unwrap();
    heather_in(&dir, &["check", "good.hthr"]);
    assert!(!dir.join("target").exists(), "keep = 0 writes nothing");
    let none = heather_in(&dir, &["show"]);
    assert_eq!(none.status.code(), Some(2));
    assert!(text(&none.stderr).contains("no run is recorded here yet"), "{}", text(&none.stderr));
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn outside_a_workspace_nothing_is_recorded() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-runs-bare-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(Path::new(FIXTURES).join("good.hthr"), dir.join("good.hthr")).unwrap();
    let out = heather_in(&dir, &["check", "--format", "json", "good.hthr"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(text(&out.stdout).trim_end().ends_with("\"run\":null}"), "{}", text(&out.stdout));
    assert!(!dir.join("target").exists());
    let show = heather_in(&dir, &["show"]);
    assert_eq!(show.status.code(), Some(2));
    assert!(text(&show.stderr).contains("runs are recorded inside a workspace"), "{}", text(&show.stderr));
    std::fs::remove_dir_all(&dir).ok();
}
