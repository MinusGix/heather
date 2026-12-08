//! Integration tests for `heather probe`: proof-only targeting, top-down
//! descent, failure clustering, JSON output, and verified `--apply`.

use std::path::PathBuf;
use std::process::{Command, Output};

fn repo_root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn heather(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("run heather")
}

fn shown(out: &Output) -> String {
    format!(
        "status: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    )
}

#[test]
fn probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely() {
    let dir = std::env::temp_dir().join(format!("heather-probe-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("sample.hthr");
    let json = dir.join("report.json");

    // Self-contained module (prelude only, no stdlib imports needed for fast test):
    // - `compute` and `add` are `fn`s that must NEVER be probed or modified.
    // - `whole_win` is a 5-line theorem that `refl` closes whole.
    // - `add_zero` fails `refl` at top level (`add(n, Zero)` is stuck on neutral `n`),
    //   so probe descends into its `match` arms: `Zero` arm (5 lines) closes by `refl`,
    //   while `Succ` arm (6 lines) needs induction and fails `refl` -> clustered failure.
    let src = r#"
fn compute(n: Nat) -> Nat {
    let a = n;
    let b = a;
    let c = b;
    c
}

fn add(a: Nat, b: Nat) -> Nat {
    match a {
        Zero => b,
        Succ(k) => Succ(add(k, b)),
    }
}

theorem whole_win(n: Nat): compute(n) = n {
    let a = n;
    let b = a;
    let c = b;
    refl
}

theorem add_zero(n: Nat): add(n, Zero) = n {
    match n {
        Zero => {
            let a = Zero;
            let b = a;
            let c = b;
            refl
        },
        Succ(k) => {
            let ih = add_zero(k);
            let step: (Succ(add(k, Zero)) = Succ(k)) = j(ih, λ y _ => Succ(add(k, Zero)) = Succ(y), refl);
            let x = step;
            let y = x;
            y
        },
    }
}
"#;
    std::fs::write(&file, src).unwrap();

    // 1. Dry-run probe with `--ladder refl --no-extra-tactics --json`.
    let out = heather(&[
        "probe",
        "--limits", "dev",
        "--no-extra-tactics",
        "--ladder", "refl",
        "--min-lines", "4",
        "--max-depth", "1",
        "--json", json.to_str().unwrap(),
        file.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", shown(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("theorems: 2 (2 probed"), "{}", shown(&out));
    assert!(stdout.contains("whole_win"), "{}", shown(&out));
    assert!(stdout.contains("add_zero [arm Zero]"), "{}", shown(&out));
    assert!(stdout.contains("add_zero [arm Succ]"), "{}", shown(&out));
    assert!(stdout.contains("refl:not_defeq"), "{}", shown(&out));
    assert!(!stdout.contains("compute |"), "fn body must never be probed:\n{}", shown(&out));

    let json_text = std::fs::read_to_string(&json).unwrap();
    assert!(json_text.contains("\"wins\""), "{json_text}");
    assert!(json_text.contains("\"clusters\""), "{json_text}");
    assert!(json_text.contains("\"whole_win\""), "{json_text}");
    assert!(json_text.contains("\"arm Zero\""), "{json_text}");

    // 2. `--apply` rewrites fast wins and leaves a file that passes `heather check`.
    let out_apply = heather(&[
        "probe",
        "--limits", "dev",
        "--no-extra-tactics",
        "--ladder", "refl",
        "--min-lines", "4",
        "--apply",
        file.to_str().unwrap(),
    ]);
    assert_eq!(out_apply.status.code(), Some(0), "{}", shown(&out_apply));
    let updated = std::fs::read_to_string(&file).unwrap();
    assert!(updated.contains("fn compute(n: Nat) -> Nat {\n    let a = n;"), "fn must be untouched:\n{updated}");
    assert!(updated.contains("theorem whole_win(n: Nat): compute(n) = n { refl }"), "whole_win should be compressed:\n{updated}");
    assert!(updated.contains("Zero => refl,"), "Zero arm should be compressed:\n{updated}");

    let check = heather(&["check", "--limits", "dev", file.to_str().unwrap()]);
    assert_eq!(check.status.code(), Some(0), "{}", shown(&check));

    let _ = std::fs::remove_dir_all(&dir);
}
