//! Integration tests for `heather probe`: proof-only targeting, top-down
//! descent, failure clustering, JSON output, and verified `--apply`.

use std::path::Path;
use std::process::{Command, Output};

fn heather(file: &Path, args: &[&str]) -> Output {
    // Keep both probe and check in the fixture's own directory. Running
    // from the checkout adds lib/std to the search path and implicitly
    // imports the common prelude on every invocation.
    Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(file.parent().unwrap())
        .args(args)
        .arg(file.file_name().unwrap())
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
    let out = heather(&file, &[
        "probe",
        "--limits", "dev",
        "--no-extra-tactics",
        "--ladder", "refl",
        "--min-lines", "4",
        "--max-depth", "1",
        "--json", "report.json",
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
    let out_apply = heather(&file, &[
        "probe",
        "--limits", "dev",
        "--no-extra-tactics",
        "--ladder", "refl",
        "--min-lines", "4",
        "--apply",
    ]);
    assert_eq!(out_apply.status.code(), Some(0), "{}", shown(&out_apply));
    let updated = std::fs::read_to_string(&file).unwrap();
    assert!(updated.contains("fn compute(n: Nat) -> Nat {\n    let a = n;"), "fn must be untouched:\n{updated}");
    assert!(updated.contains("theorem whole_win(n: Nat): compute(n) = n { refl }"), "whole_win should be compressed:\n{updated}");
    assert!(updated.contains("Zero => refl,"), "Zero arm should be compressed:\n{updated}");

    let check = heather(&file, &["check", "--no-daemon", "--limits", "dev"]);
    assert_eq!(check.status.code(), Some(0), "{}", shown(&check));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn probe_descends_to_depth_2_prunes_closed_and_probes_instance_theorems() {
    let dir = std::env::temp_dir().join(format!("heather-probe-v1-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("nested_and_instance.hthr");

    // Self-contained module (prelude only):
    // 1. `depth2_nested`: outer `match a` fails `refl`; `Zero` arm closes whole at depth 1
    //    (must NOT descend into its inner `match b` even under `--max-depth 2`!);
    //    `Succ(k)` arm fails `refl` at depth 1, so depth 2 descends into `match b`:
    //    both arms fail. `depth2_win_nested_match` has a win in `arm Zero > arm Zero`.
    //    Its sibling reuses `depth2_nested` so recursion stays structural on the
    //    first argument without needing the standard library's decrease solver.
    // 2. `depth2_win_inside_let`: typed top-level `let h` contains a `match` whose `Zero` arm
    //    closes at depth 2 (`let h > arm Zero`).
    // 3. `instance DemoLaw<Nat>`: has a 5-line `fn op` (must never be probed) and a
    //    5-line `theorem law` referencing `op` by short name (must be probed and compressed).
    let src = r#"
fn add(a: Nat, b: Nat) -> Nat {
    match a {
        Zero => b,
        Succ(k) => Succ(add(k, b)),
    }
}

theorem depth2_nested(a: Nat, b: Nat): add(a, Zero) = a {
    match a {
        Zero => {
            match b {
                Zero => {
                    let p = Zero;
                    let q = p;
                    let r = q;
                    refl
                },
                Succ(m) => {
                    let p = m;
                    let q = p;
                    let r = q;
                    refl
                },
            }
        },
        Succ(k) => match b {
            Zero => {
                let ih = depth2_nested(k, Zero);
                let s: (Succ(add(k, Zero)) = Succ(k)) = j(ih, λ y _ => Succ(add(k, Zero)) = Succ(y), refl);
                let x = s;
                let y = x;
                y
            },
            Succ(m) => {
                let ih = depth2_nested(k, m);
                let s: (Succ(add(k, Zero)) = Succ(k)) = j(ih, λ y _ => Succ(add(k, Zero)) = Succ(y), refl);
                let x = s;
                let y = x;
                y
            },
        },
    }
}

theorem depth2_win_nested_match(a: Nat, b: Nat): add(b, Zero) = b {
    match a {
        Zero => match b {
            Zero => {
                let x = Zero;
                let y = x;
                let z = y;
                refl
            },
            Succ(m) => {
                let ih = depth2_nested(m, Zero);
                let s: (Succ(add(m, Zero)) = Succ(m)) = j(ih, λ y _ => Succ(add(m, Zero)) = Succ(y), refl);
                let x = s;
                let y = x;
                y
            },
        },
        Succ(k) => depth2_win_nested_match(k, b),
    }
}

theorem depth2_win_inside_let(n: Nat): add(n, Zero) = n {
    let h: (add(n, Zero) = n) = match n {
        Zero => {
            let x = Zero;
            let y = x;
            let z = y;
            refl
        },
        Succ(k) => {
            let ih = depth2_win_nested_match(Zero, k);
            let s: (Succ(add(k, Zero)) = Succ(k)) = j(ih, λ y _ => Succ(add(k, Zero)) = Succ(y), refl);
            let x = s;
            let y = x;
            y
        },
    };
    h
}

class DemoLaw<A> {
    op: A -> A,
    law: (x: A) -> op(x) = x,
}

instance DemoLaw<Nat> {
    fn op(x: Nat) -> Nat {
        let a = x;
        let b = a;
        let c = b;
        c
    }

    theorem law(x: Nat): op(x) = x {
        let a = x;
        let b = a;
        let c = b;
        refl
    }
}
"#;
    std::fs::write(&file, src).unwrap();

    // 1. Dry-run at `--max-depth 2`:
    //    - `depth2_nested [arm Zero]` closes at depth 1 and MUST NOT descend into `arm Zero > arm Zero`.
    //    - `depth2_win_nested_match [arm Zero > arm Zero]` closes at depth 2!
    //    - `depth2_win_inside_let [let h > arm Zero]` closes at depth 2!
    //    - `Nat::DemoLaw::law` (inside `instance DemoLaw<Nat>`) closes whole!
    //    - `Nat::DemoLaw::op` (fn member) must never be probed.
    let out = heather(&file, &[
        "probe",
        "--limits", "dev",
        "--no-extra-tactics",
        "--ladder", "refl",
        "--min-lines", "4",
        "--max-depth", "2",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", shown(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("depth2_nested [arm Zero]"), "{}", shown(&out));
    assert!(
        !stdout.contains("depth2_nested [arm Zero >"),
        "must prune children of depth-1 win:\n{}",
        shown(&out)
    );
    assert!(
        stdout.contains("depth2_win_nested_match [arm Zero > arm Zero]"),
        "must find depth-2 nested match win:\n{}",
        shown(&out)
    );
    assert!(
        stdout.contains("depth2_win_inside_let [let h > arm Zero]"),
        "must find depth-2 win inside top-level let:\n{}",
        shown(&out)
    );
    assert!(
        stdout.contains("Nat::DemoLaw::law"),
        "must probe theorem inside instance block:\n{}",
        shown(&out)
    );
    assert!(
        !stdout.contains("Nat::DemoLaw::op"),
        "must never probe fn member inside instance block:\n{}",
        shown(&out)
    );

    // 2. `--apply` at `--max-depth 2` rewrites all depth-1, depth-2, and instance-theorem wins cleanly.
    let out_apply = heather(&file, &[
        "probe",
        "--limits", "dev",
        "--no-extra-tactics",
        "--ladder", "refl",
        "--min-lines", "4",
        "--max-depth", "2",
        "--apply",
    ]);
    assert_eq!(out_apply.status.code(), Some(0), "{}", shown(&out_apply));
    let updated = std::fs::read_to_string(&file).unwrap();
    assert!(
        updated.contains("fn op(x: Nat) -> Nat {\n        let a = x;"),
        "instance fn must remain untouched:\n{updated}"
    );
    assert!(
        updated.contains("theorem law(x: Nat): op(x) = x { refl }"),
        "instance theorem must be compressed:\n{updated}"
    );

    // A failure cluster can also mention a target in the dry-run report.
    // Check that all three expected arm rewrites actually landed.
    assert_eq!(updated.matches("Zero => refl,").count(), 3, "{updated}");
    let check = heather(&file, &["check", "--no-daemon", "--limits", "dev"]);
    assert_eq!(check.status.code(), Some(0), "{}", shown(&check));

    let _ = std::fs::remove_dir_all(&dir);
}
