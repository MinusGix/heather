#![forbid(unsafe_code)]

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn heather_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_heather"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap()
        .to_owned()
}

struct CliTemp {
    dir: PathBuf,
    src: PathBuf,
    cache: PathBuf,
}

impl CliTemp {
    fn new(label: &str, files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "heather-cli-refactor-{label}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let src = dir.join("src");
        let cache = dir.join("cache");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&cache).unwrap();
        for (rel, body) in files {
            let p = src.join(rel);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(&p, body).unwrap();
        }
        let dir = dir.canonicalize().unwrap();
        Self {
            src: dir.join("src"),
            cache: dir.join("cache"),
            dir,
        }
    }

    fn run(&self, args: &[&str]) -> (bool, String, String) {
        let out = Command::new(heather_bin())
            .args(args)
            .env("HEATHER_LIB_DIR", repo_root().join("lib"))
            .current_dir(&self.dir)
            .output()
            .expect("run heather");
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    fn check_all(&self) {
        let (ok, out, err) = self.run(&[
            "check",
            "--root",
            self.src.to_str().unwrap(),
            "--cache",
            self.cache.to_str().unwrap(),
            self.src.to_str().unwrap(),
        ]);
        assert!(ok, "heather check failed:\nSTDOUT:\n{out}\nSTDERR:\n{err}");
    }

    fn read(&self, rel: &str) -> String {
        fs::read_to_string(self.src.join(rel)).unwrap()
    }
}

impl Drop for CliTemp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[test]
fn cli_help_pages_for_find_usages_and_rename() {
    for cmd in ["find-usages", "rename"] {
        let out = Command::new(heather_bin())
            .args([cmd, "--help"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{cmd} --help failed");
        let stdout = String::from_utf8(out.stdout).unwrap();
        assert!(stdout.contains(&format!("heather {cmd}")), "{stdout}");
    }
    let out = Command::new(heather_bin()).arg("--help").output().unwrap();
    assert!(out.status.success());
    let overview = String::from_utf8(out.stdout).unwrap();
    assert!(overview.contains("find-usages"), "{overview}");
    assert!(overview.contains("rename"), "{overview}");
}

#[test]
fn cli_find_usages_json_location_and_symbol_path() {
    let ws = CliTemp::new(
        "find-usages",
        &[
            ("a.hthr", "fn magic(n: Nat) -> Nat { n }\n"),
            ("facade.hthr", "export import a;\n"),
            ("b.hthr", "import facade;\nfn use_it() -> Nat { magic(42) }\n"),
            ("other.hthr", "fn magic(n: Nat) -> Nat { 0 }\n"),
        ],
    );

    // By file:line:col with --json (`magic` starts at 1-indexed col 22)
    let target = format!("{}:2:22", ws.src.join("b.hthr").display());
    let (ok, stdout, stderr) = ws.run(&[
        "find-usages",
        &target,
        "--root",
        ws.src.to_str().unwrap(),
        "--cache",
        ws.cache.to_str().unwrap(),
        "--json",
    ]);
    assert!(ok, "stderr: {stderr}");
    let val: Value = serde_json::from_str(&stdout).unwrap();
    let usages = val["usages"].as_array().unwrap();
    assert_eq!(usages.len(), 2, "{val:#?}");
    assert!(usages.iter().all(|u| !u["file"].as_str().unwrap().contains("other.hthr")));
}

#[test]
fn cli_rename_dry_run_diff_write_and_json() {
    let ws = CliTemp::new(
        "modes",
        &[
            ("m.hthr", "fn old_fn(n: Nat) -> Nat { Succ(n) }\n"),
            ("u.hthr", "import m;\nfn go(x: Nat) -> Nat { old_fn(x) }\n"),
        ],
    );
    let root = ws.src.to_str().unwrap();
    let cache = ws.cache.to_str().unwrap();

    // 1. Default `--dry-run` does NOT modify disk.
    let (ok, stdout, stderr) = ws.run(&[
        "rename", "old_fn", "new_fn", "--root", root, "--cache", cache,
    ]);
    assert!(ok, "dry-run failed: {stderr}");
    assert!(stdout.contains("dry-run:"), "{stdout}");
    assert!(ws.read("m.hthr").contains("fn old_fn("));

    // 2. `--diff` prints unified diff and does NOT modify disk.
    let (ok, stdout, stderr) = ws.run(&[
        "rename", "old_fn", "new_fn", "--root", root, "--cache", cache, "--diff",
    ]);
    assert!(ok, "diff failed: {stderr}");
    assert!(stdout.contains("--- a/") && stdout.contains("-fn old_fn(") && stdout.contains("+fn new_fn("), "{stdout}");
    assert!(ws.read("m.hthr").contains("fn old_fn("));

    // 3. `--dry-run --json` emits structured edits without mutating disk.
    let (ok, stdout, stderr) = ws.run(&[
        "rename", "old_fn", "new_fn", "--root", root, "--cache", cache, "--dry-run", "--json",
    ]);
    assert!(ok, "json failed: {stderr}");
    let val: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(val["applied"], false);
    assert_eq!(val["summary"]["edits_count"], 2);
    assert_eq!(val["edits"].as_array().unwrap().len(), 2);

    // 4. `--write` applies edits and `heather check` passes!
    let (ok, stdout, stderr) = ws.run(&[
        "rename", "old_fn", "new_fn", "--root", root, "--cache", cache, "--write",
    ]);
    assert!(ok, "write failed: {stderr}");
    assert!(stdout.contains("applied 2 edits"), "{stdout}");
    assert!(ws.read("m.hthr").contains("fn new_fn("));
    assert!(ws.read("u.hthr").contains("new_fn(x)"));
    ws.check_all();
}

#[test]
fn cli_rename_prefix_and_batch_specfile() {
    let ws = CliTemp::new(
        "prefix-batch",
        &[
            (
                "box.hthr",
                "\
struct Boxed { v: Nat }
fn box_get(b: Boxed) -> Nat { b.v }
fn box_add(b: Boxed, k: Nat) -> Nat { b.v + k }
",
            ),
            (
                "use_box.hthr",
                "\
import box;
fn f(b: Boxed) -> Nat { box_get(b) + box_add(b, 1) }
",
            ),
        ],
    );
    let root = ws.src.to_str().unwrap();
    let cache = ws.cache.to_str().unwrap();

    // 1. `--prefix box_=Boxed:: --in box --to-method --write`
    let (ok, _, stderr) = ws.run(&[
        "rename",
        "--prefix",
        "box_=Boxed::",
        "--in",
        "box",
        "--to-method",
        "--root",
        root,
        "--cache",
        cache,
        "--write",
    ]);
    assert!(ok, "prefix rename failed: {stderr}");
    assert!(ws.read("use_box.hthr").contains("b.get() + b.add(1)"), "{}", ws.read("use_box.hthr"));
    ws.check_all();

    // 2. `--batch @specfile --write`
    let specfile = ws.dir.join("renames.txt");
    fs::write(&specfile, "# rename methods\nBoxed::get=read\nBoxed::add=plus\n").unwrap();
    let batch_arg = format!("@{}", specfile.display());
    let (ok, _, stderr) = ws.run(&[
        "rename",
        "--batch",
        &batch_arg,
        "--in",
        "box",
        "--root",
        root,
        "--cache",
        cache,
        "--write",
    ]);
    assert!(ok, "batch rename failed: {stderr}");
    assert!(ws.read("use_box.hthr").contains("b.read() + b.plus(1)"), "{}", ws.read("use_box.hthr"));
    ws.check_all();
}

#[test]
fn cli_broken_file_aborts_by_default_and_passes_with_allow_errors() {
    let ws = CliTemp::new(
        "cli-broken",
        &[
            ("a.hthr", "fn alpha(n: Nat) -> Nat { n }\n"),
            ("bad.hthr", "import a;\nfn ok(n: Nat) -> Nat { alpha(n) }\ntheorem nope: 1 == 2 { Refl() }\n"),
        ],
    );
    let root = ws.src.to_str().unwrap();
    let cache = ws.cache.to_str().unwrap();

    let (ok, _, stderr) = ws.run(&[
        "rename", "alpha", "beta", "--in", "a", "--root", root, "--cache", cache, "--dry-run",
    ]);
    assert!(!ok, "expected failure without --allow-errors");
    assert!(!stderr.is_empty());

    let (ok, stdout, _) = ws.run(&[
        "rename", "alpha", "beta", "--in", "a", "--root", root, "--cache", cache,
        "--allow-errors", "--dry-run", "--json",
    ]);
    assert!(ok, "expected success with --allow-errors");
    let val: Value = serde_json::from_str(&stdout).unwrap();
    assert!(!val["warnings"].as_array().unwrap().is_empty(), "{val:#?}");
    assert_eq!(val["summary"]["edits_count"], 2, "{val:#?}");
}
