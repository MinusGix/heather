use heather_k1::wire;
use std::{fs, path::PathBuf, process::Command};

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-cli-test-thm-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir.canonicalize().unwrap())
    }

    fn put(&self, rel: &str, text: &str) -> String {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, text).unwrap();
        path.into_os_string().into_string().unwrap()
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn binary() -> PathBuf {
    option_env!("CARGO_BIN_EXE_heather-k1")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let exe = std::env::current_exe().unwrap();
            let dir = exe
                .ancestors()
                .find(|p| p.ends_with("build") || p.ends_with("deps"))
                .unwrap();
            dir.parent()
                .unwrap()
                .join(format!("heather-k1{}", std::env::consts::EXE_SUFFIX))
        })
}

fn run(args: &[&str], success: bool) -> String {
    let output = Command::new(binary())
        .env(
            "XDG_CACHE_HOME",
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/cache-of-tests"),
        )
        .args(args)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 1 }),
        "{args:?}: stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    String::from_utf8(if success { output.stdout } else { output.stderr }).unwrap()
}

#[test]
fn broken_test_theorem_skipped_when_imported_and_caught_directly() {
    let dir = TempDir::new("broken-dep");
    let dep = dir.put(
        "dep.hthr",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntest theorem bad: secret == 3 { Refl() }\n",
    );
    let app = dir.put(
        "app.hthr",
        "import dep;\ntheorem ok: pub_val == 2 { Refl() }\n",
    );
    let root = dir.0.to_str().unwrap();
    let cache = dir.0.join("cache");
    let cache = cache.to_str().unwrap();

    // Importing `dep` skips `dep`'s `test theorem`.
    let out = run(&["check", &app, "--root", root, "--cache", cache], true);
    assert!(out.contains("checked 3 declarations in 2 files"), "{out}");
    assert!(!out.contains(" test"), "{out}");

    let json = run(&["check", "--json", &app, "--root", root, "--cache", cache], true);
    assert!(json.contains(r#""checked_decls":3"#), "{json}");
    assert!(json.contains(r#""checked_tests":0"#), "{json}");
    assert!(json.contains(r#""cache_hits":2,"cache_misses":0"#), "{json}");

    // Checking `dep` directly catches its broken `test theorem`.
    let err = run(&["check", &dep, "--root", root, "--cache", cache], false);
    assert!(err.contains("dep.hthr:3:"), "{err}");

    // Passing both files on the CLI marks both as entry files, regardless of order.
    let err_both = run(&["check", &dep, &app, "--root", root, "--cache", cache], false);
    assert!(err_both.contains("dep.hthr:3:"), "{err_both}");
    let err_rev = run(&["check", &app, &dep, "--root", root, "--cache", cache], false);
    assert!(err_rev.contains("dep.hthr:3:"), "{err_rev}");
}

#[test]
fn test_counts_cache_reuse_and_downstream_cutoff() {
    let dir = TempDir::new("counts-cache");
    let dep = dir.put(
        "dep.hthr",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntest theorem ok_priv: secret == 2 { Refl() }\ntest theorem ok_pub: pub_val == 2 { Refl() }\n",
    );
    let app = dir.put(
        "app.hthr",
        "import dep;\ntheorem ok: pub_val == 2 { Refl() }\n",
    );
    let root = dir.0.to_str().unwrap();
    let cache = dir.0.join("cache");
    let cache = cache.to_str().unwrap();

    // Direct check of `dep` checks declarations and tests, and prints both.
    let out = run(&["check", &dep, "--root", root, "--cache", cache], true);
    assert!(out.contains("checked 2 declarations and 2 tests in 1 file"), "{out}");
    assert!(out.contains("cache: 0 hits, 1 misses"), "{out}");

    // Repeat direct check hits receipt cache and keeps `checked_tests`.
    let json = run(&["check", "--json", &dep, "--root", root, "--cache", cache], true);
    assert!(json.contains(r#""checked_decls":2,"files":1,"cache_hits":1,"cache_misses":0"#), "{json}");
    assert!(json.contains(r#""checked_tests":2"#), "{json}");

    // Checking `app` reuses warm `dep` (with tests) without rechecking `dep`.
    let app_json = run(&["check", "--json", &app, "--root", root, "--cache", cache], true);
    assert!(app_json.contains(r#""checked_decls":3,"files":2,"cache_hits":1,"cache_misses":1"#), "{app_json}");
    assert!(app_json.contains(r#""checked_tests":0"#), "{app_json}");

    // Editing only `dep`'s `test theorem` does not invalidate downstream `app`.
    dir.put(
        "dep.hthr",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntest theorem ok_priv: secret == 2 { Refl() }\ntest theorem ok_extra: pub_val == secret { Refl() }\n",
    );
    let after_edit1 = run(&["check", "--json", &app, "--root", root, "--cache", cache], true);
    assert!(after_edit1.contains(r#""checked_decls":3,"files":2,"cache_hits":1,"cache_misses":1"#), "{after_edit1}");

    // A second test-only edit now hits `dep`'s warm no-test segment too (`0` misses).
    dir.put(
        "dep.hthr",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntest theorem ok_only: secret == 2 { Refl() }\n",
    );
    let after_edit2 = run(&["check", "--json", &app, "--root", root, "--cache", cache], true);
    assert!(after_edit2.contains(r#""checked_decls":3,"files":2,"cache_hits":2,"cache_misses":0"#), "{after_edit2}");

    // Direct check of `dep` still rechecks its updated test theorem (1 test).
    let dep_after = run(&["check", &dep, "--root", root, "--cache", cache], true);
    assert!(dep_after.contains("checked 2 declarations and 1 test in 1 file"), "{dep_after}");
    assert!(dep_after.contains("cache: 0 hits, 1 misses"), "{dep_after}");
}

#[test]
fn wire_out_omits_test_theorems_and_replays() {
    let dir = TempDir::new("wire-out");
    let dep = dir.put(
        "dep.hthr",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { secret }\ntest theorem checked_only: secret == 2 { Refl() }\n",
    );
    let out = dir.0.join("dep.k1").into_os_string().into_string().unwrap();
    let root = dir.0.to_str().unwrap();
    let cache = dir.0.join("cache");
    let cache = cache.to_str().unwrap();

    let summary = run(&["check", "--wire-out", &out, &dep, "--root", root, "--cache", cache], true);
    assert!(summary.contains("checked 2 declarations and 1 test in 1 file"), "{summary}");

    let bytes = fs::read(&out).unwrap();
    let decls = wire::decode(&bytes).unwrap();
    assert_eq!(decls.len(), 2, "test theorems must not appear in wire output");

    run(&["replay", &out], true);
    run(&["replay", "--arena", &out], true);
}

#[test]
fn fmt_round_trips_test_theorem() {
    let dir = TempDir::new("fmt");
    let file = dir.put(
        "t.hthr",
        "fn   one -> Nat { 1 }\ntest   theorem   check_one :  one == 1 { Refl() }\n",
    );
    let root = dir.0.to_str().unwrap();
    let cache = dir.0.join("cache");
    let cache = cache.to_str().unwrap();

    run(&["fmt", &file, "--check"], false);
    run(&["fmt", &file, "--write"], true);
    run(&["fmt", &file, "--check"], true);
    let formatted = fs::read_to_string(&file).unwrap();
    assert!(formatted.contains("test theorem check_one"), "{formatted}");
    let out = run(&["check", &file, "--root", root, "--cache", cache], true);
    assert!(out.contains("checked 1 declaration and 1 test in 1 file"), "{out}");
}
