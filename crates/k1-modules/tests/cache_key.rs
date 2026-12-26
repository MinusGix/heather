//! What the computed cache key covers.
#[path = "../../elab-v2-arena/src/sha.rs"]
#[allow(dead_code)]
mod sha;
#[path = "../sources.rs"]
mod sources;
use std::{fs, path::{Path, PathBuf}};

/// A workspace where `top` is built from `middle`, and `middle` from `low`.
/// `top` needs `helper` for its tests only.
struct Workspace(PathBuf);
impl Workspace {
    fn new(name: &str) -> Self {
        let w = Self(std::env::temp_dir().join(format!("heather-cache-key-{name}-{}", std::process::id())));
        let _ = fs::remove_dir_all(&w.0);
        w.write("Cargo.toml", "[workspace]");
        w.write("Cargo.lock", "one");
        w.write("vendor/cadical/src/solver.cpp", "one");
        w.write("crates/top/Cargo.toml", "[dependencies]\nmiddle = { path = \"../middle\" }\n\n[dev-dependencies]\nhelper = { path = \"../helper\" }\n");
        w.write("crates/middle/Cargo.toml", "[dependencies]\n\n[build-dependencies]\nlow = { package = \"x\", path = \"../low\" }\ncc = \"1\"\n");
        for name in ["low", "helper"] { w.write(&format!("crates/{name}/Cargo.toml"), "[package]") }
        for name in ["top", "middle", "low", "helper"] { w.write(&format!("crates/{name}/src/lib.rs"), "one") }
        w
    }
    fn write(&self, path: &str, text: &str) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fn key(&self) -> String { sources::hash(&self.0, &sources::covered(&self.0, "top"), "rustc 1") }
}
impl Drop for Workspace {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[test]
fn the_key_follows_every_source_that_decides_a_result() {
    let w = Workspace::new("covered");
    let mut last = w.key();
    assert_eq!(last, w.key());
    for path in ["crates/top/src/lib.rs", "crates/middle/src/lib.rs", "crates/low/src/lib.rs", "crates/low/src/deep/er.hthr",
        "crates/low/build.rs", "crates/low/Cargo.toml", "vendor/cadical/src/solver.cpp", "Cargo.toml", "Cargo.lock"]
    {
        w.write(path, "[package] # two");
        let key = w.key();
        assert_ne!(last, key, "{path}");
        last = key;
    }
    // A name counts too, and so does the compiler.
    fs::rename(w.0.join("crates/low/src/lib.rs"), w.0.join("crates/low/src/main.rs")).unwrap();
    assert_ne!(last, w.key());
    assert_ne!(w.key(), sources::hash(&w.0, &sources::covered(&w.0, "top"), "rustc 2"));
}

#[test]
fn tests_and_their_crates_do_not_change_the_key() {
    let w = Workspace::new("others");
    let key = w.key();
    for path in ["crates/helper/src/lib.rs", "crates/top/tests/all.rs", "crates/top/README.md", "lib/std/core.hthr"] {
        w.write(path, "two");
        assert_eq!(key, w.key(), "{path}");
    }
}

#[test]
fn a_manifest_that_the_key_cannot_follow_is_refused() {
    for (text, reason) in [
        ("[features]\nfast = []", "features"),
        ("[dependencies]\nlow = { workspace = true }", "`low = { workspace = true }`"),
        ("[dependencies]\nlow = { path = \"../low\", optional = true }", "optional"),
        ("[dependencies]\nlow = { path = \"../../elsewhere\" }", "../../elsewhere"),
        ("[dependencies.low]\npath = \"../low\"", "[dependencies.low]"),
    ] {
        let w = Workspace::new("refused");
        w.write("crates/middle/Cargo.toml", text);
        let error = std::panic::catch_unwind(|| sources::covered(&w.0, "top")).unwrap_err();
        let error = error.downcast_ref::<String>().unwrap();
        assert!(error.starts_with("crates/middle/Cargo.toml: ") && error.contains(reason), "{error}");
    }
}

#[test]
fn the_checker_is_covered() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let covered = sources::covered(&root, "k1-modules");
    for name in ["k1", "k1-arena", "k1-nat", "k1-omega", "k1-derive", "k1-tactics", "k1-store", "sat", "syntax-v2", "elab-v2-arena", "k1-modules"] {
        assert!(covered.contains(&format!("crates/{name}/src")), "{name}: {covered:?}");
    }
    assert!(covered.iter().any(|path| path == "vendor/cadical/src"));
}
