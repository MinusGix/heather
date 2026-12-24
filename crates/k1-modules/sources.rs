//! Which sources decide what a check produces. `build.rs` makes the cache key
//! from them, and `tests/cache_key.rs` tests it.
use crate::sha::Sha256;
use std::{collections::BTreeSet, fs, path::{Path, PathBuf}};

/// What `crates/sat/build.rs` compiles, apart from its own crate.
const VENDORED: &str = "vendor/cadical/src";

/// Files and folders, relative to the workspace: for this crate and each one
/// that it is built from, `Cargo.toml`, `build.rs` and `src`.
pub fn covered(root: &Path, first: &str) -> Vec<String> {
    let (mut open, mut crates) = (vec![first.to_owned()], BTreeSet::new());
    while let Some(name) = open.pop() {
        if crates.insert(name.clone()) { open.extend(dependencies(root, &name)) }
    }
    let mut out: Vec<_> = crates.iter()
        .flat_map(|c| ["Cargo.toml", "build.rs", "src"].map(|part| format!("crates/{c}/{part}")))
        .chain(["Cargo.toml", "Cargo.lock", VENDORED].map(str::to_owned))
        .filter(|path| root.join(path).exists()).collect();
    out.sort();
    out
}

/// The crates of this workspace that `name` is built from. What it needs only
/// for tests doesn't count, and `Cargo.lock` covers the crates from elsewhere.
fn dependencies(root: &Path, name: &str) -> Vec<String> {
    let file = format!("crates/{name}/Cargo.toml");
    let text = fs::read_to_string(root.join(&file)).unwrap_or_else(|e| panic!("{file}: {e}"));
    let (mut section, mut out) = (String::new(), vec![]);
    for line in text.lines().map(str::trim) {
        if line.starts_with('[') { section = line.trim_matches(['[', ']']).to_owned() }
        // The key would need to know which features are on.
        assert!(section != "features", "{file}: the cache key doesn't cover features yet");
        if section.contains("dev-dependencies") || !section.contains("dependencies") { continue }
        assert!(section.ends_with("dependencies"), "{file}: write [{section}] as one line, for the cache key");
        if line.is_empty() || line.starts_with(['[', '#']) { continue }
        assert!(!line.contains("workspace") && !line.contains("optional"),
            "{file}: the cache key doesn't cover `{line}` yet");
        let Some((_, path)) = line.split_once("path = \"") else { continue };
        let path = path.split('"').next().unwrap();
        out.push(path.strip_prefix("../").filter(|name| !name.contains('/'))
            .unwrap_or_else(|| panic!("{file}: the cache key doesn't cover {path} yet")).to_owned());
    }
    out
}

/// A hash of the names and contents of all these files, as they are.
pub fn hash(root: &Path, covered: &[String], compiler: &str) -> String {
    let mut files = vec![];
    for path in covered { collect(&root.join(path), &mut files) }
    let mut sha = Sha256::new();
    let mut field = |bytes: &[u8]| {
        sha.update(&(bytes.len() as u64).to_le_bytes());
        sha.update(bytes);
    };
    field(compiler.as_bytes());
    for file in files {
        // The same on every system.
        let name: Vec<_> = file.strip_prefix(root).unwrap().iter().map(|part| part.to_str().unwrap()).collect();
        field(name.join("/").as_bytes());
        field(&fs::read(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display())));
    }
    sha.finish().iter().map(|byte| format!("{byte:02x}")).collect()
}

fn collect(path: &Path, out: &mut Vec<PathBuf>) {
    if !path.is_dir() { return out.push(path.to_owned()) }
    let mut parts: Vec<_> = fs::read_dir(path).unwrap().map(|entry| entry.unwrap().path()).collect();
    parts.sort();
    for part in parts { collect(&part, out) }
}
