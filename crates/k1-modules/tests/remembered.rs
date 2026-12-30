//! The fast kernel remembers the type of a term, and the value of a call, for all
//! contexts that agree on the variables in it. Here it doubts that. It works each of
//! them out again in every other context where it comes up in the library. Both types
//! have to be spelled the same, and both values have to be the same in every part.
use heather_k1::wire;
use heather_k1_modules::{build_files, files};
use std::{fs, path::{Path, PathBuf}, sync::{Condvar, Mutex}};

/// Each doubting arena holds tens of millions of interned nodes (~3-4 GiB).
/// Running all three suites at once from a warm cache can cross `scripts/test`'s
/// 12 GiB `ulimit -v`, so cap concurrent `replay_doubting` arenas to two.
static GATE: (Mutex<usize>, Condvar) = (Mutex::new(0), Condvar::new());

struct Slot;
impl Slot {
    fn acquire() -> Self {
        let mut active = GATE.0.lock().unwrap_or_else(|e| e.into_inner());
        while *active >= 2 { active = GATE.1.wait(active).unwrap_or_else(|e| e.into_inner()); }
        *active += 1;
        Slot
    }
}
impl Drop for Slot {
    fn drop(&mut self) {
        let mut active = GATE.0.lock().unwrap_or_else(|e| e.into_inner());
        *active -= 1;
        GATE.1.notify_one();
    }
}

fn modules(path: PathBuf, found: &mut Vec<PathBuf>) {
    if path.is_dir() {
        for entry in fs::read_dir(path).unwrap() { modules(entry.unwrap().path(), found) }
    } else if path.extension().is_some_and(|x| x == "hthr") { found.push(path) }
}

fn doubt(parts: &[&str]) {
    heather_k1::nesting::deep(|| {
        let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
        let mut paths = vec![];
        for part in parts { modules(root.join("lib").join(part), &mut paths) }
        paths.sort();
        let (bytes, decls) = {
            let sources = files::discover_all(&paths.iter().map(|p| p.as_path()).collect::<Vec<_>>(), &root.join("lib")).unwrap();
            let build = build_files(&root.join("target/k1-cache"), &sources).unwrap();
            let linked = build.link(build.batches.iter().flatten().map(String::as_str)).unwrap();
            (wire::encode(&linked.decls).unwrap(), linked.decls.len())
        };
        let limits = wire::Limits { fuel: u64::MAX, nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX };
        let compared = {
            let _slot = Slot::acquire();
            k1_arena::replay_doubting(&bytes, limits).unwrap()
        };
        println!("{parts:?}: {compared:?} in {decls} declarations");
        assert!(compared.types > 500_000 && compared.computed > 100_000 && compared.unfinished == 0, "{compared:?}");
    })
}

#[test]
fn what_is_remembered_holds_in_std() { doubt(&["std"]) }

#[test]
fn what_is_remembered_holds_in_native() { doubt(&["native"]) }

#[test]
fn what_is_remembered_holds_in_x86_and_k1() { doubt(&["x86", "k1"]) }
