//! The fast kernel remembers the type of a term, and the value of a call, for all
//! contexts that agree on the variables in it. Here it doubts that. It works each of
//! them out again in every other context where it comes up in the library. Both types
//! have to be spelled the same, and both values have to be the same in every part.
use heather_k1_modules::{build_files, files};
use std::{fs, path::{Path, PathBuf}, sync::{Condvar, Mutex}, thread};

/// Cap concurrent doubting suites so `scripts/test`'s 12 GiB `ulimit -v` has
/// ample headroom even when multiple suites run in parallel with worker threads.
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
        let (doubting, count) = {
            let sources = files::discover_all(&paths.iter().map(|p| p.as_path()).collect::<Vec<_>>(), &root.join("lib")).unwrap();
            let build = build_files(&root.join("target/k1-cache"), &sources).unwrap();
            build.doubting().unwrap()
        };
        let threads = thread::available_parallelism().map_or(2, usize::from).clamp(2, 6);
        let compared = {
            let _slot = Slot::acquire();
            doubting.finish(threads).unwrap()
        };
        println!("{parts:?}: {compared:?} in {count} declarations");
        assert!(compared.types > 500_000 && compared.computed > 100_000 && compared.unfinished == 0, "{compared:?}");
    })
}

#[test]
fn what_is_remembered_holds_in_std() { doubt(&["std"]) }

#[test]
fn what_is_remembered_holds_in_native() { doubt(&["native"]) }

#[test]
fn what_is_remembered_holds_in_x86_and_k1() { doubt(&["x86", "k1"]) }
