//! The fast kernel remembers the type of a term, and the value of a call, for all
//! contexts that agree on the variables in it. Here it doubts that. It works each of
//! them out again in every other context where it comes up in the library. Both types
//! have to be spelled the same, and both values have to be the same in every part.
use heather_k1::wire;
use heather_k1_modules::{build_files, files};
use std::{fs, path::{Path, PathBuf}};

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
        let sources = files::discover_all(&paths.iter().map(|p| p.as_path()).collect::<Vec<_>>(), &root.join("lib")).unwrap();
        let build = build_files(&root.join("target/k1-cache"), &sources).unwrap();
        let linked = build.link(build.batches.iter().flatten().map(String::as_str)).unwrap();
        let limits = wire::Limits { fuel: u64::MAX, nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX };
        let compared = k1_arena::replay_doubting(&wire::encode(&linked.decls).unwrap(), limits).unwrap();
        println!("{parts:?}: {compared:?} in {} declarations", linked.decls.len());
        assert!(compared.types > 500_000 && compared.computed > 100_000 && compared.unfinished == 0, "{compared:?}");
    })
}

#[test]
fn what_is_remembered_holds_in_std() { doubt(&["std"]) }

#[test]
fn what_is_remembered_holds_in_native() { doubt(&["native"]) }

#[test]
fn what_is_remembered_holds_in_x86_and_k1() { doubt(&["x86", "k1"]) }
