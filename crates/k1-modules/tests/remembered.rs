//! The fast kernel remembers a type for all contexts that agree on the variables of
//! the term. Here it doubts that. It works out each type of the library again in every
//! other context where the term comes up, and both have to be spelled the same.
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
        println!("{parts:?}: compared {compared} types of {} declarations", linked.decls.len());
        assert!(compared > 500_000, "{compared}");
    })
}

#[test]
fn types_hold_wherever_they_are_remembered_in_std() { doubt(&["std"]) }

#[test]
fn types_hold_wherever_they_are_remembered_in_native() { doubt(&["native"]) }

#[test]
fn types_hold_wherever_they_are_remembered_in_x86_and_k1() { doubt(&["x86", "k1"]) }
