//! The checker in Lean (`lean/k1`), the one with a proof that what it accepts follows the rules. It needs Lean, which
//! `elan` installs. Without it nothing is checked, and the output says so.
use heather_k1::{Decl, wire};
use heather_k1_modules::{build_files, files};
use std::{env, fs, io::{self, Write}, path::{Path, PathBuf}, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn lake() -> Option<PathBuf> {
    let elan = env::var_os("HOME").map(|home| Path::new(&home).join(".elan/bin"));
    env::split_paths(&env::var_os("PATH").unwrap_or_default()).chain(elan).map(|folder| folder.join("lake")).find(|file| file.is_file())
}

/// `eprintln!` in a test that passes isn't shown. This is.
fn say(line: &str) { io::stderr().write_all(format!("== {line} ==\n").as_bytes()).unwrap() }

/// What the checker prints about these declarations, and whether it accepted them all.
fn check(checker: &Path, name: &str, decls: &[Decl]) -> (String, bool) {
    let path = env::temp_dir().join(format!("heather-lean-{}-{name}.k1", std::process::id()));
    fs::write(&path, wire::encode(decls).unwrap()).unwrap();
    let out = Command::new(checker).arg(&path).arg("100000").output().unwrap();
    fs::remove_file(&path).unwrap();
    (String::from_utf8([out.stdout, out.stderr].concat()).unwrap(), out.status.success())
}

#[test]
fn std_core_in_the_checker_in_lean() {
    let Some(lake) = lake() else {
        return say("SKIPPED std_core_in_the_checker_in_lean: Lean isn't installed (https://lean-lang.org/install)");
    };
    let folder = Path::new(ROOT).join("lean/k1");
    // The first build takes minutes, because it checks the proofs about the checker.
    let out = Command::new(lake).args(["build", "check"]).current_dir(&folder).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&[out.stdout, out.stderr].concat()));
    let checker = folder.join(".lake/build/bin/check");

    let lib = Path::new(ROOT).join("lib");
    let sources = files::discover_all(&[lib.join("std/core.hthr").as_path()], &lib).unwrap();
    let build = build_files(&Path::new(ROOT).join("target/k1-cache"), &sources).unwrap();
    let mut decls = build.link(build.batches.iter().flatten().map(String::as_str)).unwrap().decls;
    let (said, accepted) = check(&checker, "core", &decls);
    assert!(accepted && said.contains(&format!("{} declarations", decls.len())), "{said}");
    say(&format!("Lean accepts the {} declarations of std/core", decls.len()));

    // The last definition with the type of an earlier one.
    let types: Vec<_> = decls.iter().enumerate()
        .filter_map(|(n, d)| match d { Decl::Def { univ_params: 0, ty, .. } => Some((n, ty.clone())), _ => None }).collect();
    let (last, ty) = types.last().unwrap();
    let other = types.iter().map(|(_, other)| other).find(|other| *other != ty).unwrap();
    let Decl::Def { ty, .. } = &mut decls[*last] else { unreachable!() };
    *ty = other.clone();
    let (said, accepted) = check(&checker, "wrong", &decls);
    assert!(!accepted && said.contains(&format!("{last} (global")) && said.contains("refused: "), "{said}");
}
