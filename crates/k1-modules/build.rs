//! Computes the part of every cache key that stands for the checker itself.
//! README.md says what it covers.
use std::{env, path::Path, process::Command};

#[path = "../elab-v2-arena/src/sha.rs"]
#[allow(dead_code)]
mod sha;
mod sources;

fn main() {
    println!("cargo:rerun-if-env-changed=HEATHER_CACHE_KEY");
    println!("cargo:rerun-if-changed=sources.rs");
    println!("cargo:rerun-if-changed=build.rs");
    let root = Path::new("../..").canonicalize().unwrap();
    let covered = sources::covered(&root, "k1-modules");
    for path in &covered { println!("cargo:rerun-if-changed={}", root.join(path).display()) }
    // For comparing the caches of two builds, which otherwise differ in every
    // file. Never equal to a computed key.
    let key = env::var("HEATHER_CACHE_KEY").ok().filter(|key| !key.is_empty()).map_or_else(|| {
        let rustc = Command::new(env::var("RUSTC").unwrap()).arg("-vV").output().unwrap();
        let compiler = format!("{}{}", String::from_utf8(rustc.stdout).unwrap(), env::var("TARGET").unwrap());
        sources::hash(&root, &covered, &compiler)
    }, |key| format!("chosen/{key}"));
    println!("cargo:rustc-env=CACHE_KEY=K1DB/{key}");
}
