//! The programs of `bench` that compiled in the last run of `scripts/race` still
//! compile, and give the answers of the same programs in C.
use std::process::Command;

#[test]
fn programs_in_bench_give_the_answers_of_c() {
    let out = Command::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../scripts/race")).arg("--check").env("HEATHER", env!("CARGO_BIN_EXE_heather")).output().unwrap();
    let said = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    assert!(out.status.success() && said.contains("all versions give the same answers"), "{}\n{said}", out.status);
}
