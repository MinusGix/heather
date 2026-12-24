//! All programs of `bench` compile, and give the answers of the same programs in C.
use std::process::Command;

#[test]
fn programs_in_bench_give_the_answers_of_c() {
    let out = Command::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../scripts/race")).arg("--check").env("HEATHER", env!("CARGO_BIN_EXE_heather")).output().unwrap();
    let said = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    assert!(out.status.success() && said.contains("all versions give the same answers"), "{}\n{said}", out.status);
}

/// `compiled.hthr` joins two theorems: the program computes the product of the matrices, and
/// the machine code computes what the program does.
#[test]
fn matmul_in_machine_code_is_the_product_of_matrices() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root)
        .args(["check", "--deny-axioms", "--cache", "target/k1-cache", "bench/programs/matmul/compiled.hthr"]).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8([out.stdout, out.stderr].concat()).unwrap());
}

/// `time.hthr` beside a program says how long it takes at most, or how often it looks at a byte.
/// It is about the program that the race compiles, so whoever changes that hears of it here.
#[test]
fn times_of_programs_hold() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let mut files: Vec<_> = std::fs::read_dir(root.join("bench/programs")).unwrap()
        .map(|folder| folder.unwrap().path().join("time.hthr")).filter(|file| file.exists()).collect();
    files.sort();
    assert!(files.len() >= 4, "{files:?}");
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root)
        .args(["check", "--deny-axioms", "--cache", "target/k1-cache"])
        .args(files.iter().map(|file| file.strip_prefix(root).unwrap())).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8([out.stdout, out.stderr].concat()).unwrap());
}
