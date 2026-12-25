//! `heather owned`, the trial of a check of ownership: `owned.hthr` says on its own lines what is refused.
use std::process::Command;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

#[test]
fn it_refuses_the_marked_lines_and_no_other() {
    let file = format!("{ROOT}/crates/k1-cli/tests/owned.hthr");
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(["owned", &file, "--cache", &format!("{ROOT}/target/k1-cache")]).output().unwrap();
    let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let path = std::fs::canonicalize(&file).unwrap();
    // Each refusal begins its line with the place. What spoiled the value is below it, indented.
    let line = |s: &str| s.strip_prefix(&format!("{}:", path.display())).map(|rest| (rest.split(':').next().unwrap().parse::<usize>().unwrap(), rest.contains("without views")));
    let mut found: Vec<_> = said.lines().filter_map(line).collect();
    found.sort();
    let text = std::fs::read_to_string(&file).unwrap();
    let marked: Vec<_> = text.lines().enumerate().skip(2).filter(|(_, l)| l.contains("// REFUSED")).map(|(i, l)| (i + 1, l.contains("UNLESS VIEWS"))).collect();
    assert!(marked.len() > 10);
    assert_eq!(found, marked, "{said}");
    assert!(!said.contains("can't find") && !said.contains("without a type"), "{said}");
}
