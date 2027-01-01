//! `heather processor` measures short loops. What they take depends on the machine and on what else runs there, so
//! this only looks whether everything is there, and whether the numbers are possible.
use std::{fs, process::Command};

#[test]
fn a_measured_profile_can_be_read_again() {
    let dir = std::env::temp_dir().join(format!("heather-processor-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let measure = |from: &str, out: &str| {
        let done = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(&dir).args(["processor", "--quick", "--from", from, "--out", out]).output().unwrap();
        let said = String::from_utf8([done.stdout, done.stderr].concat()).unwrap();
        assert!(done.status.success(), "{said}");
        said
    };
    let said = measure("zen3", "first.toml");
    assert!(said.contains("a load from the first cache") && said.contains("In Heather: Speeds { all: "), "{said}");
    // One profile can be where another begins.
    measure("first.toml", "second.toml");
    let text = fs::read_to_string(dir.join("second.toml")).unwrap();
    assert_eq!(text.matches("[measured]\n").count(), 1, "{text}");
    let measured = text.split_once("[measured]\n").expect("what the loops took").1;
    let took = |name: &str| measured.lines().find_map(|l| l.strip_prefix(&format!("\"{name}\" = "))?.parse::<f64>().ok()).unwrap_or_else(|| panic!("no loop `{name}` in\n{text}"));
    // An addition is what a cycle is measured by, and no processor multiplies in one.
    assert!((0.7..2.0).contains(&took("add r,r")) && took("imul r,r") > 1.5 && took("memory") > took("the first cache"), "{measured}");
    // A project names one beside its heather.toml, and a mistake is shown there.
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/main.hthr"), "").unwrap();
    fs::write(dir.join("heather.toml"), "[package]\nname = \"a\"\n\n[build]\nexports = [\"main::f\"]\nprocessor = \"third.toml\"\n").unwrap();
    let done = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(&dir).arg("build").output().unwrap();
    let said = String::from_utf8(done.stderr).unwrap();
    assert!(said.starts_with("heather.toml:6:13: error: third.toml: ") && said.contains("golden_cove and zen3"), "{said}");
    fs::remove_dir_all(&dir).unwrap();
}

/// profiles/loops.txt and driver.s have their instructions as text and in bytes.
#[test]
fn the_bytes_are_those_of_the_instructions() {
    let done = Command::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../scripts/clock")).args(["--encode", "--check"]).output().unwrap();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
}
