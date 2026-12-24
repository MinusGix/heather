//! Checking small programs with the `heather` binary.
#![allow(dead_code)]
use std::{fs, path::PathBuf, process::Command, thread};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

/// Check each source, and give whether it passed and the output.
pub fn check(name: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-programs-{}-{name}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let run = |(i, source): (usize, &String)| {
        let file = dir.join(format!("f{i}.hthr"));
        fs::write(&file, source).unwrap();
        let out = Command::new(binary()).args(["check", "--deny-axioms", "--root"]).arg(format!("{ROOT}/lib"))
            .arg("--cache").arg(format!("{ROOT}/target/k1-cache")).arg(&file).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    };
    // The first one fills the cache.
    let mut found: Vec<_> = sources.iter().enumerate().take(1).map(run).collect();
    let rest: Vec<_> = sources.iter().enumerate().skip(1).collect();
    for some in rest.chunks(4) {
        thread::scope(|scope| {
            let runs: Vec<_> = some.iter().map(|&x| scope.spawn(move || run(x))).collect();
            found.extend(runs.into_iter().map(|x| x.join().unwrap()));
        });
    }
    fs::remove_dir_all(&dir).unwrap();
    found
}

/// Check the last of some files, which can import the others as `a`, `b` and so on.
pub fn check_files(name: &str, sources: &[String]) -> (bool, String) {
    let dir = std::env::temp_dir().join(format!("heather-files-{}-{name}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let paths: Vec<_> = sources.iter().zip('a'..).map(|(source, name)| {
        let path = dir.join(format!("{name}.hthr"));
        fs::write(&path, source).unwrap();
        path
    }).collect();
    let out = Command::new(binary()).args(["check", "--deny-axioms", "--root"]).arg(&dir)
        .arg("--cache").arg(format!("{ROOT}/target/k1-cache")).arg(paths.last().unwrap()).output().unwrap();
    fs::remove_dir_all(&dir).unwrap();
    (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
}

/// Each source has to be refused with a message that says `why`.
pub fn wrong_refusals(name: &str, imports: &str, refused: &[(&str, &str)]) {
    let sources: Vec<_> = refused.iter().map(|(source, _)| format!("{imports}{source}\n")).collect();
    let wrong: Vec<_> = refused.iter().zip(check(name, &sources)).filter(|((_, why), (ok, text))| *ok || !text.contains(why))
        .map(|((source, why), (_, text))| format!("{source}\nexpected `{why}` in\n{text}")).collect();
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), refused.len(), wrong.join("\n\n"));
}
