//! A folder for each test, in which `heather` runs as people run it.
#![allow(dead_code)]
use std::{fs, path::PathBuf, process::Command};

pub const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

/// A folder for one test, with the library's cache.
pub struct Place(pub PathBuf);

impl Place {
    pub fn new(test: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-objects-{}-{test}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }
    pub fn heather(&self, args: &[&str]) -> (bool, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(args).args(["--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
            .current_dir(&self.0).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }
    pub fn ok(&self, args: &[&str]) -> String {
        let (good, said) = self.heather(args);
        assert!(good, "{args:?}\n{said}");
        said
    }
    /// What it prints as its answer. The first build of all says something on the other stream.
    pub fn answer(&self, args: &[&str]) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(args).args(["--root", &format!("{ROOT}/lib"), "--cache", &format!("{ROOT}/target/k1-cache")])
            .current_dir(&self.0).output().unwrap();
        assert!(out.status.success(), "{args:?}\n{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    }
    /// The same for files that import one another.
    pub fn beside(&self, args: &[&str]) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(args).args(["--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
            .env("HEATHER_LIB_DIR", format!("{ROOT}/lib")).current_dir(&self.0).output().unwrap();
        let said = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
        assert!(out.status.success(), "{args:?}\n{said}");
        said
    }
    pub fn write(&self, name: &str, text: &str) { fs::write(self.0.join(name), text).unwrap() }
    pub fn read(&self, name: &str) -> String { fs::read_to_string(self.0.join(name)).unwrap() }
    pub fn run(&self, program: &str, args: &[&str]) {
        let out = Command::new(program).args(args).current_dir(&self.0).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}\n{}{}", out.status, String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.stderr.is_empty(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }
    /// The names in an object file, sorted. `T` are those that other files can use.
    pub fn symbols(&self, file: &str) -> Vec<String> {
        let out = Command::new("nm").arg(file).current_dir(&self.0).output().unwrap();
        let mut names: Vec<_> = String::from_utf8(out.stdout).unwrap().lines().map(|l| l[17..].to_owned()).collect();
        names.sort();
        names
    }
}
impl Drop for Place { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

/// For functions on words.
pub const IMPORTS: &str = "import std::word;\nimport native::native;\nimport native::forms;\n";
