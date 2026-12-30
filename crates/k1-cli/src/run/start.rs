//! Start a compiled `Standalone` Linux executable produced by Heather.
use super::super::build::Scratch;
use std::{fs, io::{self, Write}, os::unix::fs::OpenOptionsExt, process::{Command, Stdio}};

/// Write a program to a file, and start it with `with`.
fn started<T>(program: &[u8], with: impl FnOnce(&mut Command) -> io::Result<T>) -> Result<T, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("the code is for Linux on x86-64, and this is another system".into())
    }
    let dir = Scratch::new()?;
    let path = dir.0.join("program");
    let failed = |e| format!("cannot start {}: {e}", path.display());
    let mut file = fs::OpenOptions::new().write(true).create_new(true).mode(0o700).open(&path).map_err(failed)?;
    file.write_all(program).map_err(failed)?;
    drop(file);
    with(&mut Command::new(&path)).map_err(failed)
}

/// What a program writes that reads nothing.
pub fn output(program: &[u8]) -> Result<Vec<u8>, String> {
    let out = started(program, |command| command.stdin(Stdio::null()).output())?;
    if out.status.success() { Ok(out.stdout) } else { Err(format!("the program was stopped: {}", out.status)) }
}

/// Start a whole program, which has this terminal and receives `args`. Returns its exit status.
pub fn program(program: &[u8], args: &[&str]) -> Result<i32, String> {
    let status = started(program, |command| command.args(args).status())?;
    status.code().ok_or_else(|| format!("the program was stopped: {status}"))
}
