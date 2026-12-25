//! Start a program that calls one function and writes what it got. The compiler in the library makes the
//! file, and `Elf::Runs` in lib/native/executable/runs.hthr says what it does.
use super::super::build::Scratch;
use std::{fs, io::{self, Write}, os::unix::{fs::OpenOptionsExt, process::ExitStatusExt}, process::{Command, Stdio}};

/// Where the program has its data and its code in memory: at these addresses plus the place in the
/// file (lib/native/executable/program.hthr).
const DATA: u64 = 0x40_0000;
const CODE: u64 = 0x1_0000_0000;
/// The headers, which come before the data in the file.
const HEADERS: usize = 232;
/// The words of a result, which come first in the data.
const WORDS: usize = 9;
/// How Linux numbers the signal SIGILL.
const ILLEGAL: i32 = 4;

/// The file, with the data as it was after the call.
pub struct Answer(Vec<u8>);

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

/// Start a whole program, which has this terminal. It decides how `heather` ends.
pub fn program(program: &[u8]) -> Result<(), String> {
    let status = started(program, Command::status)?;
    match status.code() {
        Some(0) => Ok(()),
        Some(code) => std::process::exit(code),
        None => Err(format!("the program was stopped: {status}")),
    }
}

/// There is no answer if a precondition didn't hold, since that ends the program with an illegal instruction.
pub fn start(program: &[u8]) -> Result<Option<Answer>, String> {
    let out = started(program, |command| command.stdin(Stdio::null()).output())?;
    if out.status.signal() == Some(ILLEGAL) { return Ok(None) }
    let mut after = program.to_vec();
    match after.get_mut(HEADERS..HEADERS + out.stdout.len()) {
        Some(data) if out.status.success() && out.stdout.len() >= 8 * WORDS => data.copy_from_slice(&out.stdout),
        _ => return Err(format!("it stopped: {}", out.status)),
    }
    Ok(Some(Answer(after)))
}

impl Answer {
    pub fn words(&self) -> impl Iterator<Item = u64> + '_ {
        self.0[HEADERS..].as_chunks::<8>().0[..WORDS].iter().map(|word| u64::from_le_bytes(*word))
    }

    /// Items of this many bytes. A function can only return a part of an array that it was given, or of a
    /// table of constants.
    pub fn array(&self, address: u64, length: u64, bytes: usize) -> Option<Vec<u64>> {
        if length == 0 { return Some(vec![]) }
        let start = usize::try_from(address.checked_sub(CODE).or(address.checked_sub(DATA))?).ok()?;
        let size = usize::try_from(length).ok()?.checked_mul(bytes)?;
        let items = self.0.get(start..start.checked_add(size)?)?.chunks(bytes);
        Some(items.map(|item| item.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b))).collect())
    }
}
