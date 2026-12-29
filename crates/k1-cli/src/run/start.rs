//! Start a program that calls one function and writes what it got. The compiler in the library makes the
//! file, and `Elf::Runs` in lib/native/executable/runs.hthr says what it does.
use super::super::build::Scratch;
use std::{fs, io::{self, Write}, os::unix::{fs::OpenOptionsExt, process::ExitStatusExt}, process::{Command, Stdio}};

/// ELF64 constants needed to locate the load segments of a compiled program.
const PT_LOAD: u32 = 1;
const PF_W: u32 = 2;
/// The words of a result, which come first in the writable data segment.
const WORDS: usize = 9;
/// How Linux numbers the signal SIGILL.
const ILLEGAL: i32 = 4;

struct LoadSegment { flags: u32, offset: usize, vaddr: u64, filesz: usize }

fn read_u16(bytes: &[u8], at: usize) -> Option<u16> { Some(u16::from_le_bytes(bytes.get(at..at.checked_add(2)?)?.try_into().ok()?)) }
fn read_u32(bytes: &[u8], at: usize) -> Option<u32> { Some(u32::from_le_bytes(bytes.get(at..at.checked_add(4)?)?.try_into().ok()?)) }
fn read_u64(bytes: &[u8], at: usize) -> Option<u64> { Some(u64::from_le_bytes(bytes.get(at..at.checked_add(8)?)?.try_into().ok()?)) }

/// Parse all `PT_LOAD` program headers of an ELF64 executable.
fn load_segments(elf: &[u8]) -> Option<Vec<LoadSegment>> {
    if elf.get(..4) != Some(b"\x7fELF") { return None }
    let phoff = usize::try_from(read_u64(elf, 32)?).ok()?;
    let phentsize = usize::from(read_u16(elf, 54)?);
    let phnum = usize::from(read_u16(elf, 56)?);
    if phentsize < 56 { return None }
    let mut segments = Vec::with_capacity(phnum);
    for i in 0..phnum {
        let base = phoff.checked_add(i.checked_mul(phentsize)?)?;
        if read_u32(elf, base)? != PT_LOAD { continue }
        let flags = read_u32(elf, base.checked_add(4)?)?;
        let offset = usize::try_from(read_u64(elf, base.checked_add(8)?)?).ok()?;
        let vaddr = read_u64(elf, base.checked_add(16)?)?;
        let filesz = usize::try_from(read_u64(elf, base.checked_add(32)?)?).ok()?;
        segments.push(LoadSegment { flags, offset, vaddr, filesz });
    }
    Some(segments)
}

/// The file, with the writable data segment as it was after the call.
pub struct Answer { bytes: Vec<u8>, data_offset: usize, segments: Vec<LoadSegment> }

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
    let segments = load_segments(program).ok_or_else(|| "the program is not an ELF64 executable".to_owned())?;
    let data = segments.iter().find(|s| s.flags & PF_W != 0).ok_or_else(|| "the program has no writable data segment".to_owned())?;
    let (data_offset, data_filesz) = (data.offset, data.filesz);
    let out = started(program, |command| command.stdin(Stdio::null()).output())?;
    if out.status.signal() == Some(ILLEGAL) { return Ok(None) }
    let mut after = program.to_vec();
    match data_offset.checked_add(out.stdout.len()).and_then(|end| after.get_mut(data_offset..end)) {
        Some(buf) if out.status.success() && out.stdout.len() >= 8 * WORDS && out.stdout.len() <= data_filesz => buf.copy_from_slice(&out.stdout),
        _ => return Err(format!("it stopped: {}", out.status)),
    }
    Ok(Some(Answer { bytes: after, data_offset, segments }))
}

impl Answer {
    pub fn words(&self) -> impl Iterator<Item = u64> + '_ {
        self.bytes[self.data_offset..].as_chunks::<8>().0[..WORDS].iter().map(|word| u64::from_le_bytes(*word))
    }

    /// Items of this many bytes. A function can only return a part of an array that it was given, or of a
    /// table of constants.
    pub fn array(&self, address: u64, length: u64, bytes: usize) -> Option<Vec<u64>> {
        if length == 0 { return Some(vec![]) }
        let size = usize::try_from(length).ok()?.checked_mul(bytes)?;
        let start = self.segments.iter().find_map(|s| {
            let rel = usize::try_from(address.checked_sub(s.vaddr)?).ok()?;
            (rel.checked_add(size)? <= s.filesz).then_some(s.offset.checked_add(rel)?)
        })?;
        let items = self.bytes.get(start..start.checked_add(size)?)?.chunks(bytes);
        Some(items.map(|item| item.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b))).collect())
    }
}
