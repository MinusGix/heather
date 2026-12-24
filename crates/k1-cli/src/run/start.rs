//! A program that calls one function and writes back what it got. It is for
//! Linux on x86-64 and needs no linker and no C library.
use super::super::build::Scratch;
use std::{fs, io::Write, os::unix::{fs::OpenOptionsExt, process::ExitStatusExt}, process::{Command, Stdio}};

/// What goes in a register. An array goes to memory, and a call gets its
/// address and its length.
pub enum Argument { Word(u64), Array { bytes: Vec<u8>, length: usize } }

/// The registers that a call leaves for its caller, in the order of their
/// numbers, and the memory with the arrays after the call.
pub struct Answer { registers: [u64; SAVED.len()], memory: Vec<u8> }

const CODE: u64 = 0x40_0000;
const DATA: u64 = 0x1_0000_0000;
const PAGE: usize = 4096;
/// How Linux numbers the signal SIGILL.
const ILLEGAL: i32 = 4;
/// How x86 numbers rdi, rsi, rdx, rcx, r8 and r9, which carry the arguments,
/// and rax, rcx, rdx, rsi, rdi, r8, r9, r10 and r11, which a call may change.
const PASSED: [u8; 6] = [7, 6, 2, 1, 8, 9];
const SAVED: [u8; 9] = [0, 1, 2, 6, 7, 8, 9, 10, 11];
const RAX: u8 = 0;
const RDX: u8 = 2;
const RBX: u8 = 3;
const RSI: u8 = 6;
const RDI: u8 = 7;

/// `mov register, value`
fn set(out: &mut Vec<u8>, register: u8, value: u64) {
    out.extend([0x48 | register >> 3, 0xb8 | register & 7]);
    out.extend(value.to_le_bytes())
}

/// The file. The call goes to `start` in the code, and `memory` begins with room for the registers.
fn program(code: &[u8], start: usize, passed: &[u64], memory: &[u8]) -> Vec<u8> {
    let mut text = Vec::new();
    for (&register, &value) in PASSED.iter().zip(passed) { set(&mut text, register, value) }
    text.push(0xe8); // call, past what follows
    let call = text.len();
    text.extend([0; 4]);
    set(&mut text, RBX, DATA);
    for (i, register) in SAVED.iter().enumerate() {
        text.extend([0x48 | register >> 3 << 2, 0x89, 0x43 | (register & 7) << 3, i as u8 * 8]); // mov [rbx + 8 * i], register
    }
    // write(1, memory), then exit(0).
    for (register, value) in [(RAX, 1), (RDI, 1), (RSI, DATA), (RDX, memory.len() as u64)] { set(&mut text, register, value) }
    text.extend([0x0f, 0x05]);
    for (register, value) in [(RAX, 60), (RDI, 0)] { set(&mut text, register, value) }
    text.extend([0x0f, 0x05]);
    let distance = (text.len() + start - call - 4) as u32;
    text[call..call + 4].copy_from_slice(&distance.to_le_bytes());
    text.extend(code);

    // The header, one row each for the code and the memory, and a stack that can't be run.
    const HEADERS: usize = 64 + 3 * 56;
    let data = (HEADERS + text.len()).next_multiple_of(PAGE);
    let mut out = b"\x7fELF\x02\x01\x01".to_vec();
    out.resize(16, 0);
    let mut number = |value: u64, size: usize| out.extend(&value.to_le_bytes()[..size]);
    for (value, size) in [(2, 2), (62, 2), (1, 4), (CODE + HEADERS as u64, 8), (64, 8), (0, 8), (0, 4), (64, 2), (56, 2), (3, 2), (0, 2), (0, 2), (0, 2)] { number(value, size) }
    for (kind, flags, at, address, size) in [(1, 5, 0, CODE, HEADERS + text.len()), (1, 6, data, DATA, memory.len()), (0x6474_e551, 6, 0, 0, 0)] {
        for (value, size) in [(kind, 4), (flags, 4), (at as u64, 8), (address, 8), (address, 8), (size as u64, 8), (size as u64, 8), (PAGE as u64, 8)] { number(value, size) }
    }
    out.extend(text);
    out.resize(data, 0);
    out.extend(memory);
    out
}

/// Call the code at `start`. There is no answer if a precondition didn't hold, since that ends the
/// program with an illegal instruction.
pub fn call(code: &[u8], start: usize, arguments: &[Argument]) -> Result<Option<Answer>, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("the code is for Linux on x86-64, and this is another system".into())
    }
    let mut memory = vec![0; 8 * SAVED.len()];
    let mut passed = Vec::new();
    for argument in arguments {
        match argument {
            Argument::Word(word) => passed.push(*word),
            Argument::Array { bytes, length } => {
                passed.extend([DATA + memory.len() as u64, *length as u64]);
                memory.extend(bytes);
                memory.resize(memory.len().next_multiple_of(8), 0);
            }
        }
    }
    if passed.len() > PASSED.len() { return Err(format!("its arguments take {} registers, and there are {}", passed.len(), PASSED.len())) }
    let dir = Scratch::new()?;
    let path = dir.0.join("program");
    let failed = |e| format!("cannot start {}: {e}", path.display());
    let mut file = fs::OpenOptions::new().write(true).create_new(true).mode(0o700).open(&path).map_err(failed)?;
    file.write_all(&program(code, start, &passed, &memory)).map_err(failed)?;
    drop(file);
    let out = Command::new(&path).stdin(Stdio::null()).output().map_err(failed)?;
    if out.status.signal() == Some(ILLEGAL) { return Ok(None) }
    if !out.status.success() || out.stdout.len() != memory.len() { return Err(format!("it stopped: {}", out.status)) }
    let (registers, _) = out.stdout.as_chunks::<8>();
    let registers = std::array::from_fn(|i| u64::from_le_bytes(registers[i]));
    Ok(Some(Answer { registers, memory: out.stdout }))
}

impl Answer {
    /// The words of the result, one after another. If there are several ways to
    /// return, `way` says which one it was, and they come after it.
    pub fn words(&self, ways: usize) -> (usize, impl Iterator<Item = u64> + '_) {
        // `system_v` in lib/native/machine/routine.hthr.
        let (way, order): (_, &[usize]) = if ways == 1 { (0, &[0, 2, 1, 3, 4, 5, 6, 7, 8]) } else { (self.registers[0] as usize, &[2, 1, 3, 4, 5, 6, 7, 8]) };
        (way, order.iter().map(|&i| self.registers[i]))
    }

    /// Items of this many bytes. A function can only return a part of an array that it was given.
    pub fn array(&self, address: u64, length: u64, bytes: usize) -> Option<Vec<u64>> {
        if length == 0 { return Some(vec![]) }
        let start = usize::try_from(address.checked_sub(DATA)?).ok()?;
        let size = usize::try_from(length).ok()?.checked_mul(bytes)?;
        let items = self.memory.get(start..start.checked_add(size)?)?.chunks(bytes);
        Some(items.map(|item| item.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b))).collect())
    }
}
