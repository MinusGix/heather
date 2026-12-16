//! The files `heather compile-owned` writes around an `owned fn`'s lowered
//! program (`crates/cli/src/owned.rs` reads the program; this module only
//! lays bytes out): a static Linux x86-64 ELF and a System V assembly file,
//! and the arguments a written ELF starts with.
//!
//! What is certified and what is not (docs/native/owned-native-cli.md):
//!
//! - **Certified**: the program's bytes, and in the ELF's default harness
//!   the start code after them, are `Program::lower_started`'s (the
//!   certificate states the literal by `refl`, and `lower_started_runs` /
//!   `lower_program_tracks` at those bytes). Direct System V symbols also
//!   have a checked register extension prefix (`SysvEntry`).
//! - **Outside the proof**, written here: the ELF's headers and its data
//!   segment; the prelude that loads the arguments into the entry's
//!   registers before the verified start code (the start theorem's premise
//!   `stack.Passed(args, …)` is what it establishes); the `--report`
//!   harness, which replaces the start code with a call that writes the
//!   answer words and the written buffers to stdout; and the `.s` file's
//!   System V shims that jump or require a frame.
//!
//! The entry's calling convention is the bytes level's
//! (`bytes_level_plan`'s `Routine::plan`, `function_ir_lower_calls`'
//! `stack_registers`): its first six words in System V's argument registers
//! (RDI, RSI, RDX, RCX, R8, R9), further words on the stack just above
//! its return address. Up to two are read into R10 and R11. Wider
//! entries copy the stacked words to private frame slots. Its answers are in
//! `result_registers()` (RAX, RDX, RCX, RSI, RDI, R8, R9, R10, R11), the
//! stack's floor in RBP (`floor_register()`), which a guarded call compares
//! against before it spends stack. A sequence parameter is two words (its
//! first element's address and its element count), a record one (its
//! address); a word is itself.
use std::fmt::Write as _;

/// `argument_registers()`, by x86 register number: the entry's first six
/// words. The remaining words are above its return address.
pub const ARGUMENT_REGISTERS: [u8; 6] = [7, 6, 2, 1, 8, 9];
/// At most `frame_slots_most()` stacked words. The verified planner
/// checks that any additional spill slots fit in that same frame.
pub const MAX_WORDS: usize = ARGUMENT_REGISTERS.len() + 256;
/// `result_registers()`, by x86 register number.
pub const RESULT_REGISTERS: [u8; 9] = [0, 2, 1, 6, 7, 8, 9, 10, 11];
const REGISTER_NAMES: [&str; 16] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];

/// `spent_status()` (x86_64_call_contract): the exit status of a guarded
/// call that found no room left above the floor.
pub const SPENT_STATUS: u8 = 139;

/// Where the written ELF's code is mapped, and its data.
pub const TEXT_ADDRESS: u64 = 0x40_0000;
pub const DATA_ADDRESS: u64 = 0x1000_0000;
/// An allocating function's arena (issues/owned-io-fresh-buffers.md, Stage
/// 5): the bump word here, holding the arena's start, and the arena after
/// it, zero filled (memory past the segment's file bytes), up to its end.
pub const ARENA_ADDRESS: u64 = 0x2000_0000;
const PAGE: u64 = 0x1000;

/// The element layout of a `Layout::Seq`: either a single word of `1..=8`
/// bytes, or a tightly-packed record of words laid out in field order
/// (`placement`'s `LSeq(LRecord)` with stride `fields.iter().sum()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SeqElem {
    Word(u8),
    Record(Vec<u8>),
}

impl SeqElem {
    /// Stride of one sequence element in bytes.
    pub fn stride(&self) -> usize {
        match self {
            SeqElem::Word(b) => *b as usize,
            SeqElem::Record(fs) => fs.iter().map(|&f| f as usize).sum(),
        }
    }

    /// Rust-like element spelling used in `# signature:` lines.
    pub fn rust_ty(&self) -> String {
        match self {
            SeqElem::Word(b) => Layout::rust_word(*b).to_string(),
            SeqElem::Record(fs) => format!("{{{}}}", fs.iter().map(|&f| Layout::rust_word(f)).collect::<Vec<_>>().join(", ")),
        }
    }
}

/// How a source parameter or result is laid out at the bytes level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Layout {
    /// A word of this many bytes.
    Word(u8),
    /// A sequence of words or tightly-packed word records: an address and a count.
    Seq(SeqElem),
    /// A record of words of these sizes, packed in order: an address.
    Record(Vec<u8>),
}

impl Layout {
    /// The entry's words this takes: `true` for a reference.
    pub fn kinds(&self) -> &'static [bool] {
        match self { Layout::Word(_) => &[false], Layout::Seq(_) => &[true, false], Layout::Record(_) => &[true] }
    }

    fn c_word(bytes: u8) -> &'static str {
        match bytes { 1 => "uint8_t", 2 => "uint16_t", 4 => "uint32_t", _ => "uint64_t" }
    }

    fn rust_word(bytes: u8) -> &'static str {
        match bytes { 1 => "u8", 2 => "u16", 4 => "u32", _ => "u64" }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode { Take, Read, Write }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param { pub name: String, pub layout: Layout, pub mode: Mode }

/// What `owned.rs` read off the lowering.
#[derive(Clone, Debug)]
pub struct Lowered {
    /// The program's bytes, then the start code's (`Started.start`).
    pub bytes: Vec<u8>,
    /// Where the start code begins (`prog_len(program)`).
    pub program_len: usize,
    /// Each routine's label, by routine (routine 0 the entry).
    pub labels: Vec<usize>,
    /// The entry's words, `true` for a reference; and its answers'.
    pub parameters: Vec<bool>,
    pub results: Vec<bool>,
    /// The stack budget the start code was lowered for.
    pub budget: u64,
    /// Whether some call of the program is guarded (one inside a cycle):
    /// such a call compares the stack pointer against the floor and exits
    /// the process when the room is spent (`any_guard`).
    pub guarded: bool,
    /// The entry's room by routine (`routine_rooms(entry)`): the bytes of
    /// stack below its return address its frames and calls take.
    pub room: u64,
}

impl Lowered {
    pub fn program(&self) -> &[u8] { &self.bytes[..self.program_len] }
    pub fn start(&self) -> &[u8] { &self.bytes[self.program_len..] }
    pub fn entry(&self) -> usize { self.labels[0] }
}

/// One argument of a written ELF: a word, or a buffer the data segment holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    Word(u64),
    /// A sequence's bytes and its element count, or a record's bytes.
    Buffer { bytes: Vec<u8>, count: u64 },
}

/// `--arg`'s value for `param`: a word is a number (`7`, `0x2a`); a
/// sequence is its elements at its own width (`1,2,3` or `[1, 2, 3]`),
/// `str:<text>` (its bytes, a byte sequence's only), `hex:<digits>` (bytes,
/// little-endian within an element), or `zeros:<count>`; a record is its
/// fields (`5,2`).
pub fn parse_arg(param: &Param, text: &str) -> Result<Arg, String> {
    let name = &param.name;
    match &param.layout {
        Layout::Word(bytes) => {
            let value = number(text).ok_or_else(|| format!("`{name}` is a word: `--arg {text}` is not a number"))?;
            fits(value, *bytes).then_some(Arg::Word(value))
                .ok_or_else(|| format!("`{name}` is a {}-bit word: {value} does not fit", *bytes as u32 * 8))
        }
        Layout::Seq(SeqElem::Word(elem)) => {
            let elem = *elem as usize;
            let bytes = if let Some(s) = text.strip_prefix("str:") {
                if elem != 1 { return Err(format!("`{name}` is a sequence of {}-bit words: `str:` gives bytes", elem * 8)); }
                s.as_bytes().to_vec()
            } else if let Some(h) = text.strip_prefix("hex:") {
                let digits: Vec<char> = h.chars().filter(|c| !c.is_whitespace()).collect();
                if digits.len() % 2 != 0 { return Err(format!("`{name}`: `hex:` needs an even number of digits")); }
                let bytes = digits.chunks(2).map(|p| u8::from_str_radix(&p.iter().collect::<String>(), 16))
                    .collect::<Result<Vec<u8>, _>>().map_err(|_| format!("`{name}`: `{h}` is not hexadecimal"))?;
                if bytes.len() % elem != 0 { return Err(format!("`{name}`: {} bytes is not a whole number of {}-byte elements", bytes.len(), elem)); }
                bytes
            } else if let Some(n) = text.strip_prefix("zeros:") {
                let n = number(n).ok_or_else(|| format!("`{name}`: `zeros:{n}` needs a count"))?;
                vec![0; n as usize * elem]
            } else {
                let mut bytes = Vec::new();
                for item in list_items(text) {
                    let value = number(item).ok_or_else(|| format!("`{name}`: `{item}` is not a number"))?;
                    if !fits(value, elem as u8) { return Err(format!("`{name}`: {value} does not fit a {}-bit element", elem * 8)); }
                    bytes.extend_from_slice(&value.to_le_bytes()[..elem]);
                }
                bytes
            };
            let count = (bytes.len() / elem) as u64;
            Ok(Arg::Buffer { bytes, count })
        }
        Layout::Seq(SeqElem::Record(fields)) => {
            let stride: usize = fields.iter().map(|&f| f as usize).sum();
            if stride == 0 {
                return Err(format!("`{name}`: empty record element"));
            }
            let bytes = if let Some(h) = text.strip_prefix("hex:") {
                let digits: Vec<char> = h.chars().filter(|c| !c.is_whitespace()).collect();
                if digits.len() % 2 != 0 { return Err(format!("`{name}`: `hex:` needs an even number of digits")); }
                let bytes = digits.chunks(2).map(|p| u8::from_str_radix(&p.iter().collect::<String>(), 16))
                    .collect::<Result<Vec<u8>, _>>().map_err(|_| format!("`{name}`: `{h}` is not hexadecimal"))?;
                if bytes.len() % stride != 0 { return Err(format!("`{name}`: {} bytes is not a whole number of {}-byte elements", bytes.len(), stride)); }
                bytes
            } else if let Some(n) = text.strip_prefix("zeros:") {
                let n = number(n).ok_or_else(|| format!("`{name}`: `zeros:{n}` needs a count"))?;
                vec![0; n as usize * stride]
            } else {
                let inner = text.trim().trim_start_matches('[').trim_end_matches(']').trim();
                let mut bytes = Vec::new();
                if !inner.is_empty() {
                    if inner.contains(';') {
                        for rec in inner.split(';') {
                            let rec = rec.trim().trim_start_matches(['{', '(']).trim_end_matches(['}', ')']).trim();
                            if rec.is_empty() { continue; }
                            let items: Vec<&str> = rec.split(',').map(str::trim).collect();
                            if items.len() != fields.len() {
                                return Err(format!("`{name}`: record element `{rec}` has {} fields, expected {}", items.len(), fields.len()));
                            }
                            for (item, &size) in items.iter().zip(fields) {
                                let value = signed_or_unsigned(item, size)
                                    .ok_or_else(|| format!("`{name}`: `{item}` does not fit a {}-bit field", size as u32 * 8))?;
                                bytes.extend_from_slice(&value.to_le_bytes()[..size as usize]);
                            }
                        }
                    } else {
                        let items = list_items(text);
                        if items.len() % fields.len() != 0 {
                            return Err(format!("`{name}`: {} field values is not a whole number of {}-field records", items.len(), fields.len()));
                        }
                        for chunk in items.chunks(fields.len()) {
                            for (item, &size) in chunk.iter().zip(fields) {
                                let value = signed_or_unsigned(item, size)
                                    .ok_or_else(|| format!("`{name}`: `{item}` does not fit a {}-bit field", size as u32 * 8))?;
                                bytes.extend_from_slice(&value.to_le_bytes()[..size as usize]);
                            }
                        }
                    }
                }
                bytes
            };
            let count = (bytes.len() / stride) as u64;
            Ok(Arg::Buffer { bytes, count })
        }
        Layout::Record(fields) => {
            let items = list_items(text);
            if items.len() != fields.len() {
                return Err(format!("`{name}` is a record of {} fields: `--arg {text}` gives {}", fields.len(), items.len()));
            }
            let mut bytes = Vec::new();
            for (item, &size) in items.iter().zip(fields) {
                let value = number(item).ok_or_else(|| format!("`{name}`: `{item}` is not a number"))?;
                if !fits(value, size) { return Err(format!("`{name}`: {value} does not fit a {}-bit field", size as u32 * 8)); }
                bytes.extend_from_slice(&value.to_le_bytes()[..size as usize]);
            }
            Ok(Arg::Buffer { bytes, count: 1 })
        }
    }
}

fn list_items(text: &str) -> Vec<&str> {
    let inner = text.trim().trim_start_matches('[').trim_end_matches(']').trim();
    if inner.is_empty() { Vec::new() } else { inner.split(',').map(str::trim).collect() }
}

fn number(text: &str) -> Option<u64> {
    let t = text.trim().replace('_', "");
    match t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => t.parse().ok(),
    }
}

fn fits(value: u64, bytes: u8) -> bool { bytes >= 8 || value >> (bytes as u32 * 8) == 0 }

/// Parse an unsigned or negative signed integer into the low `bytes` of a
/// two's-complement `u64` (used for record-list fields that may carry `SInt(w)`).
fn signed_or_unsigned(text: &str, bytes: u8) -> Option<u64> {
    let t = text.trim().replace('_', "");
    if t.starts_with('-') {
        let v: i64 = t.parse().ok()?;
        let bits = bytes as u32 * 8;
        let ok = if bits >= 64 {
            true
        } else {
            let min = -(1i64 << (bits - 1));
            let max = (1i64 << (bits - 1)) - 1;
            v >= min && v <= max
        };
        if !ok { return None; }
        let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
        Some((v as u64) & mask)
    } else {
        let v = number(&t)?;
        fits(v, bytes).then_some(v)
    }
}

/// The data segment: each buffer at a 16-byte boundary, and its address.
pub struct Data { pub bytes: Vec<u8>, pub at: Vec<Option<u64>> }

pub fn lay_data(args: &[Arg]) -> Data {
    let mut bytes = Vec::new();
    let mut at = Vec::new();
    for arg in args {
        match arg {
            Arg::Word(_) => at.push(None),
            Arg::Buffer { bytes: b, .. } => {
                while bytes.len() % 16 != 0 { bytes.push(0); }
                at.push(Some(DATA_ADDRESS + bytes.len() as u64));
                bytes.extend_from_slice(b);
            }
        }
    }
    Data { bytes, at }
}

/// The entry's words for `args`: a word as itself, a sequence as its
/// address and count, a record as its address.
pub fn entry_words(params: &[Param], args: &[Arg], data: &Data) -> Vec<u64> {
    let mut words = Vec::new();
    for ((param, arg), at) in params.iter().zip(args).zip(&data.at) {
        match (arg, &param.layout) {
            (Arg::Word(w), _) => words.push(*w),
            (Arg::Buffer { count, .. }, Layout::Seq(_)) => { words.push(at.unwrap()); words.push(*count); }
            (Arg::Buffer { .. }, _) => words.push(at.unwrap()),
        }
    }
    words
}

// ---------------------------------------------------------------------------
// A few instructions, encoded

fn mov_imm(code: &mut Vec<u8>, reg: u8, imm: u64) {
    code.extend_from_slice(&[0x48 | (reg >> 3), 0xb8 + (reg & 7)]);
    code.extend_from_slice(&imm.to_le_bytes());
}

fn push(code: &mut Vec<u8>, reg: u8) {
    if reg >= 8 { code.push(0x41); }
    code.push(0x50 + (reg & 7));
}

/// `MOV dst, src` between two of the first eight registers.
fn mov_rr(code: &mut Vec<u8>, dst: u8, src: u8) { code.extend_from_slice(&[0x48, 0x89, 0xc0 | (src << 3) | dst]); }

fn rel32(code: &mut Vec<u8>, opcode: u8, at_target: usize) {
    let next = code.len() + 5;
    code.push(opcode);
    code.extend_from_slice(&((at_target as i64 - next as i64) as i32).to_le_bytes());
}

const SYSCALL: [u8; 2] = [0x0f, 0x05];

/// The floor, as the start code sets it: `RBP = RSP - budget`.
fn floor(code: &mut Vec<u8>, budget: u64) {
    mov_imm(code, 0, budget);
    mov_rr(code, 5, 4);
    code.extend_from_slice(&[0x48, 0x29, 0xc5]);
}

/// The entry's words as a call passes them: past the sixth pushed, the
/// last first, so the seventh is just above the return address the call
/// pushes; the first six in the argument registers.
fn load_words(code: &mut Vec<u8>, words: &[u64]) {
    for &word in words.iter().skip(ARGUMENT_REGISTERS.len()).rev() {
        mov_imm(code, 0, word);
        push(code, 0);
    }
    for (&word, &reg) in words.iter().zip(&ARGUMENT_REGISTERS) { mov_imm(code, reg, word); }
}

fn write_out(code: &mut Vec<u8>, at: Option<u64>, len: u64) {
    match at { Some(at) => mov_imm(code, 6, at), None => mov_rr(code, 6, 4) }
    mov_imm(code, 2, len);
    mov_imm(code, 0, 1);
    mov_imm(code, 7, 1);
    code.extend_from_slice(&SYSCALL);
}

/// How the written ELF runs the entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Harness {
    /// The verified start code (`Program::lower_started`): the floor, the
    /// call, and the exit with the first answer word. An unverified prelude
    /// before it loads the arguments.
    Start,
    /// An unverified harness instead of the start code: the same floor and
    /// call, then the answer words (eight bytes each, little-endian) and
    /// every buffer the entry may write, in parameter order, to stdout,
    /// and the exit with the first answer word (0 where there is none).
    Report,
}

/// The ELF's code and where it is entered.
pub fn elf_code(lowered: &Lowered, words: &[u64], written: &[(u64, u64)], harness: Harness) -> (Vec<u8>, usize) {
    let mut code = Vec::new();
    match harness {
        Harness::Start => {
            load_words(&mut code, words);
            let jump_at = code.len();
            // The prelude jumps over the program to the start code.
            let start = jump_at + 5 + lowered.program_len;
            rel32(&mut code, 0xe9, start);
            code.extend_from_slice(&lowered.bytes);
            (code, 0)
        }
        Harness::Report => {
            floor(&mut code, lowered.budget);
            load_words(&mut code, words);
            let call_at = code.len();
            rel32(&mut code, 0xe8, 0);
            let results = lowered.results.len();
            if results == 0 { mov_imm(&mut code, 3, 0) } else { mov_rr(&mut code, 3, 0) }
            for &reg in RESULT_REGISTERS[..results].iter().rev() { push(&mut code, reg); }
            if results > 0 { write_out(&mut code, None, 8 * results as u64); }
            for &(at, len) in written { write_out(&mut code, Some(at), len); }
            mov_rr(&mut code, 7, 3);
            mov_imm(&mut code, 0, 60);
            code.extend_from_slice(&SYSCALL);
            while code.len() % 16 != 0 { code.push(0xcc); }
            let program_at = code.len();
            let target = (program_at + lowered.entry()) as i64 - (call_at as i64 + 5);
            code[call_at + 1..call_at + 5].copy_from_slice(&(target as i32).to_le_bytes());
            code.extend_from_slice(lowered.program());
            (code, 0)
        }
    }
}

/// The arena's code (`ArenaCode`): the bump word's address and the arena's
/// end, for an arena of `size` bytes.
pub fn arena_code(size: u64) -> (u64, u64) { (ARENA_ADDRESS, ARENA_ADDRESS + 16 + size) }

/// A static ELF of `code` entered at `entry`, with `data` in a writable
/// segment of its own.
pub fn elf_file(code: &[u8], entry: usize, data: &[u8]) -> Vec<u8> { elf_file_with(code, entry, data, None) }

/// And, where the function allocates, an arena of `arena` bytes in a third
/// writable segment (`arena_code`): its file bytes the bump word holding
/// the arena's start, the rest zero filled.
pub fn elf_file_with(code: &[u8], entry: usize, data: &[u8], arena: Option<u64>) -> Vec<u8> {
    let phnum: u16 = 2 + u16::from(!data.is_empty()) + u16::from(arena.is_some());
    let header = 64 + 56 * phnum as usize;
    let code_at = header.next_multiple_of(16);
    let text_len = (code_at + code.len()) as u64;
    let data_at = text_len.next_multiple_of(PAGE);
    let arena_at = (data_at + data.len() as u64).next_multiple_of(PAGE);
    let mut f = Vec::new();
    f.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    f.extend_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    f.extend_from_slice(&0x3eu16.to_le_bytes()); // x86-64
    f.extend_from_slice(&1u32.to_le_bytes());
    f.extend_from_slice(&(TEXT_ADDRESS + (code_at + entry) as u64).to_le_bytes());
    f.extend_from_slice(&64u64.to_le_bytes());
    f.extend_from_slice(&0u64.to_le_bytes());
    f.extend_from_slice(&0u32.to_le_bytes());
    for half in [64u16, 56, phnum, 64, 0, 0] { f.extend_from_slice(&half.to_le_bytes()); }
    let mut phdr = |kind: u32, flags: u32, offset: u64, address: u64, size: u64, memory: u64, align: u64| {
        f.extend_from_slice(&kind.to_le_bytes());
        f.extend_from_slice(&flags.to_le_bytes());
        for word in [offset, address, address, size, memory, align] { f.extend_from_slice(&word.to_le_bytes()); }
    };
    phdr(1, 5, 0, TEXT_ADDRESS, text_len, text_len, PAGE);
    if !data.is_empty() { phdr(1, 6, data_at, DATA_ADDRESS, data.len() as u64, data.len() as u64, PAGE); }
    if let Some(size) = arena { phdr(1, 6, arena_at, ARENA_ADDRESS, 8, arena_code(size).1 - ARENA_ADDRESS, PAGE); }
    // PT_GNU_STACK: a stack nothing executes.
    phdr(0x6474_e551, 6, 0, 0, 0, 0, 16);
    f.resize(code_at, 0);
    f.extend_from_slice(code);
    if !data.is_empty() {
        f.resize(data_at as usize, 0);
        f.extend_from_slice(data);
    }
    if arena.is_some() {
        f.resize(arena_at as usize, 0);
        f.extend_from_slice(&(ARENA_ADDRESS + 16).to_le_bytes());
    }
    f
}

/// The buffers `--report` writes: each parameter the entry may write, its
/// address and length in bytes.
pub fn written_buffers(params: &[Param], args: &[Arg], data: &Data) -> Vec<(u64, u64)> {
    params.iter().zip(args).zip(&data.at).filter_map(|((param, arg), at)| match (param.mode, arg) {
        (Mode::Write, Arg::Buffer { bytes, .. }) => Some((at.unwrap(), bytes.len() as u64)),
        _ => None,
    }).collect()
}

/// A `--report` run's stdout, read back: the answer words, then each
/// written buffer as its elements, by name.
pub fn read_report(out: &[u8], results: usize, params: &[Param], args: &[Arg]) -> Result<(Vec<u64>, Vec<(String, Vec<u64>)>), String> {
    let mut at = 0;
    let mut take = |n: usize| -> Result<&[u8], String> {
        let piece = out.get(at..at + n).ok_or_else(|| format!("the report ended after {} bytes", out.len()))?;
        at += n;
        Ok(piece)
    };
    let words = (0..results).map(|_| take(8).map(|b| u64::from_le_bytes(b.try_into().unwrap()))).collect::<Result<Vec<_>, _>>()?;
    let mut buffers = Vec::new();
    for (param, arg) in params.iter().zip(args) {
        if let (Mode::Write, Arg::Buffer { bytes, .. }) = (param.mode, arg) {
            let piece = take(bytes.len())?;
            let values = match &param.layout {
                Layout::Seq(SeqElem::Word(elem)) => piece.chunks(*elem as usize).map(le).collect(),
                Layout::Seq(SeqElem::Record(fields)) => {
                    let stride: usize = fields.iter().map(|&s| s as usize).sum();
                    let mut out = Vec::new();
                    for chunk in piece.chunks(stride) {
                        let mut from = 0;
                        for &s in fields {
                            out.push(le(&chunk[from..from + s as usize]));
                            from += s as usize;
                        }
                    }
                    out
                }
                Layout::Record(fields) => {
                    let mut from = 0;
                    fields.iter().map(|&s| { let v = le(&piece[from..from + s as usize]); from += s as usize; v }).collect()
                }
                Layout::Word(_) => Vec::new(),
            };
            buffers.push((param.name.clone(), values));
        }
    }
    if at != out.len() { return Err(format!("the report has {} bytes past what it should", out.len() - at)); }
    Ok((words, buffers))
}

fn le(bytes: &[u8]) -> u64 { bytes.iter().rev().fold(0, |acc, &b| acc << 8 | b as u64) }

// ---------------------------------------------------------------------------
// The signature, said for a reader

/// The source's signature, Rust-like: `ident_end(text: &[u8], n: u64, start: u64) -> u64`.
pub fn signature(name: &str, params: &[Param], results: &[Layout]) -> String {
    let ps: Vec<String> = params.iter().map(|p| {
        let ty = match &p.layout {
            Layout::Word(b) => Layout::rust_word(*b).to_string(),
            Layout::Seq(e) => format!("[{}]", e.rust_ty()),
            Layout::Record(fs) => format!("{{{}}}", fs.iter().map(|&f| Layout::rust_word(f)).collect::<Vec<_>>().join(", ")),
        };
        let by = match (p.mode, &p.layout) {
            (Mode::Write, Layout::Word(_)) => "&mut ",
            (_, Layout::Word(_)) => "",
            (Mode::Write, _) => "&mut ",
            (Mode::Read, _) => "&",
            (Mode::Take, _) => "move ",
        };
        format!("{}: {by}{ty}", p.name)
    }).collect();
    let rs: Vec<String> = results.iter().map(|r| match r {
        Layout::Word(b) => Layout::rust_word(*b).to_string(),
        Layout::Seq(e) => format!("&[{}]", e.rust_ty()),
        Layout::Record(_) => "&{record}".to_string(),
    }).collect();
    let answer = match rs.len() { 0 => String::new(), 1 => format!(" -> {}", rs[0]), _ => format!(" -> ({})", rs.join(", ")) };
    format!("{name}({}){answer}", ps.join(", "))
}

/// The C declaration the `.s` file's symbol answers to, where System V
/// can say it: at most nine words out (three or more
/// returned in memory via System V `sret`).
pub fn c_declaration(symbol: &str, params: &[Param], results: &[Layout]) -> Option<String> {
    let mut ps = Vec::new();
    for p in params {
        match &p.layout {
            Layout::Word(b) => ps.push(format!("{} {}", Layout::c_word(*b), p.name)),
            Layout::Seq(SeqElem::Word(e)) => {
                let constness = if p.mode == Mode::Write { "" } else { "const " };
                ps.push(format!("{constness}{} *{}", Layout::c_word(*e), p.name));
                ps.push(format!("uint64_t {}_len", p.name));
            }
            Layout::Seq(SeqElem::Record(_)) => {
                let constness = if p.mode == Mode::Write { "" } else { "const " };
                ps.push(format!("{constness}void *{}", p.name));
                ps.push(format!("uint64_t {}_len", p.name));
            }
            Layout::Record(_) => ps.push(format!("{}void *{}", if p.mode == Mode::Write { "" } else { "const " }, p.name)),
        }
    }
    let words: usize = results.iter().map(|r| r.kinds().len()).sum();
    let mut_words: Vec<u8> = params.iter().filter_map(|p| match (p.mode, &p.layout) {
        (Mode::Write, Layout::Word(b)) => Some(*b),
        _ => None,
    }).collect();
    let total = words + mut_words.len();
    let answer = match (results, total) {
        (_, 0) => "void".to_string(),
        ([Layout::Word(b)], 1) => Layout::c_word(*b).to_string(),
        ([], 1) => Layout::c_word(mut_words[0]).to_string(),
        (_, 1) => "void *".to_string(),
        (_, 2) => format!("struct {symbol}_answer {{ uint64_t first, second; }}"),
        (_, k) if k <= RESULT_REGISTERS.len() => {
            let fields = (0..k).map(|i| format!("w{i}")).collect::<Vec<_>>().join(", ");
            format!("struct {symbol}_answer {{ uint64_t {fields}; }}")
        }
        _ => return None,
    };
    Some(format!("{answer} {symbol}({});", if ps.is_empty() { "void".to_string() } else { ps.join(", ") }))
}

/// Shared by assembly, the certificate and stack accounting. Full-width
/// arguments beyond the sixth can stay above the original return address.
/// A narrow stack argument needs a private copy to keep the caller's
/// argument area unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SysvFrame {
    Direct,
    Guarded { budget: u64 },
    Arrays { args: usize },
    ArrayStack { args: usize, budget: Option<u64> },
    ArrayWide { args: usize, results: usize, budget: u64 },
    Stacked,
    Triple,
    Wide { args: usize, results: usize, budget: Option<u64> },
}

fn shim_frame(lowered: &Lowered, arrays: &StackArrays, narrow: &[(usize, u8)]) -> Option<SysvFrame> {
    let (args, results) = (lowered.parameters.len(), lowered.results.len());
    if args > MAX_WORDS { return None; }
    if narrow.iter().any(|&(i, w)| lowered.parameters.get(i) != Some(&false) || !matches!(w, 1 | 2 | 4)) ||
        narrow.windows(2).any(|pair| pair[0].0 >= pair[1].0) { return None; }
    if lowered.guarded && (lowered.entry() != 0 || lowered.budget < 8) { return None; }
    // An indirect result may include one or more address/length pairs.
    if results >= 3 && (lowered.entry() != 0 || results > RESULT_REGISTERS.len() || lowered.results.iter().enumerate()
        .any(|(k, &is_ref)| is_ref && lowered.results.get(k + 1) != Some(&false))) { return None; }
    if !arrays.0.is_empty() {
        let public = args.checked_sub(arrays.0.len().checked_mul(2)?)?;
        // Bound individual lengths before computing the rounded layout.
        let valid = arrays.0.iter().all(|&(elem, count)| matches!(elem, 1 | 2 | 4 | 8) && count <= 4096 / u64::from(elem));
        if lowered.entry() != 0 || !valid || arrays.carve() > 4096 || narrow.iter().any(|&(i, _)| i >= public) ||
            !lowered.parameters[public..].chunks_exact(2).all(|pair| pair == [true, false]) { return None; }
        if results >= 3 {
            return (lowered.budget >= 8).then_some(SysvFrame::ArrayWide { args: public, results, budget: lowered.budget });
        }
        return Some(if args <= ARGUMENT_REGISTERS.len() && !lowered.guarded { SysvFrame::Arrays { args: public } }
            else { SysvFrame::ArrayStack { args: public, budget: lowered.guarded.then_some(lowered.budget) } });
    }
    if lowered.guarded && results <= 2 { return Some(SysvFrame::Guarded { budget: lowered.budget }); }
    if results >= 3 {
        if !lowered.guarded && lowered.parameters == [true, false] && lowered.results == [false; 3] && narrow.is_empty() {
            return Some(SysvFrame::Triple);
        }
        return Some(SysvFrame::Wide { args, results, budget: lowered.guarded.then_some(lowered.budget) });
    }
    if narrow.last().is_some_and(|&(i, _)| i >= ARGUMENT_REGISTERS.len()) {
        return (lowered.entry() == 0).then_some(SysvFrame::Stacked);
    }
    Some(SysvFrame::Direct)
}

// An odd number of words puts RSP on a 16-byte boundary at the CALL.
fn stack_reserve(count: usize) -> usize { 8 * (count | 1) }

// With the hidden destination or RBP saved, reserve an even number
// of words for private arguments beyond R9.
fn aligned_reserve(args: usize) -> usize { 16 * args.saturating_sub(ARGUMENT_REGISTERS.len()).div_ceil(2) }

/// The bytes of stack the `.s` shim takes below its own return address
/// before the entry's room: zero when the shim jumps/falls straight into the
/// entry. Checked frames include private copies or the hidden result
/// pointer, alignment padding when needed, and the return address.
/// General frames use `rbp` (only when `guarded`), `rbx` and the saved System V
/// `sret` pointer (only when answering three or more words), the carved stack
/// arrays, the re-pushed seventh+ words, and the entry's return address.
pub fn shim_stack_with(lowered: &Lowered, arrays: &StackArrays, narrow: &[(usize, u8)]) -> u64 {
    match shim_frame(lowered, arrays, narrow) {
        Some(SysvFrame::Direct) => return 0,
        Some(SysvFrame::Triple) => return 16,
        Some(SysvFrame::Guarded { .. }) => return (aligned_reserve(lowered.parameters.len()) + 16) as u64,
        Some(SysvFrame::Arrays { .. }) => return arrays.carve() + 16,
        Some(SysvFrame::ArrayStack { budget: Some(_), .. } | SysvFrame::ArrayWide { .. }) =>
            return aligned_reserve(lowered.parameters.len()) as u64 + arrays.carve() + 32,
        Some(SysvFrame::ArrayStack { budget: None, .. }) =>
            return aligned_reserve(lowered.parameters.len()) as u64 + arrays.carve() + 16,
        Some(SysvFrame::Wide { args, budget, .. }) => return (aligned_reserve(args) + if budget.is_some() { 32 } else { 16 }) as u64,
        Some(SysvFrame::Stacked) => return (stack_reserve(lowered.parameters.len() - ARGUMENT_REGISTERS.len()) + 8) as u64,
        None => {}
    }
    let sret = u64::from(lowered.results.len() >= 3);
    let saved = u64::from(lowered.guarded) + sret;
    let stacked = lowered.parameters.len().saturating_sub(ARGUMENT_REGISTERS.len()) as u64;
    8 * (saved + sret + stacked + 1) + arrays.carve()
}

pub fn shim_stack(lowered: &Lowered, narrow: &[(usize, u8)]) -> u64 {
    shim_stack_with(lowered, &StackArrays::default(), narrow)
}

/// The entry's stack arrays (lib/lang/ownership/owned_stack.hthr): its
/// last parameters, each a sequence the shim carves out of its own frame
/// and lends, as `(element bytes, count)`, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StackArrays(pub Vec<(u8, u64)>);

impl StackArrays {
    /// Each array's offset in the carve, each at a 16-byte boundary, and
    /// the carve's size (a multiple of 16, so the stack keeps its parity).
    pub fn layout(&self) -> (Vec<u64>, u64) {
        let mut at = Vec::new();
        let mut size = 0;
        for &(elem, count) in &self.0 {
            at.push(size);
            size += (elem as u64 * count).div_ceil(16) * 16;
        }
        (at, size)
    }

    pub fn carve(&self) -> u64 { self.layout().1 }

    /// Zero-filled buffers for the ELF harnesses, which lend them from the
    /// data segment.
    pub fn args(&self) -> Vec<Arg> {
        self.0.iter().map(|&(elem, count)| Arg::Buffer { bytes: vec![0; elem as usize * count as usize], count }).collect()
    }
}

/// The `.s` file's line on the stack, as `crates/linked` reads it
/// (`heather_cli::linked::OwnedSignature::read`): the bytes below the
/// symbol's return address the call takes, where the shim puts the floor,
/// and whether any call is guarded, which is the only way the code exits
/// the process.
pub fn stack_line(lowered: &Lowered, narrow: &[(usize, u8)]) -> String {
    stack_line_with(lowered, &StackArrays::default(), narrow)
}

/// `stack_line` for an entry with stack arrays: the shim's carve is part
/// of the shim's bytes.
pub fn stack_line_with(lowered: &Lowered, arrays: &StackArrays, narrow: &[(usize, u8)]) -> String {
    let guarded = if lowered.guarded {
        format!("some, and one with no room left above the floor exits the process with status {}", SPENT_STATUS)
    } else {
        "none".to_string()
    };
    let shim = shim_stack_with(lowered, arrays, narrow);
    format!("stack: {} bytes below the return address (the shim's {} and the entry's room {}); the floor {} bytes below the stack pointer; guarded calls: {guarded}",
        shim + lowered.room, shim, lowered.room, lowered.budget)
}

// ---------------------------------------------------------------------------
// The assembly file

/// The entry's narrow words, as `(word index, bytes)`: a word parameter
/// of fewer than eight bytes. System V leaves the bits above such an
/// argument unspecified; the bytes level reads a narrow word as zero above
/// its width, so the shim clears them.
pub fn narrow_words(params: &[Param]) -> Vec<(usize, u8)> {
    let mut at = 0;
    let mut narrow = Vec::new();
    for p in params {
        if let Layout::Word(b) = p.layout && b < 8 { narrow.push((at, b)); }
        at += p.layout.kinds().len();
    }
    narrow
}

/// The exact public prefix consumed by both the assembler and the
/// certificate. The private program immediately follows these bytes.
pub struct SysvPrefix<'a> {
    pub registers: &'a [(usize, u8)],
    /// Each returned word is either a scalar or the address of a view.
    pub results: &'a [bool],
    pub frame: SysvFrame,
    pub arrays: Vec<(u8, u64)>,
    /// One width per copied public stack word, including full-width ones.
    pub widths: Vec<u8>,
    pub bytes: Vec<u8>,
}

fn guard_head(prefix: &mut Vec<u8>) {
    adjust_rsp(prefix, -8);
    prefix.extend([0x48, 0x89, 0x6c, 0x24, 0]); // mov [rsp], rbp
}

// A hidden result pointer saves RDI and shifts the sixth word onto
// the public stack. Guarded calls also save RBP. When both are present
// the extra eight-byte pad restores call alignment.
fn private_frame(prefix: &mut Vec<u8>, args: usize, widths: &[u8], hidden: bool, budget: Option<u64>) -> Option<Vec<u8>> {
    let mut back = Vec::new();
    let mut first = if hidden { 24 } else { 8 };
    if budget.is_some() {
        guard_head(prefix);
        first += 8;
    }
    let reserve = aligned_reserve(args) + if hidden && budget.is_some() { 8 } else { 0 };
    if reserve != 0 {
        adjust_rsp(prefix, -(reserve as i32));
        copy_arguments(prefix, reserve + first, widths)?;
        adjust_rsp(&mut back, reserve as i32);
    }
    if let Some(n) = budget {
        // Only the private return address and callee consume this budget.
        floor(prefix, n);
        back.extend([0x48, 0x8b, 0x6c, 0x24, 0]); // mov rbp, [rsp]
        adjust_rsp(&mut back, 8);
    }
    Some(back)
}

// Save the hidden pointer and shift the public arguments one register left.
// If there is a sixth argument, its slot lies above the scratch allocation.
fn sret_lead(bytes: &mut Vec<u8>, args: usize, triple: bool, sixth: usize) {
    bytes.extend([
        0x48, 0x83, 0xc4, 0xf8, 0x48, 0x89, 0x7c, 0x24, 0, 0x48, 0x89, 0xf7, 0x48, 0x89, 0xd6,
    ]);
    if !triple {
        bytes.extend([0x48, 0x89, 0xca, 0x4c, 0x89, 0xc1, 0x4d, 0x89, 0xc8]);
        if args >= 6 {
            if sixth <= 120 { bytes.extend([0x4c, 0x8b, 0x4c, 0x24, sixth as u8]); }
            else {
                bytes.extend([0x4c, 0x8b, 0x8c, 0x24]);
                bytes.extend((sixth as u32).to_le_bytes());
            }
        }
    }
}

fn sret_bytes(args: usize, results: usize, frame: SysvFrame, registers: &[u8], widths: &[u8]) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    sret_lead(&mut bytes, args, frame == SysvFrame::Triple, 16);
    // Register indices refer to the private calling convention, after
    // shifting past the hidden result pointer.
    bytes.extend_from_slice(registers);
    let budget = match frame { SysvFrame::Wide { budget, .. } => budget, _ => None };
    let mut back = private_frame(&mut bytes, args, widths, true, budget)?;
    if results >= 5 {
        scatter_results(&mut back, results, 16);
    } else {
        back.extend([
            0x48, 0x8b, 0x7c, 0x24, 0, 0x48, 0x89, 7, 0x48, 0x89, 0xf8, 0x48, 0x83,
            0xc7, 8, 0x48, 0x89, 0x17, 0x48, 0x83, 0xc7, 8, 0x48, 0x89, 0x0f,
        ]);
        if results >= 4 { back.extend([0x48, 0x83, 0xc7, 8, 0x48, 0x89, 0x37]); }
        adjust_rsp(&mut back, 8);
        back.push(0xc3);
    }
    call_past(&mut bytes, &back);
    Some(bytes)
}

// All nine caller-saved registers may hold results. Reuse one word of
// the released frame to preserve RBX while it walks the destination.
// The System V return value in RAX must remain the original address.
fn scatter_results(bytes: &mut Vec<u8>, results: usize, release: i32) {
    adjust_rsp(bytes, -8);
    bytes.extend([
        0x48, 0x89, 0x5c, 0x24, 0, // mov [rsp], rbx
        0x48, 0x8b, 0x5c, 0x24, 8, // mov rbx, [rsp+8]
        0x48, 0x89, 0x03,          // mov [rbx], rax
        0x48, 0x89, 0xd8,          // mov rax, rbx
    ]);
    for &reg in &RESULT_REGISTERS[1..results] {
        bytes.extend([0x48, 0x83, 0xc3, 8]);
        bytes.extend([0x48 | ((reg >> 3) << 2), 0x89, ((reg & 7) << 3) | 3]);
    }
    bytes.extend([0x48, 0x8b, 0x5c, 0x24, 0]); // mov rbx, [rsp]
    adjust_rsp(bytes, release);
    bytes.push(0xc3);
}

// The same short and long encodings as frame_allocate, frame_free and
// bytes_level_sysv_slots. All displacements are multiples of a word.
fn adjust_rsp(bytes: &mut Vec<u8>, amount: i32) {
    if amount.unsigned_abs() <= 120 {
        bytes.extend([0x48, 0x83, 0xc4, amount as u8]);
    } else {
        bytes.extend([0x48, 0x81, 0xc4]);
        bytes.extend(amount.to_le_bytes());
    }
}

fn stack_mov(bytes: &mut Vec<u8>, opcode: u8, offset: usize) {
    if offset <= 120 {
        bytes.extend([0x48, opcode, 0x44, 0x24, offset as u8]);
    } else {
        bytes.extend([0x48, opcode, 0x84, 0x24]);
        bytes.extend((offset as u32).to_le_bytes());
    }
}

fn copy_arguments(bytes: &mut Vec<u8>, first: usize, widths: &[u8]) -> Option<()> {
    for (k, &width) in widths.iter().enumerate().rev() {
        stack_mov(bytes, 0x8b, first + 8 * k);
        match width {
            1 => bytes.extend([0x0f, 0xb6, 0xc0]),
            2 => bytes.extend([0x0f, 0xb7, 0xc0]),
            4 => bytes.extend([0x89, 0xc0]),
            8 => {}
            _ => return None,
        }
        stack_mov(bytes, 0x89, 8 * k);
    }
    Some(())
}

// array_arg_code fills the private arguments from right to left. A pair
// can straddle R9 and the stack. Use RAX only for words going to memory.
fn array_arguments(prefix: &mut Vec<u8>, args: usize, arrays: &StackArrays, base: usize) {
    let (offsets, _) = arrays.layout();
    for (k, (&(_, count), offset)) in arrays.0.iter().zip(offsets).enumerate().rev() {
        let addr = args + 2 * k;
        for j in [addr + 1, addr] {
            let dst = ARGUMENT_REGISTERS.get(j).copied().unwrap_or(0);
            if j == addr {
                let rex = 0x48 | (dst >> 3);
                prefix.extend([rex, 0x89, 0xe0 | (dst & 7)]); // mov dst, rsp
                prefix.extend([rex, 0x81, 0xc0 | (dst & 7)]);
                prefix.extend(((base as u64 + offset) as u32).to_le_bytes());
            } else {
                mov_imm(prefix, dst, count);
            }
            if j >= ARGUMENT_REGISTERS.len() {
                stack_mov(prefix, 0x89, 8 * (j - ARGUMENT_REGISTERS.len()));
            }
        }
    }
}

pub fn sysv_prefix<'a>(lowered: &'a Lowered, arrays: &StackArrays, narrow: &'a [(usize, u8)]) -> Option<SysvPrefix<'a>> {
    if lowered.entry() != 0 { return None; }
    let frame = shim_frame(lowered, arrays, narrow)?;
    let n = ARGUMENT_REGISTERS.len();
    let (registers, stacked) = narrow.split_at(narrow.partition_point(|&(i, _)| i < n));
    // Hidden scratch arguments are built here. Only copy the public words.
    let public = lowered.parameters.len() - 2 * arrays.0.len();
    let mut widths = vec![8; public.saturating_sub(n)];
    for &(i, width) in stacked {
        *widths.get_mut(i.checked_sub(n)?)? = width;
    }
    let mut prefix = Vec::new();
    if let SysvFrame::ArrayWide { args, .. } = frame {
        let carve = arrays.carve() as usize;
        adjust_rsp(&mut prefix, -(carve as i32 + 8));
        sret_lead(&mut prefix, args, false, carve + 24);
    }
    for &(word, width) in registers {
        let reg = *ARGUMENT_REGISTERS.get(word)?;
        if reg >= 8 { prefix.push(0x45); } // REX.RB
        else if width == 1 && reg >= 4 { prefix.push(0x40); } // DIL, SIL
        match width {
            1 => prefix.extend_from_slice(&[0x0f, 0xb6]),
            2 => prefix.extend_from_slice(&[0x0f, 0xb7]),
            4 => prefix.push(0x89),
            _ => return None,
        }
        prefix.push(0xc0 | ((reg & 7) << 3) | (reg & 7));
    }
    if let SysvFrame::Guarded { budget } = frame {
        let mut back = private_frame(&mut prefix, lowered.parameters.len(), &widths, false, Some(budget))?;
        back.push(0xc3);
        call_past(&mut prefix, &back);
    } else if let SysvFrame::ArrayStack { args, budget: Some(budget) } | SysvFrame::ArrayWide { args, budget, .. } = frame {
        let carve = arrays.carve() as i32;
        // With an indirect result the prefix has already carved the same
        // space, including the saved hidden pointer. Public words shift by one.
        let indirect = matches!(frame, SysvFrame::ArrayWide { .. });
        if !indirect { adjust_rsp(&mut prefix, -(carve + 16)); }
        guard_head(&mut prefix);
        let slots = aligned_reserve(lowered.parameters.len());
        let mut back = Vec::new();
        if slots != 0 {
            adjust_rsp(&mut prefix, -(slots as i32));
            adjust_rsp(&mut back, slots as i32);
        }
        array_arguments(&mut prefix, args, arrays, slots + 16);
        let first = slots + carve as usize + if indirect { 40 } else { 32 };
        copy_arguments(&mut prefix, first, &widths)?;
        floor(&mut prefix, budget);
        back.extend([0x48, 0x8b, 0x6c, 0x24, 0]); // mov rbp, [rsp]
        if let SysvFrame::ArrayWide { results, .. } = frame {
            adjust_rsp(&mut back, 8);
            scatter_results(&mut back, results, carve + 24);
        } else {
            adjust_rsp(&mut back, carve + 24);
            back.push(0xc3);
        }
        call_past(&mut prefix, &back);
    } else if let SysvFrame::ArrayStack { args, budget: None } = frame {
        let slots = aligned_reserve(lowered.parameters.len());
        let reserve = slots + arrays.carve() as usize + 8;
        adjust_rsp(&mut prefix, -(reserve as i32));
        array_arguments(&mut prefix, args, arrays, slots);
        copy_arguments(&mut prefix, reserve + 8, &widths)?;
        call_and_release(&mut prefix, reserve as i32);
    } else if let SysvFrame::Arrays { args } = frame {
        let (offsets, carve) = arrays.layout();
        let reserve = (carve + 8) as i32;
        adjust_rsp(&mut prefix, -reserve);
        for (k, (&(_, count), offset)) in arrays.0.iter().zip(offsets).enumerate() {
            let dst = ARGUMENT_REGISTERS[args + 2 * k];
            let rex = 0x48 | (dst >> 3);
            prefix.extend([rex, 0x89, 0xe0 | (dst & 7)]); // mov dst, rsp
            // All but the first add the aligned byte offset, even zero.
            if k != 0 {
                prefix.extend([rex, 0x81, 0xc0 | (dst & 7)]);
                prefix.extend((offset as u32).to_le_bytes());
            }
            mov_imm(&mut prefix, ARGUMENT_REGISTERS[args + 2 * k + 1], count);
        }
        call_and_release(&mut prefix, reserve);
    } else if matches!(frame, SysvFrame::Wide { .. } | SysvFrame::Triple) {
        prefix = sret_bytes(lowered.parameters.len(), lowered.results.len(), frame, &prefix, &widths)?;
    } else if frame == SysvFrame::Stacked {
        let reserve = stack_reserve(widths.len());
        adjust_rsp(&mut prefix, -(reserve as i32));
        copy_arguments(&mut prefix, reserve + 8, &widths)?;
        call_and_release(&mut prefix, reserve as i32);
    }
    Some(SysvPrefix { registers, results: &lowered.results, frame, arrays: arrays.0.clone(), widths, bytes: prefix })
}

// The private code follows the release sequence and RET.
fn call_past(prefix: &mut Vec<u8>, back: &[u8]) {
    prefix.push(0xe8);
    prefix.extend((back.len() as i32).to_le_bytes());
    prefix.extend_from_slice(back);
}

fn call_and_release(prefix: &mut Vec<u8>, reserve: i32) {
    let mut back = Vec::new();
    adjust_rsp(&mut back, reserve);
    back.push(0xc3);
    call_past(prefix, &back);
}

/// A register's name at a width, by x86 register number.
fn register_at(reg: u8, bytes: u8) -> String {
    const LOW: [&str; 8] = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
    match (reg, bytes) {
        (8.., 4) => format!("r{reg}d"),
        (8.., 2) => format!("r{reg}w"),
        (8.., _) => format!("r{reg}b"),
        (_, 4) => format!("e{}", LOW[reg as usize]),
        (_, 2) => LOW[reg as usize].to_string(),
        (0..=3, _) => format!("{}l", &LOW[reg as usize][..1]),
        (_, _) => format!("{}l", LOW[reg as usize]),
    }
}

pub fn assembly(symbol: &str, lowered: &Lowered, narrow: &[(usize, u8)], about: &[String]) -> String {
    assembly_with(symbol, lowered, narrow, &StackArrays::default(), about)
}

/// `assembly`, the shim also carving `arrays` (the entry's last
/// parameters) out of its own frame: below its saved registers, above the
/// entry's return address, so apart from the entry's stack and from the
/// caller's. Each array is lent as its address and count, in the register
/// or stack word the entry reads it from. A checked prefix supplies those
/// words directly. Other shapes use the assembly fallback below.
pub fn assembly_with(symbol: &str, lowered: &Lowered, narrow: &[(usize, u8)], arrays: &StackArrays, about: &[String]) -> String {
    let mut out = String::new();
    for line in about { writeln!(out, "# {line}").unwrap(); }
    out.push_str("\t.intel_syntax noprefix\n\t.text\n");
    writeln!(out, "\t.globl {symbol}\n\t.type {symbol}, @function\n\t.p2align 4\n{symbol}:").unwrap();
    let sret = lowered.results.len() >= 3;
    assert!(lowered.results.len() <= RESULT_REGISTERS.len(), "owned shim answers at most {} words", RESULT_REGISTERS.len());
    let words = lowered.parameters.len();
    let stacked = words.saturating_sub(ARGUMENT_REGISTERS.len());
    let (offsets, carve) = arrays.layout();
    let bytes = |out: &mut String, piece: &[u8]| for line in piece.chunks(16) {
        writeln!(out, "\t.byte {}", line.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ")).unwrap();
    };
    if let Some(prefix) = sysv_prefix(lowered, arrays, narrow) {
        bytes(&mut out, &prefix.bytes);
    } else if shim_frame(lowered, arrays, narrow) == Some(SysvFrame::Direct) {
        for &(word, bytes) in narrow {
            let ext = match bytes { 4 => "mov", _ => "movzx" };
            if let Some(&reg) = ARGUMENT_REGISTERS.get(word) {
                writeln!(out, "\t{ext} {}, {}", register_at(reg, 4), register_at(reg, bytes)).unwrap();
            }
        }
        if lowered.entry() > 0 {
            writeln!(out, "\tjmp .L{symbol}_entry\n\t.p2align 4").unwrap();
        }
    } else {
        // The certified entry already preserves `rbx, rbp, r12..r15`; only
        // save `rbp` when this shim overwrites it to pass the stack floor,
        // and `rbx` when `sret` uses it to scatter `RESULT_REGISTERS`.
        let saved_regs = u64::from(lowered.guarded) + u64::from(sret);
        if lowered.guarded {
            writeln!(out, "\tpush {}", REGISTER_NAMES[5]).unwrap();
        }
        if sret {
            writeln!(out, "\tpush {}", REGISTER_NAMES[3]).unwrap();
            // When answering 3..=9 words, System V passes the hidden `sret`
            // pointer in RDI and shifts user words right by one (words 0..4
            // in RSI..R9, words 5..7 on the caller's stack). Save RDI on the
            // shim's stack before carving stack arrays and pushing words 6..7.
            writeln!(out, "\tpush rdi").unwrap();
        }
        // `saved_regs`, the saved `sret` pointer (when `sret`), and the
        // caller's return address lie below the caller's stack words: push the
        // last word first, each push moving the rest up by 8.
        let caller_stack_base = 8 * (saved_regs + u64::from(sret) + 1);
        // The arrays' words are the entry's last: `(word index, what)`, the
        // address (`Some(offset)` into the carve) then the count.
        let first_array_word = words - 2 * arrays.0.len();
        let array_word = |w: usize| -> Option<(Option<u64>, u64)> {
            let k = w.checked_sub(first_array_word)?;
            let (_, count) = arrays.0[k / 2];
            Some((if k % 2 == 0 { Some(offsets[k / 2]) } else { None }, count))
        };
        if carve > 0 { writeln!(out, "\tsub rsp, {carve}").unwrap(); }
        for (pushed, w) in (ARGUMENT_REGISTERS.len()..words).rev().enumerate() {
            let pushed = 8 * pushed as u64;
            match array_word(w) {
                None => {
                    let off = if sret {
                        // Under `sret`, caller word 5 is at +0, word 6 at +8, word 7 at +16.
                        carve + caller_stack_base + 8 * (w - (ARGUMENT_REGISTERS.len() - 1)) as u64 + pushed
                    } else {
                        carve + caller_stack_base + 8 * (w - ARGUMENT_REGISTERS.len()) as u64 + pushed
                    };
                    writeln!(out, "\tpush qword ptr [rsp + {off}]").unwrap();
                }
                Some((Some(at), _)) => writeln!(out, "\tlea rax, [rsp + {}]\n\tpush rax", at + pushed).unwrap(),
                Some((None, count)) => writeln!(out, "\tpush {count}").unwrap(),
            }
        }
        if sret {
            // Shift caller words 0..4 down from RSI, RDX, RCX, R8, R9 into
            // RDI, RSI, RDX, RCX, R8 (low to high so no source is clobbered),
            // and load caller word 5 from the caller's stack into R9.
            for (w, &dst) in ARGUMENT_REGISTERS.iter().enumerate().take(words) {
                if array_word(w).is_some() { continue; }
                if w + 1 < ARGUMENT_REGISTERS.len() {
                    writeln!(out, "\tmov {}, {}", REGISTER_NAMES[dst as usize], REGISTER_NAMES[ARGUMENT_REGISTERS[w + 1] as usize]).unwrap();
                } else {
                    writeln!(out, "\tmov {}, qword ptr [rsp + {}]", REGISTER_NAMES[dst as usize], 8 * stacked as u64 + carve + caller_stack_base).unwrap();
                }
            }
        }
        for (w, &reg) in ARGUMENT_REGISTERS.iter().enumerate().take(words) {
            match array_word(w) {
                None => {}
                Some((Some(at), _)) => writeln!(out, "\tlea {}, [rsp + {}]", REGISTER_NAMES[reg as usize], at + 8 * stacked as u64).unwrap(),
                Some((None, count)) => writeln!(out, "\tmov {}, {count}", REGISTER_NAMES[reg as usize]).unwrap(),
            }
        }
        for &(word, bytes) in narrow {
            let (ext, ptr) = match bytes { 4 => ("mov", "dword"), 2 => ("movzx", "word"), _ => ("movzx", "byte") };
            match ARGUMENT_REGISTERS.get(word) {
                Some(&reg) => writeln!(out, "\t{ext} {}, {}", register_at(reg, 4), register_at(reg, bytes)).unwrap(),
                None => {
                    let at = 8 * (word - ARGUMENT_REGISTERS.len());
                    writeln!(out, "\t{ext} eax, {ptr} ptr [rsp + {at}]\n\tmov qword ptr [rsp + {at}], rax").unwrap();
                }
            }
        }
        if lowered.guarded {
            writeln!(out, "\tmovabs rax, {}\n\tmov rbp, rsp\n\tsub rbp, rax", lowered.budget).unwrap();
        }
        writeln!(out, "\tcall .L{symbol}_entry").unwrap();
        if sret {
            // RBX is not in RESULT_REGISTERS: load the saved `sret` pointer,
            // store every answer word in order, and return `sret` in RAX per System V.
            writeln!(out, "\tmov rbx, qword ptr [rsp + {}]", 8 * stacked as u64 + carve).unwrap();
            for (i, &reg) in RESULT_REGISTERS.iter().take(lowered.results.len()).enumerate() {
                writeln!(out, "\tmov qword ptr [rbx + {}], {}", 8 * i, REGISTER_NAMES[reg as usize]).unwrap();
            }
            writeln!(out, "\tmov rax, rbx").unwrap();
            writeln!(out, "\tadd rsp, {}", 8 * stacked as u64 + carve + 8).unwrap();
            writeln!(out, "\tpop {}", REGISTER_NAMES[3]).unwrap();
        } else if stacked > 0 || carve > 0 {
            writeln!(out, "\tadd rsp, {}", 8 * stacked as u64 + carve).unwrap();
        }
        if lowered.guarded {
            writeln!(out, "\tpop {}", REGISTER_NAMES[5]).unwrap();
        }
        out.push_str("\tret\n\t.p2align 4\n");
    }
    writeln!(out, ".L{symbol}_program:").unwrap();
    let (before, from_entry) = lowered.program().split_at(lowered.entry());
    bytes(&mut out, before);
    writeln!(out, ".L{symbol}_entry:").unwrap();
    bytes(&mut out, from_entry);
    writeln!(out, "\t.size {symbol}, .-{symbol}").unwrap();
    out.push_str("\t.att_syntax prefix\n\t.section .note.GNU-stack,\"\",@progbits\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seq(name: &str, elem: u8, mode: Mode) -> Param { Param { name: name.into(), layout: Layout::Seq(SeqElem::Word(elem)), mode } }
    fn rec_seq(name: &str, fields: Vec<u8>, mode: Mode) -> Param { Param { name: name.into(), layout: Layout::Seq(SeqElem::Record(fields)), mode } }
    fn word(name: &str) -> Param { Param { name: name.into(), layout: Layout::Word(8), mode: Mode::Read } }

    #[test]
    fn arguments_read_at_their_parameters_layout() {
        assert_eq!(parse_arg(&word("n"), "0x2a"), Ok(Arg::Word(42)));
        assert!(parse_arg(&Param { name: "b".into(), layout: Layout::Word(1), mode: Mode::Read }, "256").unwrap_err().contains("8-bit"));
        assert_eq!(parse_arg(&seq("t", 1, Mode::Read), "str:ab"), Ok(Arg::Buffer { bytes: vec![97, 98], count: 2 }));
        assert_eq!(parse_arg(&seq("w", 8, Mode::Write), "[1, 2]"),
            Ok(Arg::Buffer { bytes: [1u64.to_le_bytes(), 2u64.to_le_bytes()].concat(), count: 2 }));
        assert_eq!(parse_arg(&seq("w", 2, Mode::Write), "zeros:3"), Ok(Arg::Buffer { bytes: vec![0; 6], count: 3 }));
        assert_eq!(parse_arg(&seq("w", 1, Mode::Write), "[]"), Ok(Arg::Buffer { bytes: vec![], count: 0 }));
        assert!(parse_arg(&seq("w", 8, Mode::Read), "str:x").is_err());
        assert!(parse_arg(&seq("w", 2, Mode::Read), "hex:010203").unwrap_err().contains("whole number"));
        let rec = Param { name: "p".into(), layout: Layout::Record(vec![8, 4]), mode: Mode::Write };
        assert_eq!(parse_arg(&rec, "5,6"), Ok(Arg::Buffer { bytes: vec![5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0], count: 1 }));
        assert!(parse_arg(&rec, "5").unwrap_err().contains("2 fields"));
        let rseq = rec_seq("toks", vec![1, 4, 4], Mode::Write);
        assert_eq!(
            parse_arg(&rseq, "1,10,20;2,30,40"),
            Ok(Arg::Buffer {
                bytes: vec![1, 10, 0, 0, 0, 20, 0, 0, 0, 2, 30, 0, 0, 0, 40, 0, 0, 0],
                count: 2,
            })
        );
        assert_eq!(parse_arg(&rseq, "zeros:2"), Ok(Arg::Buffer { bytes: vec![0; 18], count: 2 }));
        assert_eq!(signature("f", &[rseq.clone()], &[Layout::Word(8)]), "f(toks: &mut [{u8, u32, u32}]) -> u64");
        assert_eq!(c_declaration("f", &[rseq], &[Layout::Word(8)]), Some("uint64_t f(void *toks, uint64_t toks_len);".into()));
    }

    #[test]
    fn buffers_are_aligned_and_passed_with_their_counts() {
        let params = [seq("a", 1, Mode::Read), word("n"), seq("b", 8, Mode::Write)];
        let args = [Arg::Buffer { bytes: vec![1, 2, 3], count: 3 }, Arg::Word(9), Arg::Buffer { bytes: vec![0; 16], count: 2 }];
        let data = lay_data(&args);
        assert_eq!(data.at, [Some(DATA_ADDRESS), None, Some(DATA_ADDRESS + 16)]);
        assert_eq!(entry_words(&params, &args, &data), [DATA_ADDRESS, 3, 9, DATA_ADDRESS + 16, 2]);
        assert_eq!(written_buffers(&params, &args, &data), [(DATA_ADDRESS + 16, 16)]);
    }

    #[test]
    fn a_report_reads_back_by_name() {
        let params = [seq("dst", 8, Mode::Write), word("n")];
        let args = [Arg::Buffer { bytes: vec![0; 16], count: 2 }, Arg::Word(2)];
        let mut out = 7u64.to_le_bytes().to_vec();
        out.extend_from_slice(&11u64.to_le_bytes());
        out.extend_from_slice(&22u64.to_le_bytes());
        assert_eq!(read_report(&out, 1, &params, &args), Ok((vec![7], vec![("dst".to_string(), vec![11, 22])])));
        assert!(read_report(&out[..20], 1, &params, &args).is_err());
    }

    // The prelude's jump lands on the start code, wherever the program ends;
    // the report harness's call lands on the entry's label; words past the
    // sixth are pushed, the last first.
    #[test]
    fn the_harnesses_land_where_they_should() {
        let lowered = Lowered { bytes: (0..40).collect(), program_len: 30, labels: vec![12], parameters: vec![false, false], results: vec![false], budget: 4096, guarded: false, room: 64 };
        let (code, entry) = elf_code(&lowered, &[1, 2], &[], Harness::Start);
        assert_eq!(entry, 0);
        let jump = 20;
        assert_eq!(code[jump], 0xe9);
        let rel = i32::from_le_bytes(code[jump + 1..jump + 5].try_into().unwrap()) as usize;
        assert_eq!(&code[jump + 5 + rel..], lowered.start());
        let (code, _) = elf_code(&lowered, &[1, 2], &[(DATA_ADDRESS, 4)], Harness::Report);
        let call = code.iter().position(|&b| b == 0xe8).unwrap();
        let rel = i32::from_le_bytes(code[call + 1..call + 5].try_into().unwrap()) as usize;
        let program_at = code.len() - lowered.program_len;
        assert_eq!(call + 5 + rel, program_at + 12);
        let (code, _) = elf_code(&lowered, &[1, 2, 3, 4, 5, 6, 7, 8], &[], Harness::Start);
        let mut pushed = Vec::new();
        mov_imm(&mut pushed, 0, 8);
        push(&mut pushed, 0);
        mov_imm(&mut pushed, 0, 7);
        push(&mut pushed, 0);
        mov_imm(&mut pushed, 7, 1);
        assert_eq!(&code[..pushed.len()], &pushed[..]);
    }

    #[test]
    fn an_arena_is_a_zero_filled_segment_after_its_bump_word() {
        let file = elf_file_with(&[0xc3], 0, &[], Some(4096));
        assert_eq!(u16::from_le_bytes(file[56..58].try_into().unwrap()), 3);
        // The second header: loaded at the arena, eight file bytes (the bump
        // word), the arena's end in memory.
        let ph = &file[64 + 56..64 + 112];
        let word = |k: usize| u64::from_le_bytes(ph[8 + 8 * k..16 + 8 * k].try_into().unwrap());
        assert_eq!((word(1), word(3), word(4)), (ARENA_ADDRESS, 8, 16 + 4096));
        let at = word(0) as usize;
        assert_eq!(u64::from_le_bytes(file[at..at + 8].try_into().unwrap()), ARENA_ADDRESS + 16);
        assert_eq!(file.len(), at + 8);
    }

    #[test]
    fn the_elf_header_names_its_entry_and_segments() {
        let file = elf_file(&[0xc3], 0, &[1, 2, 3]);
        assert_eq!(&file[..4], b"\x7fELF");
        let entry = u64::from_le_bytes(file[24..32].try_into().unwrap());
        assert_eq!(file[(entry - TEXT_ADDRESS) as usize], 0xc3);
        assert_eq!(u16::from_le_bytes(file[56..58].try_into().unwrap()), 3);
        assert_eq!(&file[file.len() - 3..], &[1, 2, 3]);
        assert_eq!((file.len() - 3) % PAGE as usize, 0);
    }

    #[test]
    fn direct_symbol_has_the_checked_extension_bytes() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![false; 6],
            results: vec![false], budget: 4096, guarded: false, room: 64 };
        let ns = [(0, 1), (1, 2), (2, 4), (3, 1), (4, 2), (5, 4)];
        let prefix = |code: &Lowered| sysv_prefix(code, &StackArrays::default(), &ns).map(|p| p.bytes);
        // mixed_adapter in x86_64_sysv_tests.hthr
        assert_eq!(prefix(&code).unwrap(), [0x40, 0x0f, 0xb6, 0xff, 0x0f, 0xb7, 0xf6, 0x89, 0xd2,
            0x0f, 0xb6, 0xc9, 0x45, 0x0f, 0xb7, 0xc0, 0x45, 0x89, 0xc9]);
        assert!(assembly("f", &code, &ns, &[]).contains("0x45, 0x89, 0xc9\n.Lf_program:"));
        code.labels[0] = 1;
        assert!(prefix(&code).is_none());
        code.labels[0] = 0;
        code.guarded = true;
        assert_eq!(sysv_prefix(&code, &StackArrays::default(), &ns).unwrap().frame, SysvFrame::Guarded { budget: 4096 });
        code.budget = 7;
        assert!(prefix(&code).is_none());
        code.budget = 4096;
        code.guarded = false;
        for words in 7..=8 {
            code.parameters.resize(words, false);
            assert!(prefix(&code).is_some());
            assert_eq!(sysv_prefix(&code, &StackArrays::default(), &[(words - 1, 4)]).map(|p| p.frame),
                Some(SysvFrame::Stacked));
        }
        code.parameters.push(false);
        assert!(prefix(&code).is_some());
        assert!(sysv_prefix(&code, &StackArrays::default(), &[(8, 4)]).is_some());
        code.parameters.resize(MAX_WORDS, false);
        assert!(prefix(&code).is_some());
        code.parameters.push(false);
        assert!(prefix(&code).is_none());
        code.parameters.truncate(5);
        code.results.resize(3, false);
        // The sixth narrow word no longer exists.
        assert!(prefix(&code).is_none());
        assert!(sysv_prefix(&code, &StackArrays::default(), &ns[..5]).is_some());
    }

    #[test]
    fn triple_prefix_is_limited_to_the_proved_call_shape() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![true, false],
            results: vec![false; 3], budget: 4096, guarded: false, room: 64 };
        let arrays = StackArrays::default();
        let prefix = sysv_prefix(&code, &arrays, &[]).unwrap();
        assert_eq!(prefix.frame, SysvFrame::Triple);
        assert_eq!(prefix.bytes.len(), 50);
        assert_eq!(&prefix.bytes[15..20], &[0xe8, 30, 0, 0, 0]);
        assert_eq!(shim_stack(&code, &[]), 16);
        assert_eq!(sysv_prefix(&code, &arrays, &[(1, 4)]).unwrap().frame, SysvFrame::Wide { args: 2, results: 3, budget: None });
        assert!(sysv_prefix(&code, &arrays, &[(0, 4)]).is_none());
        assert_eq!(sysv_prefix(&code, &StackArrays(vec![(8, 1)]), &[]).unwrap().frame,
            SysvFrame::ArrayWide { args: 0, results: 3, budget: 4096 });
        code.results[1] = true;
        let view = sysv_prefix(&code, &arrays, &[]).unwrap();
        assert_eq!(view.frame, SysvFrame::Wide { args: 2, results: 3, budget: None });
        assert_eq!(view.results, [false, true, false]);
        code.results[1] = false;
        code.parameters[0] = false;
        assert_eq!(sysv_prefix(&code, &arrays, &[]).unwrap().frame, SysvFrame::Wide { args: 2, results: 3, budget: None });
        assert_eq!(shim_stack(&code, &[]), 16);
    }

    #[test]
    fn views_use_the_same_scatter_as_scalar_results() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![true, false, false, false],
            results: vec![false, false, false, true, false], budget: 4096, guarded: false, room: 64 };
        let arrays = StackArrays::default();
        let prefix = sysv_prefix(&code, &arrays, &[]).unwrap();
        assert_eq!(prefix.frame, SysvFrame::Wide { args: 4, results: 5, budget: None });
        assert_eq!(prefix.results, [false, false, false, true, false]);
        assert_eq!(prefix.bytes.len(), 87);
        assert_eq!(&prefix.bytes[24..29], &[0xe8, 58, 0, 0, 0]);
        assert_eq!(shim_stack(&code, &[]), 16);
        assert!(sysv_prefix(&code, &arrays, &[(2, 4)]).is_some());
        assert!(sysv_prefix(&code, &StackArrays(vec![(8, 1)]), &[]).is_none());
        let unguarded = prefix.bytes;
        code.guarded = true;
        let guarded = sysv_prefix(&code, &arrays, &[]).unwrap();
        assert_eq!(guarded.frame, SysvFrame::Wide { args: 4, results: 5, budget: Some(4096) });
        assert_eq!(shim_stack(&code, &[]), 32);
        assert!(guarded.bytes.ends_with(&unguarded[29..]));
        code.guarded = false;
        code.results.swap(3, 4);
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
        code.results = vec![true, true, false];
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
        code.parameters.resize(7, false);
        for results in 4..=RESULT_REGISTERS.len() {
            code.results = vec![false; results];
            let scalar = sysv_prefix(&code, &arrays, &[(6, 2)]).unwrap().bytes;
            code.results[0] = true;
            code.results[results - 2] = true;
            let views = sysv_prefix(&code, &arrays, &[(6, 2)]).unwrap();
            assert_eq!(views.widths, [2]);
            assert_eq!(views.bytes, scalar);
            assert_eq!(shim_stack(&code, &[(6, 2)]), 32);
        }
    }

    #[test]
    fn the_shim_loads_the_stack_words_only_when_there_are_any() {
        let mut lowered = Lowered { bytes: vec![0x90, 0xc3], program_len: 2, labels: vec![1], parameters: vec![false; 6], results: vec![false], budget: 4096, guarded: false, room: 64 };
        let text = assembly("f", &lowered, &[], &["about".into()]);
        assert!(!text.contains("push") && !text.contains("add rsp") && !text.contains("call "), "{text}");
        assert!(text.contains("f:\n\tjmp .Lf_entry\n"), "{text}");
        assert!(text.contains(".Lf_program:\n\t.byte 0x90\n.Lf_entry:\n\t.byte 0xc3"), "{text}");
        assert_eq!(shim_stack(&lowered, &[]), 0);
        // Entry at byte 0 falls straight into the certified code with zero shim instructions.
        lowered.labels = vec![0];
        let text = assembly("f", &lowered, &[], &[]);
        assert_eq!(text.matches(".Lf_entry:").count(), 1, "{text}");
        assert!(text.contains("f:\n.Lf_program:\n.Lf_entry:\n\t.byte "), "{text}");
        assert!(!text.contains("jmp ") && !text.contains("call ") && !text.contains("push "), "{text}");
        // Guarded entry saves only `rbp` (certified code already preserves rbx, r12..r15) and sets the floor.
        lowered.guarded = true;
        let guarded = sysv_prefix(&lowered, &StackArrays::default(), &[]).unwrap();
        // down_frame in bytes_level_sysv_guard_tests.hthr
        assert_eq!(guarded.bytes, [0x48, 0x83, 0xc4, 0xf8, 0x48, 0x89, 0x6c, 0x24, 0, 0x48, 0xb8, 0, 0x10, 0, 0, 0, 0, 0, 0,
            0x48, 0x89, 0xe5, 0x48, 0x29, 0xc5, 0xe8, 10, 0, 0, 0, 0x48, 0x8b, 0x6c, 0x24, 0, 0x48, 0x83, 0xc4, 8, 0xc3]);
        assert!(assembly("f", &lowered, &[], &[]).contains("0x48, 0x83, 0xc4, 0x08, 0xc3\n.Lf_program:"));
        assert_eq!(shim_stack(&lowered, &[]), 16);
        // stacked_prefix in bytes_level_sysv_guard_tests.hthr.
        lowered.parameters = vec![false; 8];
        let mixed = sysv_prefix(&lowered, &StackArrays::default(), &[(6, 1)]).unwrap();
        assert_eq!(mixed.widths, [1, 8]);
        assert_eq!(mixed.bytes, [
            0x48, 0x83, 0xc4, 0xf8, 0x48, 0x89, 0x6c, 0x24, 0,
            0x48, 0x83, 0xc4, 0xf0, 0x48, 0x8b, 0x44, 0x24, 40, 0x48, 0x89, 0x44, 0x24, 8,
            0x48, 0x8b, 0x44, 0x24, 32, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x44, 0x24, 0,
            0x48, 0xb8, 0, 0x10, 0, 0, 0, 0, 0, 0, 0x48, 0x89, 0xe5, 0x48, 0x29, 0xc5,
            0xe8, 14, 0, 0, 0, 0x48, 0x83, 0xc4, 16, 0x48, 0x8b, 0x6c, 0x24, 0, 0x48, 0x83, 0xc4, 8, 0xc3,
        ]);
        for words in 7..=MAX_WORDS {
            lowered.parameters.resize(words, false);
            let guarded = sysv_prefix(&lowered, &StackArrays::default(), &[]).unwrap();
            assert_eq!(guarded.widths, vec![8; words - 6]);
            assert_eq!(shim_stack(&lowered, &[]), (16 + 16 * (words - 6).div_ceil(2)) as u64);
        }
        lowered.parameters.push(false);
        assert!(sysv_prefix(&lowered, &StackArrays::default(), &[]).is_none());
        lowered.guarded = false;
        for words in 7..=8 {
            lowered.parameters.resize(words, false);
            let text = assembly("f", &lowered, &[], &[]);
            assert!(text.contains("f:\n.Lf_program:\n.Lf_entry:"), "{text}");
            assert_eq!(shim_stack(&lowered, &[]), 0);
            // One narrow stacked word forces a private copy of all stacked words.
            let narrow = [(words - 1, 4)];
            let text = assembly("f", &lowered, &narrow, &[]);
            assert!(!text.contains("\tpush ") && !text.contains("\tcall "), "{text}");
            let prefix = sysv_prefix(&lowered, &StackArrays::default(), &narrow).unwrap();
            let reserve = if words == 7 { 8 } else { 24 };
            assert!(prefix.bytes.ends_with(&[0xe8, 5, 0, 0, 0, 0x48, 0x83, 0xc4, reserve, 0xc3]));
            assert_eq!(shim_stack(&lowered, &narrow), u64::from(reserve) + 8);
        }
    }

    // Stack arrays (owned_stack.hthr): carved below the saved registers,
    // each at a 16-byte boundary, lent as address and count in the words
    // the entry reads them from, and given back after the call.
    #[test]
    fn the_shim_carves_and_lends_stack_arrays() {
        let arrays = StackArrays(vec![(4, 256)]);
        assert_eq!(arrays.layout(), (vec![0], 1024));
        assert_eq!(arrays.args(), [Arg::Buffer { bytes: vec![0; 1024], count: 256 }]);
        // The crc_frame literal in bytes_level_sysv_array_tests.hthr checks
        // the 1024-byte table, eight alignment bytes and a private return.
        let mut lowered = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![false, true, false, true, false],
            results: vec![false], budget: 4096, guarded: false, room: 64 };
        let prefix = sysv_prefix(&lowered, &arrays, &[(0, 4)]).unwrap();
        assert_eq!(prefix.frame, SysvFrame::Arrays { args: 3 });
        assert_eq!(prefix.bytes, [0x89, 0xff, 0x48, 0x81, 0xc4, 0xf8, 0xfb, 0xff, 0xff, 0x48, 0x89, 0xe1, 0x49, 0xb8, 0, 1, 0, 0, 0, 0, 0, 0,
            0xe8, 8, 0, 0, 0, 0x48, 0x81, 0xc4, 8, 4, 0, 0, 0xc3]);
        assert!(stack_line_with(&lowered, &arrays, &[(0, 4)]).contains("the shim's 1040 "));
        // Two arrays after five words: the first's address in R9, the rest
        // pushed last word first, each `lea` past the pushes before it.
        let arrays = StackArrays(vec![(1, 10), (8, 3)]);
        assert_eq!(arrays.layout(), (vec![0, 16], 48));
        lowered.parameters = vec![false; 9];
        let text = assembly_with("f", &lowered, &[], &arrays, &[]);
        let pushes = "\tsub rsp, 48\n\tpush 3\n\tlea rax, [rsp + 24]\n\tpush rax\n\tpush 10\n\tlea r9, [rsp + 24]\n";
        assert!(text.contains(pushes) && text.contains("\tadd rsp, 72\n"), "{text}");
        // A caller's seventh word is read past the carve (16) + ret (8) + 2 pushes (16) = 40.
        let arrays = StackArrays(vec![(2, 8)]);
        let text = assembly_with("f", &lowered, &[], &arrays, &[]);
        assert!(text.contains("\tsub rsp, 16\n\tpush 8\n\tlea rax, [rsp + 8]\n\tpush rax\n\tpush qword ptr [rsp + 40]\n"), "{text}");
        // No arrays: the shim is `assembly`'s.
        assert_eq!(assembly_with("f", &lowered, &[], &StackArrays::default(), &[]), assembly("f", &lowered, &[], &[]));
    }

    #[test]
    fn private_array_prefix_checks_the_whole_scratch_layout() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![],
            results: vec![false], budget: 4096, guarded: false, room: 64 };
        for args in 0..=4 {
            code.parameters = vec![false; args];
            code.parameters.extend([true, false]);
            for count in [0, 1, 14, 15, 512] {
                let arrays = StackArrays(vec![(8, count)]);
                let prefix = sysv_prefix(&code, &arrays, &[]).unwrap();
                assert_eq!(prefix.frame, SysvFrame::Arrays { args });
                let at = if count <= 14 { 4 } else { 7 };
                assert_eq!(&prefix.bytes[at + 5..at + 13], &count.to_le_bytes());
                assert_eq!(prefix.bytes[at + 13], 0xe8);
                assert_eq!(prefix.bytes.len(), at + 18 + usize::from(prefix.bytes[at + 14]));
                assert_eq!(shim_stack_with(&code, &arrays, &[]), (count * 8).div_ceil(16) * 16 + 16);
            }
        }
        let arrays = StackArrays(vec![(8, 1)]);
        assert!(sysv_prefix(&code, &arrays, &[(5, 1)]).is_none());
        assert!(sysv_prefix(&code, &StackArrays(vec![(8, 513)]), &[]).is_none());
        assert!(sysv_prefix(&code, &StackArrays(vec![(3, 1)]), &[]).is_none());
        assert!(sysv_prefix(&code, &StackArrays(vec![(8, 1), (8, 1)]), &[]).is_none());
        let mut multi = code.clone();
        multi.parameters = vec![true, false, true, false, true, false];
        let three = StackArrays(vec![(1, 0), (4, 65), (8, 2)]);
        let prefix = sysv_prefix(&multi, &three, &[]).unwrap();
        assert_eq!(prefix.frame, SysvFrame::Arrays { args: 0 });
        assert_eq!(prefix.arrays, three.0);
        assert_eq!(shim_stack_with(&multi, &three, &[]), 304);
        assert_eq!(&prefix.bytes[23..30], &[0x48, 0x81, 0xc2, 0, 0, 0, 0]);
        assert_eq!(&prefix.bytes[43..50], &[0x49, 0x81, 0xc0, 0x10, 1, 0, 0]);
        let two = StackArrays(vec![(2, 1), (8, 510)]);
        assert_eq!(sysv_prefix(&multi, &two, &[]).unwrap().frame, SysvFrame::Arrays { args: 2 });
        assert!(sysv_prefix(&multi, &StackArrays(vec![(2, 1), (8, 511)]), &[]).is_none());
        assert!(sysv_prefix(&multi, &StackArrays(vec![(8, u64::MAX), (8, 0)]), &[]).is_none());
        code.guarded = true;
        assert_eq!(sysv_prefix(&code, &arrays, &[]).unwrap().frame, SysvFrame::ArrayStack { args: 4, budget: Some(4096) });
        assert_eq!(shim_stack_with(&code, &arrays, &[]), 48);
        code.budget = 7;
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
        code.guarded = false;
        code.parameters[4] = false;
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
    }

    #[test]
    fn private_array_arguments_can_cross_r9_and_fill_the_stack() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![],
            results: vec![false], budget: 4096, guarded: false, room: 64 };
        let arrays = StackArrays(vec![(8, 512)]);
        for args in 5..=MAX_WORDS - 2 {
            code.parameters = vec![false; args];
            code.parameters.extend([true, false]);
            let prefix = sysv_prefix(&code, &arrays, &[]).unwrap();
            assert_eq!(prefix.frame, SysvFrame::ArrayStack { args, budget: None });
            assert_eq!(prefix.widths, vec![8; args.saturating_sub(6)]);
            let reserve = 4096 + 8 + 16 * (args - 4).div_ceil(2);
            assert_eq!(shim_stack_with(&code, &arrays, &[]), (reserve + 8) as u64);
            assert_eq!(&prefix.bytes[3..7], &(-(reserve as i32)).to_le_bytes());
            assert_eq!(&prefix.bytes[prefix.bytes.len() - 5..prefix.bytes.len() - 1], &(reserve as i32).to_le_bytes());
            // The hidden length has no corresponding public argument.
            assert!(sysv_prefix(&code, &arrays, &[(args + 1, 1)]).is_none());
        }
        code.parameters.insert(0, false);
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
    }

    #[test]
    fn narrow_stack_frames_cross_displacement_and_immediate_limits() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![],
            results: vec![false], budget: 4096, guarded: false, room: 64 };
        for n in 1..=MAX_WORDS - 6 {
            code.parameters.resize(n + 6, false);
            let narrow = [(n + 5, 1)];
            let shim = sysv_prefix(&code, &StackArrays::default(), &narrow).unwrap();
            let space = shim_stack(&code, &narrow);
            assert_eq!(space, 16 * (n as u64 / 2 + 1));
            if n <= 15 {
                assert!(shim.bytes.ends_with(&[0xe8, 5, 0, 0, 0, 0x48, 0x83, 0xc4, (space - 8) as u8, 0xc3]));
            } else {
                assert!(shim.bytes.starts_with(&[0x48, 0x81, 0xc4]));
                assert_eq!(shim.bytes[3..7], (8 - space as i32).to_le_bytes());
                assert_eq!(shim.bytes[7..11], [0x48, 0x8b, 0x84, 0x24]);
                assert_eq!(shim.bytes[11..15], (space as u32 + 8 * (n as u32 - 1)).to_le_bytes());
                assert_eq!(shim.bytes[15..18], [0x0f, 0xb6, 0xc0]);
                assert_eq!(shim.bytes[20], if n == 16 { 0x44 } else { 0x84 });
                let end = shim.bytes.len();
                assert_eq!(shim.bytes[end-13..end-5], [0xe8, 8, 0, 0, 0, 0x48, 0x81, 0xc4]);
                assert_eq!(shim.bytes[end-5..end-1], (space as u32 - 8).to_le_bytes());
            }
            if n == 256 { assert_eq!(shim.bytes.len(), 4071); }
        }
    }

    // A narrow word is cleared above its width, in its register or in the
    // private copy on the stack. A sequence's words are left alone.
    #[test]
    fn the_shim_clears_narrow_words() {
        let narrow = |l: Layout| Param { name: "x".into(), layout: l, mode: Mode::Read };
        let params = [seq("a", 4, Mode::Read), narrow(Layout::Word(4)), narrow(Layout::Word(1)), narrow(Layout::Word(2)), narrow(Layout::Word(8)),
            seq("b", 1, Mode::Read), narrow(Layout::Word(4))];
        assert_eq!(narrow_words(&params), [(2, 4), (3, 1), (4, 2), (8, 4)]);
        let mut lowered = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![false; 8], results: vec![false], budget: 4096, guarded: false, room: 64 };
        let ns = [(2, 4), (3, 1), (4, 2), (5, 1), (6, 4)];
        let prefix = sysv_prefix(&lowered, &StackArrays::default(), &ns).unwrap();
        assert_eq!(prefix.frame, SysvFrame::Stacked);
        assert_eq!(prefix.widths, [4, 8]);
        assert_eq!(prefix.registers, &ns[..4]);
        assert_eq!(prefix.bytes, [
            0x89, 0xd2, 0x0f, 0xb6, 0xc9, 0x45, 0x0f, 0xb7, 0xc0, 0x45, 0x0f, 0xb6, 0xc9,
            0x48, 0x83, 0xc4, 0xe8, 0x48, 0x8b, 0x44, 0x24, 0x28, 0x48, 0x89, 0x44, 0x24, 8,
            0x48, 0x8b, 0x44, 0x24, 0x20, 0x89, 0xc0, 0x48, 0x89, 0x44, 0x24, 0,
            0xe8, 5, 0, 0, 0, 0x48, 0x83, 0xc4, 24, 0xc3,
        ]);
        lowered.parameters.push(false);
        lowered.guarded = true;
        let prefix = sysv_prefix(&lowered, &StackArrays::default(), &ns).unwrap();
        assert_eq!(prefix.frame, SysvFrame::Guarded { budget: 4096 });
        assert_eq!(prefix.widths, [4, 8, 8]);
        assert_eq!(shim_stack(&lowered, &ns), 48);
        assert_eq!(register_at(7, 1), "dil");
        assert_eq!(register_at(6, 2), "si");
    }

    #[test]
    fn signatures_are_said_for_a_reader_and_for_c() {
        let params = [seq("text", 1, Mode::Read), word("n"), seq("dst", 8, Mode::Write)];
        assert_eq!(signature("f", &params, &[Layout::Word(8)]), "f(text: &[u8], n: u64, dst: &mut [u64]) -> u64");
        assert_eq!(c_declaration("f", &params, &[]).as_deref(),
            Some("void f(const uint8_t *text, uint64_t text_len, uint64_t n, uint64_t *dst, uint64_t dst_len);"));
        assert_eq!(
            c_declaration("f3", &[word("a")], &[Layout::Word(8), Layout::Word(8), Layout::Word(4)]).as_deref(),
            Some("struct f3_answer { uint64_t w0, w1, w2; } f3(uint64_t a);")
        );
        // Flattened `&mut RingBuf<u64>`: three `&mut u64` fields + `&mut [u64]` slice + `u64` value -> void surface result, 3 returned words via sret.
        let rb_params = [
            Param { name: "rb_head".into(), layout: Layout::Word(8), mode: Mode::Write },
            Param { name: "rb_len".into(), layout: Layout::Word(8), mode: Mode::Write },
            Param { name: "rb_cap".into(), layout: Layout::Word(8), mode: Mode::Write },
            seq("rb_buf", 8, Mode::Write),
            word("v"),
        ];
        assert_eq!(
            signature("ring_buf_push", &rb_params, &[]),
            "ring_buf_push(rb_head: &mut u64, rb_len: &mut u64, rb_cap: &mut u64, rb_buf: &mut [u64], v: u64)"
        );
        assert_eq!(
            c_declaration("ring_buf_push", &rb_params, &[]).as_deref(),
            Some("struct ring_buf_push_answer { uint64_t w0, w1, w2; } ring_buf_push(uint64_t rb_head, uint64_t rb_len, uint64_t rb_cap, uint64_t *rb_buf, uint64_t rb_buf_len, uint64_t v);")
        );
        assert_eq!(
            c_declaration("inc", &[Param { name: "x".into(), layout: Layout::Word(8), mode: Mode::Write }], &[]).as_deref(),
            Some("uint64_t inc(uint64_t x);")
        );
    }

    #[test]
    fn wide_sret_prefix_checks_shape_stack_and_call_target() {
        let arrays = StackArrays::default();
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![],
            results: vec![], budget: 4096, guarded: false, room: 64 };
        for (args, results, len) in [(6, 3, 64), (6, 4, 71), (7, 3, 82), (7, 4, 89), (8, 3, 92), (9, 4, 109)] {
            code.parameters = vec![false; args];
            code.parameters[3] = true;
            code.results = vec![false; results];
            let prefix = sysv_prefix(&code, &arrays, &[]).unwrap();
            assert_eq!(prefix.frame, SysvFrame::Wide { args, results, budget: None });
            assert_eq!(prefix.bytes.len(), len);
            let call = if args == 6 { 29 } else { 33 + 10 * (args - 6) };
            assert_eq!(&prefix.bytes[call..call + 5], &[0xe8, (len - call - 5) as u8, 0, 0, 0]);
            assert_eq!(shim_stack(&code, &[]), 16 * (1 + (args as u64 - 5) / 2));
            assert!(sysv_prefix(&code, &arrays, &[(0, 4)]).is_some());
            assert!(sysv_prefix(&code, &StackArrays(vec![(8, 1)]), &[]).is_none());
            code.results[results - 1] = true;
            assert!(sysv_prefix(&code, &arrays, &[]).is_none());
        }
        code.results = vec![false; 3];
        for args in 0..6 {
            code.parameters = vec![false; args];
            let prefix = sysv_prefix(&code, &arrays, &[]).unwrap();
            assert_eq!(prefix.bytes.len(), 59);
            assert!(prefix.widths.is_empty());
            assert_eq!(shim_stack(&code, &[]), 16);
        }
        code.parameters = vec![false; MAX_WORDS + 1];
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
    }

    #[test]
    fn indirect_scratch_frames_reload_six_before_narrowing_and_restore_after_scatter() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0],
            parameters: vec![false, false, false, false, false, false, false, true, false],
            results: vec![], budget: 4096, guarded: false, room: 64 };
        let narrow = [(5, 2), (6, 1)];
        for guarded in [false, true] {
            code.guarded = guarded;
            for results in 3..=RESULT_REGISTERS.len() {
                code.results = vec![false; results];
                for count in [0, 1, 12, 13, 512] {
                    let arrays = StackArrays(vec![(8, count)]);
                    let prefix = sysv_prefix(&code, &arrays, &narrow).unwrap();
                    assert_eq!(prefix.frame, SysvFrame::ArrayWide { args: 7, results, budget: 4096 });
                    assert_eq!(prefix.widths, [1]);
                    assert_eq!(shim_stack_with(&code, &arrays, &narrow), 64 + arrays.carve());
                    let off = (arrays.carve() + 24) as i32;
                    let mut reload = if off <= 120 { vec![0x4c, 0x8b, 0x4c, 0x24, off as u8] } else {
                        let mut long = vec![0x4c, 0x8b, 0x8c, 0x24];
                        long.extend(off.to_le_bytes());
                        long
                    };
                    reload.extend([0x45, 0x0f, 0xb7, 0xc9]);
                    assert!(prefix.bytes.windows(reload.len()).any(|w| w == reload));
                    let mut tail = vec![0x48, 0x8b, 0x5c, 0x24, 0];
                    adjust_rsp(&mut tail, off);
                    tail.push(0xc3);
                    assert!(prefix.bytes.ends_with(&tail));
                }
            }
        }
        code.guarded = false;
        let arrays = StackArrays(vec![(8, 1)]);
        code.results = vec![false; 10];
        assert!(sysv_prefix(&code, &arrays, &narrow).is_none());
        code.results = vec![false, false, true];
        assert!(sysv_prefix(&code, &arrays, &narrow).is_none());
        code.results.push(false);
        assert!(sysv_prefix(&code, &arrays, &narrow).is_some());
        code.budget = 7;
        assert!(sysv_prefix(&code, &arrays, &narrow).is_none());
    }

    #[test]
    fn guarded_indirect_frames_align_copies_and_restore_before_stores() {
        let arrays = StackArrays::default();
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![],
            results: vec![false; 3], budget: 4096, guarded: true, room: 64 };
        for args in [0, 5, 6, 7, 8, 9, 18, 19, 20, 21, MAX_WORDS] {
            code.parameters = vec![false; args];
            let ns = if args >= 7 { &[(6, 1)][..] } else { &[] };
            let prefix = sysv_prefix(&code, &arrays, ns).unwrap();
            assert_eq!(prefix.frame, SysvFrame::Wide { args, results: 3, budget: Some(4096) });
            let reserve = 8 + 16 * args.saturating_sub(6).div_ceil(2);
            assert_eq!(shim_stack(&code, ns), (24 + reserve) as u64);
            let mut begin = vec![];
            adjust_rsp(&mut begin, -(reserve as i32));
            if args >= 7 { stack_mov(&mut begin, 0x8b, reserve + 32 + 8 * (args - 7)); }
            let mut end = vec![];
            adjust_rsp(&mut end, reserve as i32);
            end.extend([0x48, 0x8b, 0x6c, 0x24, 0, 0x48, 0x83, 0xc4, 8, 0x48, 0x8b, 0x7c, 0x24, 0]);
            for part in [begin, end] { assert!(prefix.bytes.windows(part.len()).any(|w| w == part), "{args}"); }
        }
        code.budget = 7;
        assert!(sysv_prefix(&code, &arrays, &[]).is_none());
    }

    #[test]
    fn all_private_result_registers_have_checked_stack_frames() {
        let mut code = Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: vec![false; 9],
            results: vec![], budget: 4096, guarded: false, room: 64 };
        let arrays = StackArrays::default();
        let narrow = [(5, 1), (7, 2)];
        for results in 5..=RESULT_REGISTERS.len() {
            code.results = vec![false; results];
            let prefix = sysv_prefix(&code, &arrays, &narrow).unwrap();
            assert_eq!(prefix.frame, SysvFrame::Wide { args: 9, results, budget: None });
            assert_eq!(prefix.widths, [8, 2, 8]);
            let back = 4 + 30 + 7 * (results - 1);
            let call = prefix.bytes.len() - back - 5;
            assert_eq!(&prefix.bytes[call..call+5], &[0xe8, back as u8, 0, 0, 0]);
            assert!(prefix.bytes.ends_with(&[0x48, 0x8b, 0x5c, 0x24, 0, 0x48, 0x83, 0xc4, 16, 0xc3]));
            assert_eq!(shim_stack(&code, &narrow), 48);
        }
        code.results.push(false);
        assert!(sysv_prefix(&code, &arrays, &narrow).is_none());
    }

    #[test]
    fn the_fallback_shim_implements_system_v_sret_for_borrowed_results() {
        // 5 results including a reference outside the checked view shape,
        // 7 input words (unguarded: saves only rbx + sret + ret = 24 B
        // below caller stack: word 6 pushed from [rsp + 32], word 5 loaded from
        // [rsp + 32] after push).
        let lowered = Lowered {
            bytes: vec![0xc3],
            program_len: 1,
            labels: vec![0],
            parameters: vec![false; 7],
            results: vec![false, false, false, false, true],
            budget: 4096,
            guarded: false,
            room: 64,
        };
        let text = assembly("f3", &lowered, &[], &[]);
        for line in [
            "\tpush rbx\n",
            "\tpush rdi\n",
            "\tpush qword ptr [rsp + 32]\n",
            "\tmov rdi, rsi\n",
            "\tmov rsi, rdx\n",
            "\tmov rdx, rcx\n",
            "\tmov rcx, r8\n",
            "\tmov r8, r9\n",
            "\tmov r9, qword ptr [rsp + 32]\n",
            "\tmov rbx, qword ptr [rsp + 8]\n",
            "\tmov qword ptr [rbx + 0], rax\n",
            "\tmov qword ptr [rbx + 8], rdx\n",
            "\tmov qword ptr [rbx + 16], rcx\n",
            "\tmov rax, rbx\n",
            "\tadd rsp, 16\n",
            "\tpop rbx\n",
        ] {
            assert!(text.contains(line), "missing {line:?}:\n{text}");
        }
        assert!(!text.contains("push rbp") && !text.contains("push r12"), "{text}");
        assert_eq!(shim_stack(&lowered, &[]), 8 * (1 + 1 + 1 + 1));
    }
}
