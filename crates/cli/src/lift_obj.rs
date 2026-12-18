//! `heather lift-obj <file.o> <symbol>`: read a function out of an ELF
//! object and write a Heather module that proves, by evaluation, that the
//! model's encoder lays a proposed program out as exactly its bytes
//! (docs/native/verified-drop-in-equivalence-design.md §3.1, stage D1;
//! docs/surveys/foreign-binaries-survey.md §3.1 (b) and §3.2).
//!
//! Everything here is untrusted. The ELF reader finds the symbol's bytes,
//! the decoder proposes an `x86_64_asm::Prog` for them, and the module
//! states `assemble(no_fills(), prog, Nil) = bytes` by `refl`: the kernel
//! runs the *encoder*, never `decode_step_form`, which is complete only on
//! the forms the emitter writes (it reads GCC's `lea` as a store). A wrong
//! proposal is a module the kernel refuses, never a wrong theorem.
//!
//! The decoder proposes only forms the model has, and checks its proposal
//! against its own mirror of the model's encoder (`encode`), so bytes the
//! model does not step are refused here with their offset rather than at
//! the `refl`: an unmodelled opcode (`push`, a word `movzx`, a RIP-relative
//! operand), a modelled operation in an encoding the model does not write
//! (`8b /r` for `mov r, r`), a relocation (bytes the linker fills), or a
//! jump that leaves the symbol. GCC -O2's leaf forms (`endbr64`, `lea`,
//! `cmovcc`, `test`, the zero-extending 32-bit forms, `movzx`/`movsx`
//! between registers) are modelled in the GNU assembler's encodings (stage
//! D2), and so are its byte scans' (stage D2b): `movzx`/`movsx` r32 and
//! `cmp` of a byte in memory (`asm_memory`, x86_64_memory_operand), the
//! 32-bit operations on R8D–R15D (`Alu32Rex`) and `.p2align`'s NOPs.
//!
//! A program that is one block of register instructions and a `ret` also
//! gets its contract, by `Site::returns_by` over `Site::moves_block`
//! (`<p>_returns`): entered anywhere with its bytes resident and a return
//! address on the stack, it returns there with every register the block's
//! register effect and memory untouched. That is rung 1 of the survey's
//! ladder (§4), with the register effect (`<p>_regs`) stated as the block's
//! own execution, which a caller reduces by `refl`.

use std::fmt::Write as _;
use std::process::ExitCode;

use crate::color;

const USAGE: &str = "usage: heather lift-obj <file.o> <symbol> [-o <output.hthr>] [--name <prefix>]";

pub fn run(args: &[String]) -> ExitCode {
    let fail = |msg: String| {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        ExitCode::from(1)
    };
    let mut positional = Vec::new();
    let mut output = None;
    let mut name = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "-o" | "--output" => match it.next() { Some(v) => output = Some(v.clone()), None => { eprintln!("{USAGE}"); return ExitCode::from(2) } },
            "--name" => match it.next() { Some(v) => name = Some(v.clone()), None => { eprintln!("{USAGE}"); return ExitCode::from(2) } },
            _ => positional.push(arg.clone()),
        }
    }
    let [path, symbol] = positional.as_slice() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let file = match std::fs::read(path) {
        Ok(f) => f,
        Err(e) => return fail(format!("{path}: {e}")),
    };
    let found = match read_symbol(&file, symbol) {
        Ok(s) => s,
        Err(e) => return fail(format!("{path}: {e}")),
    };
    let prefix = name.unwrap_or_else(|| sanitize(symbol));
    if let Some(r) = found.relocations.first() {
        return fail(format!("{path}: cannot lift `{symbol}`: a relocation (type {}, against `{}`) at byte offset {:#x} ({}): \
            those bytes are a placeholder the linker fills, and lift-obj reads only closed code",
            r.kind, r.target, r.offset, hex_bytes(&found.bytes[r.offset as usize..(r.offset as usize + 4).min(found.bytes.len())])));
    }
    let lifted = match lift(&found.bytes) {
        Ok(l) => l,
        Err(r) => return fail(format!("{path}: cannot lift `{symbol}`: {}", r.describe(&found.bytes))),
    };
    let object = std::path::Path::new(path).file_name().map_or_else(|| path.clone(), |n| n.to_string_lossy().into_owned());
    let text = module_text(&prefix, symbol, &object, &heather_cache::sha256::hex(&heather_cache::sha256::sha256(&file)), &found, &lifted);
    match output {
        Some(out) => {
            if let Err(e) = std::fs::write(&out, &text) {
                return fail(format!("{out}: {e}"));
            }
            println!("lifted `{symbol}`: {} bytes, {} items{}; wrote {out}", found.bytes.len(), lifted.items.len(),
                if returns_shape(&lifted).is_some() { ", with its `Site::Returns` contract" } else { "" });
            println!("check it with: heather check --deny-axioms {out}");
        }
        None => print!("{text}"),
    }
    ExitCode::SUCCESS
}

pub(crate) fn sanitize(symbol: &str) -> String {
    let mut s: String = symbol.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if !s.starts_with(|c: char| c.is_ascii_alphabetic()) {
        s.insert_str(0, "f_");
    }
    s
}

pub(crate) fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ")
}

// ---------------------------------------------------------------------------
// ELF64: the symbol's bytes and the relocations that land in them.

pub(crate) struct Symbol {
    pub(crate) bytes: Vec<u8>,
    pub(crate) section: String,
    pub(crate) offset: u64,
    pub(crate) relocations: Vec<Relocation>,
}

pub(crate) struct Relocation {
    /// From the symbol's first byte.
    pub(crate) offset: u64,
    pub(crate) kind: u32,
    pub(crate) target: String,
}

struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    addr: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
}

fn le(bytes: &[u8], at: usize, n: usize) -> Result<u64, String> {
    let slice = bytes.get(at..at + n).ok_or_else(|| format!("truncated ELF file (reading {n} bytes at {at:#x})"))?;
    Ok(slice.iter().rev().fold(0u64, |acc, &b| acc << 8 | b as u64))
}

fn c_str(bytes: &[u8], at: usize) -> Result<String, String> {
    let rest = bytes.get(at..).ok_or_else(|| format!("string table offset {at:#x} is past the file"))?;
    let end = rest.iter().position(|&b| b == 0).ok_or_else(|| "unterminated string in a string table".to_string())?;
    Ok(String::from_utf8_lossy(&rest[..end]).into_owned())
}

/// The section headers, and the index of the section name table.
fn parse_sections(file: &[u8]) -> Result<(Vec<Section>, usize), String> {
    if file.get(..4) != Some(b"\x7fELF".as_slice()) {
        return Err("not an ELF file".into());
    }
    if file[4] != 2 || file[5] != 1 {
        return Err("not a little-endian 64-bit ELF file".into());
    }
    let machine = le(file, 18, 2)?;
    if machine != 62 {
        return Err(format!("ELF machine {machine}, not x86-64 (62)"));
    }
    let shoff = le(file, 0x28, 8)? as usize;
    let shentsize = le(file, 0x3a, 2)? as usize;
    let shnum = le(file, 0x3c, 2)? as usize;
    let shstrndx = le(file, 0x3e, 2)? as usize;
    if shentsize < 64 {
        return Err(format!("section header entries of {shentsize} bytes"));
    }
    let mut sections = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let at = shoff + i * shentsize;
        sections.push(Section {
            name: le(file, at, 4)? as u32,
            kind: le(file, at + 4, 4)? as u32,
            flags: le(file, at + 8, 8)?,
            addr: le(file, at + 16, 8)?,
            offset: le(file, at + 24, 8)?,
            size: le(file, at + 32, 8)?,
            link: le(file, at + 40, 4)? as u32,
            info: le(file, at + 44, 4)? as u32,
        });
    }
    Ok((sections, shstrndx))
}

/// The functions an object defines (`STT_FUNC` symbols of `.symtab`, else
/// `.dynsym`, in an executable section, with a size), in address order and
/// each name once.
pub(crate) fn functions(file: &[u8]) -> Result<Vec<String>, String> {
    let (sections, _) = parse_sections(file)?;
    let mut table = sections.iter().find(|s| s.kind == 2);
    if table.is_none() {
        table = sections.iter().find(|s| s.kind == 11);
    }
    let table = table.ok_or("no symbol table (a stripped file?)")?;
    let strings = sections.get(table.link as usize).ok_or("a symbol table without its string table")?;
    let entries = file.get(table.offset as usize..(table.offset + table.size) as usize).ok_or("a symbol table past the end of the file")?;
    let mut out: Vec<(usize, u64, String)> = Vec::new();
    for k in 0..entries.len() / 24 {
        let at = k * 24;
        let info = entries[at + 4];
        let shndx = le(entries, at + 6, 2)? as usize;
        let value = le(entries, at + 8, 8)?;
        let size = le(entries, at + 16, 8)?;
        if info & 0xf != 2 || shndx == 0 || shndx >= 0xff00 || size == 0 {
            continue;
        }
        if sections.get(shndx).map_or(true, |s| s.flags & 4 == 0) {
            continue;
        }
        let name = c_str(file, strings.offset as usize + le(entries, at, 4)? as usize)?;
        if !name.is_empty() && !out.iter().any(|(_, _, n)| *n == name) {
            out.push((shndx, value, name));
        }
    }
    out.sort();
    Ok(out.into_iter().map(|(_, _, n)| n).collect())
}

pub(crate) fn read_symbol(file: &[u8], wanted: &str) -> Result<Symbol, String> {
    let (sections, shstrndx) = parse_sections(file)?;
    let names = sections.get(shstrndx).ok_or("no section name table")?;
    let section_name = |s: &Section| c_str(file, (names.offset + s.name as u64) as usize);
    let data = |s: &Section| -> Result<&[u8], String> {
        if s.kind == 8 {
            return Err("a section with no bytes in the file (NOBITS)".into());
        }
        file.get(s.offset as usize..(s.offset + s.size) as usize).ok_or_else(|| "a section past the end of the file".to_string())
    };
    // Symbol tables: `.symtab` (SHT_SYMTAB), else `.dynsym` (SHT_DYNSYM).
    let tables: Vec<usize> = sections.iter().enumerate().filter(|(_, s)| s.kind == 2).map(|(i, _)| i)
        .chain(sections.iter().enumerate().filter(|(_, s)| s.kind == 11).map(|(i, _)| i)).collect();
    if tables.is_empty() {
        return Err("no symbol table (a stripped file?)".into());
    }
    let mut seen_undefined = false;
    for &t in &tables {
        let table = &sections[t];
        let strings = sections.get(table.link as usize).ok_or("a symbol table without its string table")?;
        let entries = data(table)?;
        let symbol_name = |at: usize| -> Result<String, String> {
            let name = le(entries, at, 4)? as usize;
            c_str(file, strings.offset as usize + name)
        };
        for k in 0..entries.len() / 24 {
            let at = k * 24;
            if symbol_name(at)? != wanted {
                continue;
            }
            let shndx = le(entries, at + 6, 2)? as usize;
            let value = le(entries, at + 8, 8)?;
            let size = le(entries, at + 16, 8)?;
            if shndx == 0 {
                seen_undefined = true;
                continue;
            }
            if shndx >= 0xff00 {
                return Err(format!("`{wanted}` is not in a section (section index {shndx:#x})"));
            }
            let section = sections.get(shndx).ok_or_else(|| format!("`{wanted}` names section {shndx}, which does not exist"))?;
            let sname = section_name(section)?;
            if section.flags & 4 == 0 {
                return Err(format!("`{wanted}` is in `{sname}`, which is not executable: it is data, not code"));
            }
            if size == 0 {
                return Err(format!("`{wanted}` has size 0 in the symbol table, so its bytes are not known"));
            }
            let start = value.checked_sub(section.addr).ok_or_else(|| format!("`{wanted}` lies before its section"))?;
            let bytes = data(section)?.get(start as usize..(start + size) as usize)
                .ok_or_else(|| format!("`{wanted}` ({size} bytes at {start:#x}) runs past its section `{sname}`"))?.to_vec();
            let relocations = relocations_in(file, &sections, shstrndx, shndx, start, size)?;
            return Ok(Symbol { bytes, section: sname, offset: start, relocations });
        }
    }
    if seen_undefined {
        Err(format!("`{wanted}` is undefined here: the object only calls it"))
    } else {
        Err(format!("no symbol `{wanted}`"))
    }
}

/// The relocations of section `target` whose four or eight bytes start in
/// `[start, start + size)`, by offset from `start`.
fn relocations_in(file: &[u8], sections: &[Section], shstrndx: usize, target: usize, start: u64, size: u64) -> Result<Vec<Relocation>, String> {
    let mut out = Vec::new();
    for s in sections {
        // SHT_RELA (4) and SHT_REL (9) for this section.
        if (s.kind != 4 && s.kind != 9) || s.info as usize != target {
            continue;
        }
        let entry = if s.kind == 4 { 24 } else { 16 };
        let bytes = file.get(s.offset as usize..(s.offset + s.size) as usize).ok_or("a relocation section past the end of the file")?;
        let symtab = sections.get(s.link as usize);
        for k in 0..bytes.len() / entry {
            let at = k * entry;
            let offset = le(bytes, at, 8)?;
            let info = le(bytes, at + 8, 8)?;
            if offset < start || offset >= start + size {
                continue;
            }
            let index = (info >> 32) as usize;
            let target = match symtab {
                Some(table) => {
                    let strings = &sections[table.link as usize];
                    let entry = table.offset as usize + index * 24;
                    let name = le(file, entry, 4)? as usize;
                    let n = c_str(file, strings.offset as usize + name)?;
                    // A section symbol (STT_SECTION) is named by its section.
                    let section = (le(file, entry + 4, 1)? & 0xf == 3).then(|| le(file, entry + 6, 2).ok()).flatten()
                        .and_then(|i| sections.get(i as usize)).zip(sections.get(shstrndx))
                        .and_then(|(s, names)| c_str(file, (names.offset + s.name as u64) as usize).ok());
                    match (n.is_empty(), section) { (false, _) => n, (true, Some(sec)) => sec, (true, None) => format!("symbol #{index}") }
                }
                None => format!("symbol #{index}"),
            };
            out.push(Relocation { offset: offset - start, kind: info as u32, target });
        }
    }
    out.sort_by_key(|r| r.offset);
    Ok(out)
}

// ---------------------------------------------------------------------------
// The model's forms, mirrored: `x86_64.hthr`'s `Instruction` and
// `x86_64_asm.hthr`'s `Asm` items.

const GPR: [&str; 16] = ["Rax", "Rcx", "Rdx", "Rbx", "Rsp", "Rbp", "Rsi", "Rdi", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"];
const CC: [&str; 16] = ["O", "NO", "B", "AE", "E", "NE", "BE", "A", "S", "NS", "P", "NP", "L", "GE", "LE", "G"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RrOp { Mov, Add, Sub, And, Or, Xor, Cmp, Test }

impl RrOp {
    const ALL: [RrOp; 8] = [RrOp::Mov, RrOp::Add, RrOp::Sub, RrOp::And, RrOp::Or, RrOp::Xor, RrOp::Cmp, RrOp::Test];
    fn opcode(self) -> u8 {
        match self { RrOp::Mov => 0x89, RrOp::Add => 0x01, RrOp::Sub => 0x29, RrOp::And => 0x21, RrOp::Or => 0x09, RrOp::Xor => 0x31, RrOp::Cmp => 0x39, RrOp::Test => 0x85 }
    }
    fn name(self) -> &'static str {
        match self { RrOp::Mov => "MovRR", RrOp::Add => "AddRR", RrOp::Sub => "SubRR", RrOp::And => "AndRR", RrOp::Or => "OrRR", RrOp::Xor => "XorRR", RrOp::Cmp => "CmpRR", RrOp::Test => "TestRR" }
    }
    fn writes(self) -> bool { !matches!(self, RrOp::Cmp | RrOp::Test) }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shift { Shl, Shr, Sar }

impl Shift {
    /// The ModRM.reg digit (`ShiftOp::extension`).
    fn digit(self) -> u8 { match self { Shift::Shl => 4, Shift::Shr => 5, Shift::Sar => 7 } }
    fn of_digit(d: u8) -> Option<Shift> { match d { 4 => Some(Shift::Shl), 5 => Some(Shift::Shr), 7 => Some(Shift::Sar), _ => None } }
    fn name(self) -> &'static str { match self { Shift::Shl => "OpShl", Shift::Shr => "OpShr", Shift::Sar => "OpSar" } }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SetCc { Below, Less, Equal }

/// `LowByteGpr`: AL–BL (codes 0–3, no REX), BPL/SIL/DIL (codes 5–7 under an
/// empty REX), R8B–R15B (REX.B). Held as the full register's number.
const LOW_BYTE: [(u8, &str); 15] = [(0, "Al"), (1, "Cl"), (2, "Dl"), (3, "Bl"), (5, "Bpl"), (6, "Sil"), (7, "Dil"),
    (8, "R8b"), (9, "R9b"), (10, "R10b"), (11, "R11b"), (12, "R12b"), (13, "R13b"), (14, "R14b"), (15, "R15b")];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ins {
    Rr(RrOp, u8, u8),
    MovRI(u8, u64),
    Set(SetCc, u8),
    AddRI8(u8, u8),
    AddRI32(u8, u32),
    ShiftOne(Shift, u8),
    ShiftImm(Shift, u8, u8),
    Bswap32(u8),
    CmpRI8(u8, u8),
    CmpRI32(u8, u32),
    MovRI32(u8, u32),
    MovSelf32(u8),
    RorRI32(u8, u8),
    ImulRR(u8, u8),
    MulR(u8),
    DivR(u8),
    ShiftCl(Shift, u8),
    // The leaf-code forms (stage D2).
    Endbr64,
    Lea(u8, Addr),
    /// A condition code (`CC`), destination, source.
    Cmov(u8, u8, u8),
    /// A 32-bit operation between EAX–EDI, no REX: destination, source.
    Alu32(RrOp, u8, u8),
    MovRI32Low(u8, u32),
    TestRI32(u8, u32),
    Test32RI(u8, u32),
    /// A `LowByteGpr`, held as the full register's number.
    TestRI8(u8, u8),
    /// MOVZX/MOVSX under a REX (W when `wide`): kind, wide, destination, source.
    ExtendRex(Extend, bool, u8, u8),
    /// MOVZX/MOVSX between EAX–EDI, no REX.
    ExtendLow(Extend, u8, u8),
    Movsxd(u8, u8),
    // The forms of stage D2b.
    /// A 32-bit operation under a REX without W (R8D–R15D): destination, source.
    Alu32Rex(RrOp, u8, u8),
    /// A NOP of GNU `as`'s, by its length (1–11).
    Nop(u8),
    // The register forms of stage D2c, from the census (x86_64's `ImmOp`,
    // `Rot32Op`, `Unary32Op`, `Byte8Op` by their ModRM digits or opcodes).
    /// 83 /digit ib on a 32-bit register: ADD, OR, AND, SUB, XOR, CMP.
    Alu32RI8(u8, R32, u8),
    /// 81 /digit id; EAX without REX in the accumulator form (05, 0D, …).
    Alu32RI32(u8, R32, u32),
    /// C1 / D1 / D3 /digit: ROL, SHL, SHR, SAR, by an imm8, one, or CL.
    Shift32(u8, R32, Count),
    /// NOT / NEG r32 (F7 /2, /3): neg, register.
    Unary32(bool, R32),
    /// CMP (38) / TEST (84) of two byte registers: test, operands.
    Byte8RR(bool, R32Pair),
    /// CMP r8, imm8: 80 /7 ib, 3C ib for AL without REX.
    CmpR8I(R32, u8),
    /// IMUL r32, r/m32, imm32 (69 /r id): operands (reg the destination).
    Imul32RI(R32Pair, u32),
}

/// x86_64's `Reg32`: a register named without a REX (`R32Low`, 0–7, where a
/// byte operand's 4–7 are AH–BH) or under one without W (`R32Rex`, 0–15).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct R32 { rex: bool, r: u8 }

/// x86_64's `Regs32`: ModRM.rm and ModRM.reg, under one REX or none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct R32Pair { rex: bool, rm: u8, reg: u8 }

/// A 32-bit shift's count: an imm8, one, or CL.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Count { Imm(u8), One, Cl }

/// The `ImmOp` digits by name (2 and 3, ADC and SBB, are not modelled).
const IMM_OP: [&str; 8] = ["ImmAdd", "ImmOr", "?", "?", "ImmAnd", "ImmSub", "ImmXor", "ImmCmp"];
/// The `Rot32Op` digits (C1/D1/D3 /0, /4, /5, /7) by name.
fn rot_name(d: u8) -> &'static str { match d { 0 => "Rol32", 4 => "Shl32", 5 => "Shr32", _ => "Sar32" } }
/// `reg32_bytes`'s REX: the operand's, when it has one.
fn rex_of(r: R32) -> Vec<u8> { if r.rex { vec![rex_plain(r.r, 0)] } else { vec![] } }
/// `regs32_bytes`'s REX.
fn rexes_of(p: R32Pair) -> Vec<u8> { if p.rex { vec![rex_plain(p.rm, p.reg)] } else { vec![] } }

/// `LeaAddress`. An index of 4 (RSP) is no index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Addr {
    /// `[base + index*scale]`, base not RBP/R13; scale as its shift.
    SibPlain { base: u8, index: u8, scale: u8 },
    SibDisp8 { base: u8, index: u8, scale: u8, disp: u8 },
    SibDisp32 { base: u8, index: u8, scale: u8, disp: u32 },
    /// `[base + disp]`, base not RSP/R12.
    BaseDisp8 { base: u8, disp: u8 },
    BaseDisp32 { base: u8, disp: u32 },
}

/// `MemAddress`: `[base]` under mod 00 (not RSP/RBP/R12/R13), or a LEA's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MAddr { Base(u8), Lea(Addr) }

/// `MemoryForm`: MOVZX/MOVSX r32 from a byte (`sign`), CMP of a byte with a
/// `LowByteGpr` (held as the full register's number) or an imm8.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mem {
    Read { sign: bool, dst: u8, addr: MAddr },
    CmpReg { addr: MAddr, src: u8 },
    CmpImm { addr: MAddr, imm: u8 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Extend { ZeroByte, ZeroWord, SignByte, SignWord }

impl Extend {
    const ALL: [Extend; 4] = [Extend::ZeroByte, Extend::ZeroWord, Extend::SignByte, Extend::SignWord];
    fn opcode(self) -> u8 { match self { Extend::ZeroByte => 0xb6, Extend::ZeroWord => 0xb7, Extend::SignByte => 0xbe, Extend::SignWord => 0xbf } }
    fn of_opcode(o: u8) -> Option<Extend> { Extend::ALL.into_iter().find(|k| k.opcode() == o) }
    fn name(self) -> &'static str { match self { Extend::ZeroByte => "ZeroByte", Extend::ZeroWord => "ZeroWord", Extend::SignByte => "SignByte", Extend::SignWord => "SignWord" } }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Item {
    Ins(Ins),
    /// A byte memory operand (`asm_memory`, x86_64_stack_runs).
    Mem(Mem),
    Load { dst: u8, base: u8 },
    LoadByte { dst: u8, base: u8 },
    Store { base: u8, src: u8 },
    StoreByte { base: u8, src: u8 },
    Spill { src: u8, off: u8 },
    Reload { dst: u8, off: u8 },
    SpillFar { src: u8, off: u32 },
    ReloadFar { dst: u8, off: u32 },
    /// A JCC, JMP or CALL: its target as an offset into the symbol.
    Jcc { cc: u8, target: usize, short: bool },
    Jmp { target: usize, short: bool },
    Call { target: usize },
    Ret,
    Syscall,
}

fn rex_w(rm: u8, reg: u8) -> u8 { 0x48 | (reg >> 3) << 2 | rm >> 3 }
fn rex_plain(rm: u8, reg: u8) -> u8 { 0x40 | (reg >> 3) << 2 | rm >> 3 }
fn modrm(md: u8, reg: u8, rm: u8) -> u8 { md << 6 | (reg & 7) << 3 | (rm & 7) }
fn rr(opcode: u8, rm: u8, reg: u8) -> Vec<u8> { vec![rex_w(rm, reg), opcode, modrm(3, reg, rm)] }

/// `byte_load_bytes` / `word_load_bytes`: through a bare base, RSP and R12
/// by a SIB byte, RBP and R13 by a zero displacement.
fn load_bytes(prefix: &[u8], dst: u8, base: u8) -> Vec<u8> {
    let displaced = base & 7 == 5;
    let mut out = vec![rex_w(base, dst)];
    out.extend_from_slice(prefix);
    out.push(modrm(displaced as u8, dst, base));
    if base & 7 == 4 { out.push(0x24); }
    if displaced { out.push(0); }
    out
}

fn le_bytes(value: u64, n: usize) -> impl Iterator<Item = u8> { (0..n).map(move |i| (value >> (8 * i)) as u8) }

/// The bytes the model's encoder writes for an item (`asm_bytes`), a jump's
/// displacement taken from its target and its own offset `here`.
fn encode(item: Item, here: usize) -> Vec<u8> {
    let rel = |len: usize, target: usize| target as i64 - (here + len) as i64;
    match item {
        Item::Ins(ins) => encode_ins(ins),
        Item::Mem(m) => mem_bytes(m),
        Item::Load { dst, base } => load_bytes(&[0x8b], dst, base),
        Item::LoadByte { dst, base } => load_bytes(&[0x0f, 0xb6], dst, base),
        Item::Store { base, src } => vec![rex_w(base, src), 0x89, modrm(0, src, base)],
        Item::StoreByte { base, src } => vec![rex_plain(base, src), 0x88, modrm(0, src, base)],
        Item::Spill { src, off } => vec![rex_w(4, src), 0x89, modrm(1, src, 4), 0x24, off],
        Item::Reload { dst, off } => vec![rex_w(4, dst), 0x8b, modrm(1, dst, 4), 0x24, off],
        Item::SpillFar { src, off } => [rex_w(4, src), 0x89, modrm(2, src, 4), 0x24].into_iter().chain(le_bytes(off as u64, 4)).collect(),
        Item::ReloadFar { dst, off } => [rex_w(4, dst), 0x8b, modrm(2, dst, 4), 0x24].into_iter().chain(le_bytes(off as u64, 4)).collect(),
        Item::Jcc { cc, target, short: true } => vec![0x70 + cc, rel(2, target) as u8],
        Item::Jcc { cc, target, short: false } => [0x0f, 0x80 + cc].into_iter().chain(le_bytes(rel(6, target) as u64, 4)).collect(),
        Item::Jmp { target, short: true } => vec![0xeb, rel(2, target) as u8],
        Item::Jmp { target, short: false } => [0xe9].into_iter().chain(le_bytes(rel(5, target) as u64, 4)).collect(),
        Item::Call { target } => [0xe8].into_iter().chain(le_bytes(rel(5, target) as u64, 4)).collect(),
        Item::Ret => vec![0xc3],
        Item::Syscall => vec![0x0f, 0x05],
    }
}

fn encode_ins(ins: Ins) -> Vec<u8> {
    match ins {
        Ins::Rr(op, a, b) => rr(op.opcode(), a, b),
        Ins::MovRI(d, imm) => [rex_w(d, 0), 0xb8 + (d & 7)].into_iter().chain(le_bytes(imm, 8)).collect(),
        Ins::Set(cc, d) => {
            let opcode = match cc { SetCc::Below => 0x92, SetCc::Less => 0x9c, SetCc::Equal => 0x94 };
            let body = [0x0f, opcode, 0xc0 + (d & 7)];
            match d { 0..=3 => body.to_vec(), 5..=7 => [0x40].into_iter().chain(body).collect(), _ => [0x41].into_iter().chain(body).collect() }
        }
        Ins::AddRI8(d, imm) => vec![rex_w(d, 0), 0x83, modrm(3, 0, d), imm],
        Ins::AddRI32(d, imm) => [rex_w(d, 0), 0x81, modrm(3, 0, d)].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::ShiftOne(op, d) => rr(0xd1, d, op.digit()),
        Ins::ShiftImm(op, d, imm) => vec![rex_w(d, op.digit()), 0xc1, modrm(3, op.digit(), d), imm],
        Ins::Bswap32(d) => vec![rex_plain(d, 0), 0x0f, 0xc8 + (d & 7)],
        Ins::CmpRI8(l, imm) => vec![rex_w(l, 7), 0x83, modrm(3, 7, l), imm],
        Ins::CmpRI32(l, imm) => [rex_w(l, 7), 0x81, modrm(3, 7, l)].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::MovRI32(d, imm) => [rex_plain(d, 0), 0xb8 + (d & 7)].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::MovSelf32(d) => vec![rex_plain(d, d), 0x89, modrm(3, d, d)],
        Ins::RorRI32(d, imm) => vec![rex_plain(d, 1), 0xc1, modrm(3, 1, d), imm],
        Ins::ImulRR(d, s) => vec![rex_w(s, d), 0x0f, 0xaf, modrm(3, d, s)],
        Ins::MulR(s) => rr(0xf7, s, 4),
        Ins::DivR(s) => rr(0xf7, s, 6),
        Ins::ShiftCl(op, d) => rr(0xd3, d, op.digit()),
        Ins::Endbr64 => vec![0xf3, 0x0f, 0x1e, 0xfa],
        Ins::Lea(d, addr) => lea_bytes(d, addr),
        Ins::Cmov(cc, d, s) => vec![rex_w(s, d), 0x0f, 0x40 + cc, modrm(3, d, s)],
        Ins::Alu32(op, d, s) => vec![op.opcode(), modrm(3, s, d)],
        Ins::MovRI32Low(d, imm) => [0xb8 + d].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::TestRI32(0, imm) => [0x48, 0xa9].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::TestRI32(l, imm) => [rex_w(l, 0), 0xf7, modrm(3, 0, l)].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::Test32RI(0, imm) => [0xa9].into_iter().chain(le_bytes(imm as u64, 4)).collect(),
        Ins::Test32RI(l, imm) => {
            let rex = if l >= 8 { vec![rex_plain(l, 0)] } else { vec![] };
            rex.into_iter().chain([0xf7, modrm(3, 0, l)]).chain(le_bytes(imm as u64, 4)).collect()
        }
        Ins::TestRI8(0, imm) => vec![0xa8, imm],
        Ins::TestRI8(l, imm) => {
            let body = [0xf6, modrm(3, 0, l), imm];
            match l { 1..=3 => body.to_vec(), 5..=7 => [0x40].into_iter().chain(body).collect(), _ => [0x41].into_iter().chain(body).collect() }
        }
        Ins::ExtendRex(kind, wide, d, s) => vec![0x40 | (wide as u8) << 3 | (d >> 3) << 2 | s >> 3, 0x0f, kind.opcode(), modrm(3, d, s)],
        Ins::ExtendLow(kind, d, s) => vec![0x0f, kind.opcode(), modrm(3, d, s)],
        Ins::Movsxd(d, s) => vec![rex_w(s, d), 0x63, modrm(3, d, s)],
        // MOV r32, r32 to itself is MovSelf32 in 89 /r, so this form writes 8b /r.
        Ins::Alu32Rex(op, d, s) => vec![rex_plain(d, s), if op == RrOp::Mov && d == s { 0x8b } else { op.opcode() }, modrm(3, s, d)],
        Ins::Nop(n) => nop_bytes(n),
        Ins::Alu32RI8(op, d, v) => rex_of(d).into_iter().chain([0x83, modrm(3, op, d.r), v]).collect(),
        Ins::Alu32RI32(op, R32 { rex: false, r: 0 }, v) => [op << 3 | 5].into_iter().chain(le_bytes(v as u64, 4)).collect(),
        Ins::Alu32RI32(op, d, v) => rex_of(d).into_iter().chain([0x81, modrm(3, op, d.r)]).chain(le_bytes(v as u64, 4)).collect(),
        Ins::Shift32(op, d, count) => {
            let body = match count { Count::Imm(v) => vec![0xc1, modrm(3, op, d.r), v], Count::One => vec![0xd1, modrm(3, op, d.r)], Count::Cl => vec![0xd3, modrm(3, op, d.r)] };
            rex_of(d).into_iter().chain(body).collect()
        }
        Ins::Unary32(neg, d) => rex_of(d).into_iter().chain([0xf7, modrm(3, if neg { 3 } else { 2 }, d.r)]).collect(),
        Ins::Byte8RR(test, p) => rexes_of(p).into_iter().chain([if test { 0x84 } else { 0x38 }, modrm(3, p.reg, p.rm)]).collect(),
        Ins::CmpR8I(R32 { rex: false, r: 0 }, v) => vec![0x3c, v],
        Ins::CmpR8I(l, v) => rex_of(l).into_iter().chain([0x80, modrm(3, 7, l.r), v]).collect(),
        Ins::Imul32RI(p, v) => rexes_of(p).into_iter().chain([0x69, modrm(3, p.reg, p.rm)]).chain(le_bytes(v as u64, 4)).collect(),
    }
}

/// `nop_bytes`: the NOPs `.p2align` writes, 1 to 11 bytes.
fn nop_bytes(n: u8) -> Vec<u8> {
    let long = [0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0];
    match n {
        1 => vec![0x90],
        2 => vec![0x66, 0x90],
        3 => vec![0x0f, 0x1f, 0x00],
        4 => vec![0x0f, 0x1f, 0x40, 0x00],
        5 => vec![0x0f, 0x1f, 0x44, 0x00, 0x00],
        6 => vec![0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
        7 => vec![0x0f, 0x1f, 0x80, 0, 0, 0, 0],
        8 => long.to_vec(),
        9 => [0x66].into_iter().chain(long).collect(),
        10 => [0x66, 0x2e].into_iter().chain(long).collect(),
        _ => [0x66, 0x66, 0x2e].into_iter().chain(long).collect(),
    }
}

/// The REX.B and REX.X a memory address needs.
fn maddr_ext(addr: MAddr) -> (u8, u8) {
    match addr {
        MAddr::Base(b) => (b >> 3, 0),
        MAddr::Lea(Addr::SibPlain { base, index, .. } | Addr::SibDisp8 { base, index, .. } | Addr::SibDisp32 { base, index, .. }) => (base >> 3, index >> 3),
        MAddr::Lea(Addr::BaseDisp8 { base, .. } | Addr::BaseDisp32 { base, .. }) => (base >> 3, 0),
    }
}

/// `mem_operand`: the ModRM with `reg` in ModRM.reg, the SIB byte, the displacement.
fn mem_operand(reg: u8, addr: MAddr) -> Vec<u8> {
    let sib = |base: u8, index: u8, scale: u8| scale << 6 | (index & 7) << 3 | (base & 7);
    match addr {
        MAddr::Base(b) => vec![modrm(0, reg, b)],
        MAddr::Lea(Addr::SibPlain { base, index, scale }) => vec![modrm(0, reg, 4), sib(base, index, scale)],
        MAddr::Lea(Addr::SibDisp8 { base, index, scale, disp }) => vec![modrm(1, reg, 4), sib(base, index, scale), disp],
        MAddr::Lea(Addr::SibDisp32 { base, index, scale, disp }) =>
            [modrm(2, reg, 4), sib(base, index, scale)].into_iter().chain(le_bytes(disp as u64, 4)).collect(),
        MAddr::Lea(Addr::BaseDisp8 { base, disp }) => vec![modrm(1, reg, base), disp],
        MAddr::Lea(Addr::BaseDisp32 { base, disp }) => [modrm(2, reg, base)].into_iter().chain(le_bytes(disp as u64, 4)).collect(),
    }
}

/// `MemoryForm::bytes`: a REX without W exactly when a register needs one.
fn mem_bytes(m: Mem) -> Vec<u8> {
    let (addr, reg, needs, body): (MAddr, u8, bool, Vec<u8>) = match m {
        Mem::Read { sign, dst, addr } => (addr, dst, dst >= 8, vec![0x0f, if sign { 0xbe } else { 0xb6 }]),
        Mem::CmpReg { addr, src } => (addr, src, src >= 4, vec![0x38]),
        Mem::CmpImm { addr, .. } => (addr, 7, false, vec![0x80]),
    };
    let (b, x) = maddr_ext(addr);
    let mut out = if needs || b | x != 0 { vec![0x40 | (reg >> 3) << 2 | x << 1 | b] } else { vec![] };
    out.extend(body);
    out.extend(mem_operand(reg, addr));
    if let Mem::CmpImm { imm, .. } = m { out.push(imm); }
    out
}

/// `lea_bytes`: REX.W 8D, through a SIB byte or a base and displacement.
fn lea_bytes(d: u8, addr: Addr) -> Vec<u8> {
    let rex_bxr = |base: u8, index: u8| 0x48 | (d >> 3) << 2 | (index >> 3) << 1 | base >> 3;
    let sib = |base: u8, index: u8, scale: u8| scale << 6 | (index & 7) << 3 | (base & 7);
    match addr {
        Addr::SibPlain { base, index, scale } => vec![rex_bxr(base, index), 0x8d, modrm(0, d, 4), sib(base, index, scale)],
        Addr::SibDisp8 { base, index, scale, disp } => vec![rex_bxr(base, index), 0x8d, modrm(1, d, 4), sib(base, index, scale), disp],
        Addr::SibDisp32 { base, index, scale, disp } =>
            [rex_bxr(base, index), 0x8d, modrm(2, d, 4), sib(base, index, scale)].into_iter().chain(le_bytes(disp as u64, 4)).collect(),
        Addr::BaseDisp8 { base, disp } => vec![rex_w(base, d), 0x8d, modrm(1, d, base), disp],
        Addr::BaseDisp32 { base, disp } => [rex_w(base, d), 0x8d, modrm(2, d, base)].into_iter().chain(le_bytes(disp as u64, 4)).collect(),
    }
}

// ---------------------------------------------------------------------------
// Decoding: a proposal, checked against `encode`.

pub(crate) enum Refusal {
    /// No modelled form starts with the bytes at `offset`.
    Unmodelled { offset: usize },
    /// The bytes read as a modelled operation, in an encoding the model's
    /// encoder does not write.
    NotCanonical { offset: usize, len: usize, form: String, canonical: Vec<u8> },
    /// A jump or call whose target is outside the symbol or inside an
    /// instruction.
    Lands { offset: usize, target: usize, why: &'static str },
    Empty,
}

impl Refusal {
    pub(crate) fn describe(&self, bytes: &[u8]) -> String {
        let shown = |offset: usize, len: usize| hex_bytes(&bytes[offset..(offset + len).min(bytes.len())]);
        match self {
            Refusal::Unmodelled { offset } => {
                let what = guess_mnemonic(&bytes[*offset..]).map(|m| format!(" ({m})")).unwrap_or_default();
                format!("no modelled x86-64 form starts at byte offset {offset:#x}: bytes {}{what}. \
                    The model has no step for them (x86_64_stack.hthr), so nothing about this function can be proved until it does \
                    (docs/native/verified-drop-in-equivalence-design.md, stage D2)", shown(*offset, 8))
            }
            Refusal::NotCanonical { offset, len, form, canonical } => format!(
                "the bytes at byte offset {offset:#x} ({}) read as `{form}`, but the model's encoder writes that as {}: \
                 an encoding the model does not step", shown(*offset, *len), hex_bytes(canonical)),
            Refusal::Lands { offset, target, why } => {
                let at = if *target == usize::MAX { "before the symbol".to_string() } else { format!("at {target:#x}") };
                format!("the jump at byte offset {offset:#x} ({}) lands {at}, {why}", shown(*offset, 6))
            }
            Refusal::Empty => "the symbol has no bytes".into(),
        }
    }
}

/// A name for common bytes the model lacks, to say what the refusal means.
pub(crate) fn guess_mnemonic(b: &[u8]) -> Option<&'static str> {
    let (rex, rest) = match b.first() { Some(&x) if x & 0xf0 == 0x40 => (Some(x), &b[1..]), _ => (None, b) };
    let w = rex.map_or(false, |r| r & 8 != 0);
    Some(match (rest.first()?, rest.get(1)) {
        (0x8d, _) => "LEA of an address the model lacks (RIP-relative, or no base)",
        (0x0f, Some(0x40..=0x4f)) => "CMOVcc of a width or operand the model lacks",
        (0x0f, Some(0xb6 | 0xb7 | 0xbe | 0xbf)) | (0x63, _) => "MOVZX/MOVSX/MOVSXD of a word, of a RIP-relative byte, or into a 64-bit register",
        (0x0f, Some(0x1f)) | (0x90, _) => "a NOP in an encoding GNU `as` does not write",
        (0x38 | 0x80, _) => "a byte CMP of a memory operand the model lacks (RIP-relative, or AH–BH)",
        (0x3a | 0x84, _) => "a byte CMP/TEST with a memory operand the model lacks (3A /r, or 84 on memory)",
        (0x01 | 0x03 | 0x29 | 0x2b | 0x39 | 0x3b | 0x85, _) if w => "a 64-bit ALU operation on a memory operand",
        (0x0f, Some(0x90..=0x9f)) => "SETcc of a condition the model lacks",
        (0x50..=0x57, _) => "PUSH",
        (0x58..=0x5f, _) => "POP",
        (0x66, _) => "an operand-size prefix (a 16-bit or SSE form)",
        (0xf2 | 0xf3, _) => "a REP or SSE prefix",
        (0xc9, _) => "LEAVE",
        (0xcc, _) => "INT3",
        (0xff, _) => "an indirect jump or call, or INC/DEC/PUSH r/m",
        (0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 | 0x85 | 0x89 | 0x8b | 0x03 | 0x2b | 0x33 | 0x3b, _) if !w => "a 32-bit operation on a memory operand",
        (0x88, _) if rex.is_none() => "a byte store without REX (the model writes it with one)",
        (0x83 | 0x81 | 0xc1 | 0xd1 | 0xd3 | 0xf7, _) => "an immediate, shift or unary operation the model lacks at this operand or width",
        (0x89 | 0x8b | 0x88, _) => "a memory operand the model lacks (index, displacement or RIP-relative)",
        (0xe8, _) => "a CALL outside the symbol",
        _ => return None,
    })
}

/// The item at the start of `b` (`here` its offset in the symbol), checked
/// to be exactly the model's encoding.
fn decode(b: &[u8], here: usize) -> Result<Item, Refusal> {
    let item = propose(b, here).ok_or(Refusal::Unmodelled { offset: here })?;
    // A target before the symbol or past its end is a jump out of it (its
    // displacement read back from `usize::MAX` would not re-encode).
    if let Item::Jcc { target, .. } | Item::Jmp { target, .. } | Item::Call { target } = item {
        if target == usize::MAX || target >= here + b.len() {
            return Err(Refusal::Lands { offset: here, target, why: "outside the symbol (a tail call or a jump to another function)" });
        }
    }
    let canonical = encode(item, here);
    if b.get(..canonical.len()) != Some(canonical.as_slice()) {
        let len = canonical.len().min(b.len());
        return Err(Refusal::NotCanonical { offset: here, len, form: item_text(item), canonical });
    }
    Ok(item)
}

fn propose(b: &[u8], here: usize) -> Option<Item> {
    let (rex, rest) = match b.first()? { &x if x & 0xf0 == 0x40 => (Some(x), &b[1..]), _ => (None, b) };
    let w = rex.map_or(false, |r| r & 8 != 0);
    let rex_r = rex.map_or(0, |r| (r >> 2 & 1) << 3);
    let rex_b = rex.map_or(0, |r| (r & 1) << 3);
    let op = *rest.first()?;
    let m = rest.get(1).copied();
    let parts = |m: u8| (m >> 6, (m >> 3 & 7) | rex_r, (m & 7) | rex_b);
    // A target before the symbol is `usize::MAX`, which `lift` refuses as outside it.
    let rel8 = |at: usize| -> Option<usize> { let d = *b.get(at)? as i8 as i64; Some(usize::try_from(here as i64 + at as i64 + 1 + d).unwrap_or(usize::MAX)) };
    let rel32 = |at: usize| -> Option<usize> {
        let d = i32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?) as i64;
        Some(usize::try_from(here as i64 + at as i64 + 4 + d).unwrap_or(usize::MAX))
    };
    // Forms with no REX.
    if rex.is_none() {
        match op {
            0xc3 => return Some(Item::Ret),
            0x70..=0x7f => return Some(Item::Jcc { cc: op - 0x70, target: rel8(1)?, short: true }),
            0xeb => return Some(Item::Jmp { target: rel8(1)?, short: true }),
            0xe9 => return Some(Item::Jmp { target: rel32(1)?, short: false }),
            0xe8 => return Some(Item::Call { target: rel32(1)? }),
            0x0f => match m? {
                0x05 => return Some(Item::Syscall),
                c @ 0x80..=0x8f => return Some(Item::Jcc { cc: c - 0x80, target: rel32(2)?, short: false }),
                _ => {}
            },
            _ => {}
        }
    }
    // SETcc: no REX for AL–BL, an empty REX for BPL/SIL/DIL, REX.B for R8B up.
    if op == 0x0f {
        if let (Some(c @ (0x92 | 0x9c | 0x94)), Some(&mm)) = (m, rest.get(2)) {
            let (md, digit, rm) = (mm >> 6, mm >> 3 & 7, (mm & 7) | rex_b);
            // Without REX, codes 4–7 name AH–BH, which are not modelled.
            if md == 3 && digit == 0 && (rex.is_some() || rm < 4) && LOW_BYTE.iter().any(|&(r, _)| r == rm) {
                let cc = match c { 0x92 => SetCc::Below, 0x9c => SetCc::Less, _ => SetCc::Equal };
                return Some(Item::Ins(Ins::Set(cc, rm)));
            }
        }
    }
    // GNU `as`'s NOPs (stage D2b).
    if rex.is_none() {
        if let Some(n) = propose_nop(rest) { return Some(Item::Ins(Ins::Nop(n))); }
    }
    // The leaf forms with no REX (stage D2).
    if rex.is_none() {
        match op {
            0xf3 if rest.get(1..4) == Some(&[0x0f, 0x1e, 0xfa][..]) => return Some(Item::Ins(Ins::Endbr64)),
            o if RrOp::ALL.iter().any(|r| r.opcode() == o) && parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                return Some(Item::Ins(Ins::Alu32(*RrOp::ALL.iter().find(|r| r.opcode() == o)?, rm, reg)));
            }
            // `8b /r` and the like the other way round: proposed so the
            // encoder check names the encoding the model writes.
            0x8b | 0x03 | 0x2b | 0x23 | 0x0b | 0x33 | 0x3b if parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                let op = match op { 0x8b => RrOp::Mov, 0x03 => RrOp::Add, 0x2b => RrOp::Sub, 0x23 => RrOp::And, 0x0b => RrOp::Or, 0x33 => RrOp::Xor, _ => RrOp::Cmp };
                return Some(Item::Ins(Ins::Alu32(op, reg, rm)));
            }
            0xb8..=0xbf => return Some(Item::Ins(Ins::MovRI32Low(op & 7, u32::from_le_bytes(rest.get(1..5)?.try_into().ok()?)))),
            0xa9 => return Some(Item::Ins(Ins::Test32RI(0, u32::from_le_bytes(rest.get(1..5)?.try_into().ok()?)))),
            0xa8 => return Some(Item::Ins(Ins::TestRI8(0, *rest.get(1)?))),
            0xf7 if parts(m?).0 == 3 && parts(m?).1 == 0 => return Some(Item::Ins(Ins::Test32RI(parts(m?).2, u32::from_le_bytes(rest.get(2..6)?.try_into().ok()?)))),
            // Without REX, codes 4–7 name AH–BH, which are not modelled.
            0xf6 if parts(m?).0 == 3 && parts(m?).1 == 0 && parts(m?).2 < 4 => return Some(Item::Ins(Ins::TestRI8(parts(m?).2, *rest.get(2)?))),
            0x0f => if let (Some(kind), Some(&mm)) = (m.and_then(Extend::of_opcode), rest.get(2)) {
                let (md, reg, rm) = parts(mm);
                if md == 3 { return Some(Item::Ins(Ins::ExtendLow(kind, reg, rm))); }
            },
            _ => {}
        }
    }
    // MOVZX/MOVSX between registers under a REX.
    if let (Some(_), 0x0f, Some(kind), Some(&mm)) = (rex, op, m.and_then(Extend::of_opcode), rest.get(2)) {
        let (md, reg, rm) = parts(mm);
        if md == 3 { return Some(Item::Ins(Ins::ExtendRex(kind, w, reg, rm))); }
    }
    // Byte memory operands, with or without a REX but never REX.W (stage
    // D2b). Without REX, ModRM.reg codes 4–7 of a CMP name AH–BH.
    if !w {
        let rex_x = rex.map_or(0, |r| (r >> 1 & 1) << 3);
        let at = if op == 0x0f { 2 } else { 1 };
        let read = op == 0x0f && matches!(m, Some(0xb6 | 0xbe));
        if read || op == 0x38 || op == 0x80 {
            if let Some((addr, reg, len)) = mem_address(rest, at, rex_r, rex_x, rex_b) {
                match op {
                    0x0f => return Some(Item::Mem(Mem::Read { sign: m == Some(0xbe), dst: reg, addr })),
                    0x38 if (rex.is_some() || reg < 4) && LOW_BYTE.iter().any(|&(r, _)| r == reg) => return Some(Item::Mem(Mem::CmpReg { addr, src: reg })),
                    0x80 if reg == 7 => return Some(Item::Mem(Mem::CmpImm { addr, imm: *rest.get(at + len)? })),
                    _ => return None,
                }
            }
        }
    }
    if let Some(item) = propose_d2c(rex, rest, w, rex_r, rex_b) { return Some(item); }
    rex?;
    if w {
        match op {
            0x8d => {
                let (md, reg, rm) = parts(m?);
                let rex_x = rex.map_or(0, |r| (r >> 1 & 1) << 3);
                let disp32 = |at: usize| -> Option<u32> { Some(u32::from_le_bytes(rest.get(at..at + 4)?.try_into().ok()?)) };
                let addr = if rm & 7 == 4 {
                    let s = *rest.get(2)?;
                    let (scale, index, base) = (s >> 6, (s >> 3 & 7) | rex_x, (s & 7) | rex_b);
                    match md {
                        0 if base & 7 != 5 => Addr::SibPlain { base, index, scale },
                        1 => Addr::SibDisp8 { base, index, scale, disp: *rest.get(3)? },
                        2 => Addr::SibDisp32 { base, index, scale, disp: disp32(3)? },
                        _ => return None,
                    }
                } else {
                    match md {
                        1 => Addr::BaseDisp8 { base: rm, disp: *rest.get(2)? },
                        2 => Addr::BaseDisp32 { base: rm, disp: disp32(2)? },
                        _ => return None,
                    }
                };
                return Some(Item::Ins(Ins::Lea(reg, addr)));
            }
            0x63 if parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                return Some(Item::Ins(Ins::Movsxd(reg, rm)));
            }
            0xa9 => return Some(Item::Ins(Ins::TestRI32(0, u32::from_le_bytes(rest.get(1..5)?.try_into().ok()?)))),
            0x0f if matches!(m?, 0x40..=0x4f) => {
                let (md, reg, rm) = parts(*rest.get(2)?);
                if md != 3 { return None; }
                return Some(Item::Ins(Ins::Cmov(m? - 0x40, reg, rm)));
            }
            o if RrOp::ALL.iter().any(|r| r.opcode() == o) && parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                return Some(Item::Ins(Ins::Rr(*RrOp::ALL.iter().find(|r| r.opcode() == o)?, rm, reg)));
            }
            // The register forms with the operands the other way round
            // (`8b /r` for MOV, `03 /r` for ADD, …): proposed as the
            // operation, so the encoder check names the encoding the model
            // writes instead.
            0x8b | 0x03 | 0x2b | 0x23 | 0x0b | 0x33 | 0x3b if parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                let op = match op { 0x8b => RrOp::Mov, 0x03 => RrOp::Add, 0x2b => RrOp::Sub, 0x23 => RrOp::And, 0x0b => RrOp::Or, 0x33 => RrOp::Xor, _ => RrOp::Cmp };
                return Some(Item::Ins(Ins::Rr(op, reg, rm)));
            }
            0xb8..=0xbf => {
                let imm = u64::from_le_bytes(rest.get(1..9)?.try_into().ok()?);
                return Some(Item::Ins(Ins::MovRI((op & 7) | rex_b, imm)));
            }
            0x83 | 0x81 => {
                let (md, reg, rm) = parts(m?);
                if md != 3 || rex_r != 0 { return None; }
                return match (op, reg) {
                    (0x83, 0) => Some(Item::Ins(Ins::AddRI8(rm, *rest.get(2)?))),
                    (0x83, 7) => Some(Item::Ins(Ins::CmpRI8(rm, *rest.get(2)?))),
                    (0x81, 0) => Some(Item::Ins(Ins::AddRI32(rm, u32::from_le_bytes(rest.get(2..6)?.try_into().ok()?)))),
                    (0x81, 7) => Some(Item::Ins(Ins::CmpRI32(rm, u32::from_le_bytes(rest.get(2..6)?.try_into().ok()?)))),
                    _ => None,
                };
            }
            0xd1 | 0xc1 | 0xd3 => {
                let (md, reg, rm) = parts(m?);
                let shift = Shift::of_digit(reg)?;
                if md != 3 { return None; }
                return Some(Item::Ins(match op { 0xd1 => Ins::ShiftOne(shift, rm), 0xd3 => Ins::ShiftCl(shift, rm), _ => Ins::ShiftImm(shift, rm, *rest.get(2)?) }));
            }
            0xf7 => {
                let (md, reg, rm) = parts(m?);
                if md != 3 { return None; }
                return match reg {
                    0 if rex_r == 0 => Some(Item::Ins(Ins::TestRI32(rm, u32::from_le_bytes(rest.get(2..6)?.try_into().ok()?)))),
                    4 => Some(Item::Ins(Ins::MulR(rm))),
                    6 => Some(Item::Ins(Ins::DivR(rm))),
                    _ => None,
                };
            }
            0x0f if m? == 0xaf => {
                let (md, reg, rm) = parts(*rest.get(2)?);
                if md != 3 { return None; }
                return Some(Item::Ins(Ins::ImulRR(reg, rm)));
            }
            0x89 | 0x8b | 0x0f => {
                let load_byte = op == 0x0f;
                if load_byte && m? != 0xb6 { return None; }
                let mm = if load_byte { *rest.get(2)? } else { m? };
                let (md, reg, rm) = parts(mm);
                let sib = rest.get(if load_byte { 3 } else { 2 }).copied();
                return match (md, rm & 7) {
                    // [rsp + disp8] and [rsp + disp32]: the stack forms.
                    (1, 4) if rm == 4 && sib == Some(0x24) && !load_byte => {
                        let off = *rest.get(3)?;
                        Some(if op == 0x89 { Item::Spill { src: reg, off } } else { Item::Reload { dst: reg, off } })
                    }
                    (2, 4) if rm == 4 && sib == Some(0x24) && !load_byte => {
                        let off = u32::from_le_bytes(rest.get(3..7)?.try_into().ok()?);
                        Some(if op == 0x89 { Item::SpillFar { src: reg, off } } else { Item::ReloadFar { dst: reg, off } })
                    }
                    // Through a bare base: RSP and R12 by SIB 0x24, RBP and R13 by a zero byte.
                    (0, 4) if op != 0x89 && sib == Some(0x24) => Some(load_item(load_byte, reg, rm)),
                    (1, 5) if op != 0x89 && sib == Some(0) => Some(load_item(load_byte, reg, rm)),
                    (0, r) if r != 4 && r != 5 => Some(if op == 0x89 { Item::Store { base: rm, src: reg } } else { load_item(load_byte, reg, rm) }),
                    _ => None,
                };
            }
            _ => None,
        }
    } else {
        match op {
            0x89 => {
                let (md, reg, rm) = parts(m?);
                match md {
                    3 if reg == rm => Some(Item::Ins(Ins::MovSelf32(rm))),
                    3 => Some(Item::Ins(Ins::Alu32Rex(RrOp::Mov, rm, reg))),
                    _ => None,
                }
            }
            o if RrOp::ALL.iter().any(|r| r.opcode() == o) && parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                Some(Item::Ins(Ins::Alu32Rex(*RrOp::ALL.iter().find(|r| r.opcode() == o)?, rm, reg)))
            }
            // `8b /r` writes MOV r32, r32 to itself (89 /r is MovSelf32);
            // the rest the other way round are proposed so the encoder check
            // names the encoding the model writes.
            0x8b | 0x03 | 0x2b | 0x23 | 0x0b | 0x33 | 0x3b if parts(m?).0 == 3 => {
                let (_, reg, rm) = parts(m?);
                let op = match op { 0x8b => RrOp::Mov, 0x03 => RrOp::Add, 0x2b => RrOp::Sub, 0x23 => RrOp::And, 0x0b => RrOp::Or, 0x33 => RrOp::Xor, _ => RrOp::Cmp };
                Some(Item::Ins(Ins::Alu32Rex(op, reg, rm)))
            }
            0x88 => {
                let (md, reg, rm) = parts(m?);
                if md == 0 && rm & 7 != 4 && rm & 7 != 5 { Some(Item::StoreByte { base: rm, src: reg }) } else { None }
            }
            0xb8..=0xbf => Some(Item::Ins(Ins::MovRI32((op & 7) | rex_b, u32::from_le_bytes(rest.get(1..5)?.try_into().ok()?)))),
            0x0f => match m? {
                c @ 0xc8..=0xcf => Some(Item::Ins(Ins::Bswap32((c & 7) | rex_b))),
                _ => None,
            },
            0xc1 => {
                let (md, reg, rm) = parts(m?);
                if md == 3 && reg == 1 { Some(Item::Ins(Ins::RorRI32(rm, *rest.get(2)?))) } else { None }
            }
            0xf7 => {
                let (md, reg, rm) = parts(m?);
                if md == 3 && reg == 0 { Some(Item::Ins(Ins::Test32RI(rm, u32::from_le_bytes(rest.get(2..6)?.try_into().ok()?)))) } else { None }
            }
            0xf6 => {
                let (md, reg, rm) = parts(m?);
                if md == 3 && reg == 0 && LOW_BYTE.iter().any(|&(r, _)| r == rm) { Some(Item::Ins(Ins::TestRI8(rm, *rest.get(2)?))) } else { None }
            }
            _ => None,
        }
    }
}

/// The register forms of stage D2c (x86_64's `propose_d2c_plain` and
/// `propose_d2c_rex`): 32-bit immediates, shifts and rotates, NOT/NEG, byte
/// CMP/TEST and IMUL by an immediate, without REX or under one without W.
/// What they leave out (ADC/SBB, LEA and CMOVcc of 32 bits, REX.W 83's
/// other digits) stays gray.
fn propose_d2c(rex: Option<u8>, rest: &[u8], w: bool, rex_r: u8, rex_b: u8) -> Option<Item> {
    if w { return None; }
    let op = *rest.first()?;
    let m = rest.get(1).copied();
    let imm32 = |at: usize| -> Option<u32> { Some(u32::from_le_bytes(rest.get(at..at + 4)?.try_into().ok()?)) };
    let ins = |i: Ins| Some(Item::Ins(i));
    let has_rex = rex.is_some();
    match op {
        0x05 | 0x0d | 0x25 | 0x2d | 0x35 | 0x3d if !has_rex => ins(Ins::Alu32RI32(op >> 3, R32 { rex: false, r: 0 }, imm32(1)?)),
        0x3c if !has_rex => ins(Ins::CmpR8I(R32 { rex: false, r: 0 }, *rest.get(1)?)),
        0x83 | 0x81 | 0xc1 | 0xd1 | 0xd3 | 0xf7 | 0x80 => {
            let m = m?;
            if m >> 6 != 3 { return None; }
            let digit = m >> 3 & 7;
            let d = R32 { rex: has_rex, r: (m & 7) | rex_b };
            match op {
                0x83 if !matches!(digit, 2 | 3) => ins(Ins::Alu32RI8(digit, d, *rest.get(2)?)),
                0x81 if !matches!(digit, 2 | 3) => ins(Ins::Alu32RI32(digit, d, imm32(2)?)),
                0xc1 if matches!(digit, 0 | 4 | 5 | 7) => ins(Ins::Shift32(digit, d, Count::Imm(*rest.get(2)?))),
                0xd1 if matches!(digit, 0 | 4 | 5 | 7) => ins(Ins::Shift32(digit, d, Count::One)),
                0xd3 if matches!(digit, 0 | 4 | 5 | 7) => ins(Ins::Shift32(digit, d, Count::Cl)),
                0xf7 if digit == 2 || digit == 3 => ins(Ins::Unary32(digit == 3, d)),
                0x80 if digit == 7 => ins(Ins::CmpR8I(d, *rest.get(2)?)),
                _ => None,
            }
        }
        0x38 | 0x84 | 0x69 => {
            let m = m?;
            if m >> 6 != 3 { return None; }
            let p = R32Pair { rex: has_rex, rm: (m & 7) | rex_b, reg: (m >> 3 & 7) | rex_r };
            if op == 0x69 { ins(Ins::Imul32RI(p, imm32(2)?)) } else { ins(Ins::Byte8RR(op == 0x84, p)) }
        }
        _ => None,
    }
}

/// GNU `as`'s NOPs, by length: `nop_bytes` read back.
fn propose_nop(b: &[u8]) -> Option<u8> {
    let modrm_len = |m: u8| match m { 0x00 => Some(3), 0x40 => Some(4), 0x44 => Some(5), 0x80 => Some(7), 0x84 => Some(8), _ => None };
    match b {
        [0x90, ..] => Some(1),
        [0x66, 0x90, ..] => Some(2),
        [0x0f, 0x1f, m, ..] => modrm_len(*m),
        [0x66, 0x0f, 0x1f, m, ..] => Some(if *m == 0x44 { 6 } else { 9 }),
        [0x66, 0x2e, 0x0f, 0x1f, ..] => Some(10),
        [0x66, 0x66, 0x2e, 0x0f, 0x1f, ..] => Some(11),
        _ => None,
    }
}

/// The memory address of a ModRM at `rest[at]`: the address, ModRM.reg, and
/// the bytes the ModRM, SIB and displacement take. RIP-relative and
/// base-less addresses, and register operands, are none.
fn mem_address(rest: &[u8], at: usize, rex_r: u8, rex_x: u8, rex_b: u8) -> Option<(MAddr, u8, usize)> {
    let mm = *rest.get(at)?;
    let (md, reg, rm) = (mm >> 6, (mm >> 3 & 7) | rex_r, (mm & 7) | rex_b);
    let disp32 = |i: usize| -> Option<u32> { Some(u32::from_le_bytes(rest.get(i..i + 4)?.try_into().ok()?)) };
    if md == 3 { return None; }
    if rm & 7 == 4 {
        let s = *rest.get(at + 1)?;
        let (scale, index, base) = (s >> 6, (s >> 3 & 7) | rex_x, (s & 7) | rex_b);
        return Some(match md {
            0 if base & 7 != 5 => (MAddr::Lea(Addr::SibPlain { base, index, scale }), reg, 2),
            1 => (MAddr::Lea(Addr::SibDisp8 { base, index, scale, disp: *rest.get(at + 2)? }), reg, 3),
            2 => (MAddr::Lea(Addr::SibDisp32 { base, index, scale, disp: disp32(at + 2)? }), reg, 6),
            _ => return None,
        });
    }
    Some(match md {
        0 if rm & 7 != 5 => (MAddr::Base(rm), reg, 1),
        1 => (MAddr::Lea(Addr::BaseDisp8 { base: rm, disp: *rest.get(at + 1)? }), reg, 2),
        2 => (MAddr::Lea(Addr::BaseDisp32 { base: rm, disp: disp32(at + 1)? }), reg, 5),
        _ => return None,
    })
}

fn load_item(byte: bool, dst: u8, base: u8) -> Item {
    if byte { Item::LoadByte { dst, base } } else { Item::Load { dst, base } }
}

// ---------------------------------------------------------------------------
// The program.

pub(crate) struct Lifted {
    /// Each item with its offset.
    items: Vec<(usize, Item)>,
}

impl Lifted {
    pub(crate) fn len(&self) -> usize { self.items.len() }

    /// lift-obj writes its register-effect `Site::Returns` for this program.
    pub(crate) fn has_effect_contract(&self) -> bool { returns_shape(self).is_some() }

    /// What the lifted code does beyond register arithmetic, for a reader
    /// deciding what a proof about it would have to cover.
    pub(crate) fn features(&self) -> Vec<&'static str> {
        let mut out = Vec::new();
        let mut note = |f: &'static str| if !out.contains(&f) { out.push(f) };
        for &(_, item) in &self.items {
            match item {
                Item::Mem(_) | Item::Load { .. } | Item::LoadByte { .. } => note("reads memory"),
                Item::Store { .. } | Item::StoreByte { .. } => note("writes memory"),
                Item::Spill { .. } | Item::Reload { .. } | Item::SpillFar { .. } | Item::ReloadFar { .. } => note("uses RSP-relative stack slots"),
                Item::Jcc { .. } | Item::Jmp { .. } => note("branches"),
                Item::Call { .. } => note("calls inside the symbol"),
                Item::Syscall => note("makes a system call"),
                Item::Ins(Ins::DivR(_)) => note("divides (faults on zero)"),
                _ => {}
            }
        }
        out
    }
}

pub(crate) fn lift(bytes: &[u8]) -> Result<Lifted, Refusal> {
    if bytes.is_empty() {
        return Err(Refusal::Empty);
    }
    let mut items = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let item = decode(&bytes[at..], at)?;
        let len = encode(item, at).len();
        items.push((at, item));
        at += len;
    }
    let starts: std::collections::BTreeSet<usize> = items.iter().map(|&(o, _)| o).collect();
    for &(offset, item) in &items {
        if let Item::Jcc { target, .. } | Item::Jmp { target, .. } | Item::Call { target } = item {
            if target >= bytes.len() {
                return Err(Refusal::Lands { offset, target, why: "outside the symbol (a tail call or a jump to another function)" });
            }
            if !starts.contains(&target) {
                return Err(Refusal::Lands { offset, target, why: "inside an instruction" });
            }
        }
    }
    Ok(Lifted { items })
}

fn targets(lifted: &Lifted) -> Vec<usize> {
    let mut out: Vec<usize> = lifted.items.iter().filter_map(|&(_, item)| match item {
        Item::Jcc { target, .. } | Item::Jmp { target, .. } | Item::Call { target } => Some(target),
        _ => None,
    }).collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// The program's items as `Asm` items: runs of instructions joined into
/// blocks (cut where a jump lands), each with its name (0 for none, else
/// its position among the targets, from 1).
enum Piece {
    Block { offset: usize, ins: Vec<Ins> },
    Item { offset: usize, item: Item },
}

fn pieces(lifted: &Lifted) -> Vec<Piece> {
    let landed = targets(lifted);
    let mut out: Vec<Piece> = Vec::new();
    for &(offset, item) in &lifted.items {
        match item {
            Item::Ins(ins) => match out.last_mut() {
                Some(Piece::Block { ins: run, .. }) if landed.binary_search(&offset).is_err() => run.push(ins),
                _ => out.push(Piece::Block { offset, ins: vec![ins] }),
            },
            _ => out.push(Piece::Item { offset, item }),
        }
    }
    out
}

/// A one-block program closed by `ret`, with no division and no write to
/// RSP: the instructions, for `<p>_returns`.
fn returns_shape(lifted: &Lifted) -> Option<Vec<Ins>> {
    let ps = pieces(lifted);
    match ps.as_slice() {
        [Piece::Block { ins, .. }, Piece::Item { item: Item::Ret, .. }] if ins.iter().all(|&i| !matches!(i, Ins::DivR(_)) && !writes(i).contains(&4)) => Some(ins.clone()),
        _ => None,
    }
}

/// The registers an instruction writes.
fn writes(ins: Ins) -> Vec<u8> {
    match ins {
        Ins::Rr(op, a, _) => if op.writes() { vec![a] } else { vec![] },
        Ins::CmpRI8(..) | Ins::CmpRI32(..) | Ins::Endbr64 | Ins::TestRI32(..) | Ins::Test32RI(..) | Ins::TestRI8(..) => vec![],
        Ins::Alu32(op, d, _) | Ins::Alu32Rex(op, d, _) => if op.writes() { vec![d] } else { vec![] },
        Ins::Nop(_) | Ins::Byte8RR(..) | Ins::CmpR8I(..) => vec![],
        Ins::Alu32RI8(op, d, _) | Ins::Alu32RI32(op, d, _) => if op == 7 { vec![] } else { vec![d.r] },
        Ins::Shift32(_, d, _) | Ins::Unary32(_, d) => vec![d.r],
        Ins::Imul32RI(p, _) => vec![p.reg],
        Ins::Lea(d, _) | Ins::Cmov(_, d, _) | Ins::MovRI32Low(d, _) | Ins::ExtendRex(_, _, d, _) | Ins::ExtendLow(_, d, _) | Ins::Movsxd(d, _) => vec![d],
        Ins::MulR(_) | Ins::DivR(_) => vec![0, 2],
        Ins::MovRI(d, _) | Ins::Set(_, d) | Ins::AddRI8(d, _) | Ins::AddRI32(d, _) | Ins::ShiftOne(_, d) | Ins::ShiftImm(_, d, _)
        | Ins::Bswap32(d) | Ins::MovRI32(d, _) | Ins::MovSelf32(d) | Ins::RorRI32(d, _) | Ins::ImulRR(d, _) | Ins::ShiftCl(_, d) => vec![d],
    }
}

// ---------------------------------------------------------------------------
// The module.

fn imm(value: u64) -> String { format!("BitVec::ofNat({value:#x})") }
fn gpr(r: u8) -> &'static str { GPR[r as usize] }

fn ins_text(ins: Ins) -> String {
    match ins {
        Ins::Rr(op, a, b) => format!("{}({}, {})", op.name(), gpr(a), gpr(b)),
        Ins::MovRI(d, v) => format!("MovRI({}, {})", gpr(d), imm(v)),
        Ins::Set(cc, d) => {
            let name = low_byte(d);
            format!("{}({name})", match cc { SetCc::Below => "SetBelow", SetCc::Less => "SetLess", SetCc::Equal => "SetEqual" })
        }
        Ins::AddRI8(d, v) => format!("AddRI8({}, {})", gpr(d), imm(v as u64)),
        Ins::AddRI32(d, v) => format!("AddRI32({}, {})", gpr(d), imm(v as u64)),
        Ins::ShiftOne(op, d) => format!("ShiftOne({}, {})", op.name(), gpr(d)),
        Ins::ShiftImm(op, d, v) => format!("ShiftImm({}, {}, {})", op.name(), gpr(d), imm(v as u64)),
        Ins::Bswap32(d) => format!("Bswap32({})", gpr(d)),
        Ins::CmpRI8(l, v) => format!("CmpRI8({}, {})", gpr(l), imm(v as u64)),
        Ins::CmpRI32(l, v) => format!("CmpRI32({}, {})", gpr(l), imm(v as u64)),
        Ins::MovRI32(d, v) => format!("MovRI32({}, {})", gpr(d), imm(v as u64)),
        Ins::MovSelf32(d) => format!("MovSelf32({})", gpr(d)),
        Ins::RorRI32(d, v) => format!("RorRI32({}, {})", gpr(d), imm(v as u64)),
        Ins::ImulRR(d, s) => format!("ImulRR({}, {})", gpr(d), gpr(s)),
        Ins::MulR(s) => format!("MulR({})", gpr(s)),
        Ins::DivR(s) => format!("DivR({})", gpr(s)),
        Ins::ShiftCl(op, d) => format!("ShiftCl({}, {})", op.name(), gpr(d)),
        Ins::Endbr64 => "Endbr64".into(),
        Ins::Lea(d, addr) => format!("Lea({}, {})", gpr(d), addr_text(addr)),
        Ins::Cmov(cc, d, s) => format!("Cmov({}, {}, {})", CC[cc as usize], gpr(d), gpr(s)),
        Ins::Alu32(op, d, s) => format!("Alu32Low({}, {}, {})", op32_name(op), GPR32[d as usize], GPR32[s as usize]),
        Ins::MovRI32Low(d, v) => format!("MovRI32Low({}, {})", GPR32[d as usize], imm(v as u64)),
        Ins::TestRI32(l, v) => format!("TestRI32({}, {})", gpr(l), imm(v as u64)),
        Ins::Test32RI(l, v) => format!("Test32RI({}, {})", gpr(l), imm(v as u64)),
        Ins::TestRI8(l, v) => format!("TestRI8({}, {})", low_byte(l), imm(v as u64)),
        Ins::ExtendRex(k, wide, d, s) => format!("ExtendRex({}, {}, {}, {})", k.name(), if wide { "True" } else { "False" }, gpr(d), gpr(s)),
        Ins::ExtendLow(k, d, s) => format!("ExtendLow({}, {}, {})", k.name(), GPR32[d as usize], GPR32[s as usize]),
        Ins::Movsxd(d, s) => format!("Movsxd({}, {})", gpr(d), gpr(s)),
        Ins::Alu32Rex(op, d, s) => format!("Alu32Rex({}, {}, {})", op32_name(op), gpr(d), gpr(s)),
        Ins::Nop(n) => format!("Nop(Nop{n})"),
        Ins::Alu32RI8(op, d, v) => format!("Alu32RI8({}, {}, {})", IMM_OP[op as usize], r32_text(d), imm(v as u64)),
        Ins::Alu32RI32(op, d, v) => format!("Alu32RI32({}, {}, {})", IMM_OP[op as usize], r32_text(d), imm(v as u64)),
        Ins::Shift32(op, d, count) => format!("Shift32({}, {}, {})", rot_name(op), r32_text(d), match count {
            Count::Imm(v) => format!("ByImm({})", imm(v as u64)), Count::One => "ByOne".into(), Count::Cl => "ByCl".into() }),
        Ins::Unary32(neg, d) => format!("Unary32({}, {})", if neg { "Neg32" } else { "Not32" }, r32_text(d)),
        Ins::Byte8RR(test, p) => format!("Byte8RR({}, {})", if test { "Test8" } else { "Cmp8" }, pair_text(p)),
        Ins::CmpR8I(l, v) => format!("CmpR8I({}, {})", r32_text(l), imm(v as u64)),
        Ins::Imul32RI(p, v) => format!("Imul32RI({}, {})", pair_text(p), imm(v as u64)),
    }
}

const GPR32: [&str; 8] = ["Eax", "Ecx", "Edx", "Ebx", "Esp", "Ebp", "Esi", "Edi"];

fn r32_text(r: R32) -> String { if r.rex { format!("R32Rex({})", gpr(r.r)) } else { format!("R32Low({})", GPR32[r.r as usize]) } }
fn pair_text(p: R32Pair) -> String {
    if p.rex { format!("R32RexPair({}, {})", gpr(p.rm), gpr(p.reg)) } else { format!("R32LowPair({}, {})", GPR32[p.rm as usize], GPR32[p.reg as usize]) }
}
const SCALE: [&str; 4] = ["Times1", "Times2", "Times4", "Times8"];

fn op32_name(op: RrOp) -> &'static str {
    match op { RrOp::Mov => "Mov32", RrOp::Add => "Add32", RrOp::Sub => "Sub32", RrOp::And => "And32", RrOp::Or => "Or32", RrOp::Xor => "Xor32", RrOp::Cmp => "Cmp32", RrOp::Test => "Test32" }
}

fn low_byte(r: u8) -> &'static str { LOW_BYTE.iter().find(|&&(x, _)| x == r).map_or("?", |&(_, n)| n) }

/// `SibBase` (`BRax`…) and `RmBase` (`MRax`…) name a register by its `Gpr` name.
fn addr_text(addr: Addr) -> String {
    match addr {
        Addr::SibPlain { base, index, scale } => format!("SibPlain(B{}, {}, {})", gpr(base), gpr(index), SCALE[scale as usize]),
        Addr::SibDisp8 { base, index, scale, disp } => format!("SibDisp8({}, {}, {}, {})", gpr(base), gpr(index), SCALE[scale as usize], imm(disp as u64)),
        Addr::SibDisp32 { base, index, scale, disp } => format!("SibDisp32({}, {}, {}, {})", gpr(base), gpr(index), SCALE[scale as usize], imm(disp as u64)),
        Addr::BaseDisp8 { base, disp } => format!("BaseDisp8(M{}, {})", gpr(base), imm(disp as u64)),
        Addr::BaseDisp32 { base, disp } => format!("BaseDisp32(M{}, {})", gpr(base), imm(disp as u64)),
    }
}

fn maddr_text(addr: MAddr) -> String {
    match addr { MAddr::Base(b) => format!("AtBase(P{})", gpr(b)), MAddr::Lea(a) => format!("AtLea({})", addr_text(a)) }
}

fn mem_text(m: Mem) -> String {
    match m {
        Mem::Read { sign, dst, addr } => format!("ByteRead({}, {}, {})", if sign { "True" } else { "False" }, gpr(dst), maddr_text(addr)),
        Mem::CmpReg { addr, src } => format!("CompareByteReg({}, {})", maddr_text(addr), low_byte(src)),
        Mem::CmpImm { addr, imm: v } => format!("CompareByteImm({}, {})", maddr_text(addr), imm(v as u64)),
    }
}

/// An item as Heather text, its targets by name.
fn item_text_named(item: Item, name: &dyn Fn(usize) -> usize) -> String {
    match item {
        Item::Ins(ins) => ins_text(ins),
        Item::Mem(m) => format!("asm_memory({})", mem_text(m)),
        Item::Load { dst, base } => format!("Load(WordLoad(destination := {}, base := {}))", gpr(dst), gpr(base)),
        Item::LoadByte { dst, base } => format!("LoadByte(ByteLoad(destination := {}, base := {}))", gpr(dst), gpr(base)),
        Item::Store { base, src } => format!("Store(WordStore(base := {}, source := {}))", gpr(base), gpr(src)),
        Item::StoreByte { base, src } => format!("StoreByte(ByteStore(base := {}, source := {}))", gpr(base), gpr(src)),
        Item::Spill { src, off } => format!("Spill(StackStore(source := {}, offset := {}))", gpr(src), imm(off as u64)),
        Item::Reload { dst, off } => format!("Reload(StackLoad(destination := {}, offset := {}))", gpr(dst), imm(off as u64)),
        Item::SpillFar { src, off } => format!("Asm::SpillFar(StackStoreFar(source := {}, offset := {}))", gpr(src), imm(off as u64)),
        Item::ReloadFar { dst, off } => format!("Asm::ReloadFar(StackLoadFar(destination := {}, offset := {}))", gpr(dst), imm(off as u64)),
        Item::Jcc { cc, target, short } => format!("{}({}, {})", if short { "JccShort" } else { "Jcc" }, CC[cc as usize], name(target)),
        Item::Jmp { target, short } => format!("{}({})", if short { "JmpShort" } else { "Jmp" }, name(target)),
        Item::Call { target } => format!("CallTo({})", name(target)),
        Item::Ret => "Ret".into(),
        Item::Syscall => "Syscall".into(),
    }
}

fn item_text(item: Item) -> String { item_text_named(item, &|t| t) }

fn bytes_text(bytes: &[u8]) -> String {
    let mut out = String::from("[");
    for (i, chunk) in bytes.chunks(8).enumerate() {
        if i > 0 { out.push_str(",\n    "); }
        out.push_str(&chunk.iter().map(|b| format!("BitVec::ofNat({b:#04x})")).collect::<Vec<_>>().join(", "));
    }
    out.push(']');
    out
}

pub(crate) fn module_text(p: &str, symbol: &str, object: &str, object_digest: &str, found: &Symbol, lifted: &Lifted) -> String {
    let digest = heather_cache::sha256::hex(&heather_cache::sha256::sha256(&found.bytes));
    let landed = targets(lifted);
    let name = |offset: usize| landed.binary_search(&offset).map_or(0, |i| i + 1);
    let returns = returns_shape(lifted);
    let mut t = String::new();
    let comment_symbol = comment_text(symbol);
    let comment_object = comment_text(object);
    let comment_object_digest = comment_text(object_digest);
    let comment_section = comment_text(&found.section);
    let comment_prefix = comment_text(p);
    let _ = writeln!(t, "// `{comment_symbol}`, lifted by `heather lift-obj` from an ELF object: an untrusted");
    let _ = writeln!(t, "// reading, checked through the model's encoder");
    let _ = writeln!(t, "// (docs/native/verified-drop-in-equivalence-design.md §3.1, stage D1).");
    let _ = writeln!(t, "//");
    let _ = writeln!(t, "// object: {comment_object}, sha256 {comment_object_digest}");
    let _ = writeln!(t, "// symbol: {comment_symbol}, {} bytes at {:#x} of `{comment_section}`, sha256 {digest}", found.bytes.len(), found.offset);
    let _ = writeln!(t, "//");
    let _ = writeln!(t, "// The disassembler that proposed `{comment_prefix}_prog` is untrusted. `{comment_prefix}_lifted` checks by");
    let _ = writeln!(t, "// evaluation that the encoder lays it out as exactly the symbol's bytes, so a");
    let _ = writeln!(t, "// theorem about a `Site` of `{comment_prefix}_prog` (whose residency is stated over");
    let _ = writeln!(t, "// `assemble`) is a theorem about those bytes in memory. The premise left is");
    let _ = writeln!(t, "// that these bytes are the ones that run (the digests above pin which).");
    let _ = writeln!(t, "//");
    for &(offset, item) in &lifted.items {
        let encoded = comment_text(&hex_bytes(&encode(item, offset)));
        let item = comment_text(&item_text_named(item, &name));
        let _ = writeln!(t, "//   {offset:#06x}  {encoded:<26} {item}");
    }
    let _ = writeln!(t, "import bitvec;\nimport list;\nimport logic;\nimport nat;\nimport option;\nimport x86_64;\nimport x86_64_block;");
    let _ = writeln!(t, "import x86_64_fetch;\nimport x86_64_data_read;\nimport x86_64_fetched_code;\nimport x86_64_store;\nimport x86_64_stack;");
    if lifted.items.iter().any(|&(_, i)| matches!(i, Item::Mem(_))) { let _ = writeln!(t, "import x86_64_memory_operand;"); }
    let _ = writeln!(t, "import x86_64_asm;\nimport x86_64_asm_runs;\nimport x86_64_stack_runs;\n");
    let _ = writeln!(t, "// The symbol's bytes, as the object holds them.");
    let _ = writeln!(t, "fn {p}_bytes() → List<BitVec(8)> {{\n    {}\n}}\n", bytes_text(&found.bytes));
    // The program, a label per item.
    let ps = pieces(lifted);
    let block_name = |i: usize| format!("{p}_block{i}");
    let mut blocks = 0;
    let mut prog = String::from("Start");
    for piece in &ps {
        let (offset, text) = match piece {
            Piece::Block { offset, ins } => {
                let guarded = ins.iter().any(|i| matches!(i, Ins::DivR(_)));
                let _ = writeln!(t, "fn {}() → List<Instruction> {{ [{}] }}", block_name(blocks), ins.iter().map(|&i| ins_text(i)).collect::<Vec<_>>().join(", "));
                let text = format!("{}({}())", if guarded { "Guarded" } else { "Block" }, block_name(blocks));
                blocks += 1;
                (*offset, text)
            }
            Piece::Item { offset, item } => (*offset, item_text_named(*item, &name)),
        };
        prog = match name(offset) { 0 => format!("then({prog}, {text})"), n => format!("At({prog}, {n}, {text})") };
        // The program before the final `ret`, for the contract.
        if returns.is_some() && matches!(piece, Piece::Block { .. }) {
            let _ = writeln!(t, "fn {p}_body() → Prog {{ {prog} }}");
            prog = format!("{p}_body()");
        }
    }
    let _ = writeln!(t, "\n// The program the disassembler proposes.");
    let _ = writeln!(t, "fn {p}_prog() → Prog {{ {prog} }}\n");
    let _ = writeln!(t, "// The encoder's check: the program is exactly the symbol's bytes.");
    let _ = writeln!(t, "theorem {p}_lifted(): assemble(no_fills(), {p}_prog(), Nil) = {p}_bytes() {{ refl }}");
    if returns.is_some() {
        let _ = write!(t, "{}", returns_text(p));
    } else {
        let _ = writeln!(t, "\n// No `Site::Returns` contract is generated: that is written for one block of");
        let _ = writeln!(t, "// register instructions closed by `ret`; a program with branches, loads or");
        let _ = writeln!(t, "// stores is reasoned about through `Wp` (linux_x86_64_wp.hthr).");
    }
    t
}

/// Keep filesystem and ELF metadata on its generated comment line. Heather
/// source is UTF-8, so printable Unicode remains readable while every control
/// character receives Rust's visible escape spelling.
fn comment_text(value: &str) -> String {
    let mut escaped = String::with_capacity(value.len());
    for c in value.chars() {
        if c.is_control() {
            escaped.extend(c.escape_default());
        } else {
            escaped.push(c);
        }
    }
    escaped
}

fn returns_text(p: &str) -> String {
    let pre = "(read_gpr(Rsp, s0.gprs) = stack.at(i)) ∧ (read_word(data, s0.memory, stack.at(i)) = Some(ret))";
    format!(r#"
// The block's register effect, from any state: it reads no flag it did not
// set, so it is a function of the registers alone.
fn {p}_regs(g: Gprs) → Gprs {{ execute_block_normal<True>({p}_block0(), MachineState<True>(g, clear_flags(), BitVec::zero(), trivial)).gprs }}
// RET's effect on the registers: the return address popped.
fn {p}_popped(g: Gprs) → Gprs {{ write_gpr(Rsp, read_gpr(Rsp, g).add(BitVec::ofNat(8)), g) }}

// The contract (rung 1 of the survey's ladder, with the register effect):
// in any memory model, wherever the bytes are resident, entered with a
// return address on the stack, the code returns there with the stack
// pointer popped, every register the block's effect and memory untouched.
theorem {p}_returns<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, origin: BitVec(64), stack: Stack<M>(fetch, data)):
    Site<M>(fetch, data, {p}_prog(), Nil, origin).Returns(stack, 0, λ _ _ => True,
        λ _ s t => (t.gprs = {p}_popped({p}_regs(s.gprs))) ∧ (t.memory = s.memory)) {{
    let site = Site<M>(fetch, data, {p}_prog(), Nil, origin);
    site.returns_by(stack, trivial, 0, 0, {p}_body(), 0, refl, λ _ _ => True,
        λ _ s t => (t.gprs = {p}_popped({p}_regs(s.gprs))) ∧ (t.memory = s.memory),
        λ s0 i ret => site.moves_weaken(stack.writes, 0, prog_len({p}_body()),
            λ (s: MachineState<M>) => (s.gprs = s0.gprs) ∧ ((s.memory = s0.memory) ∧ ({pre})),
            λ (t: MachineState<M>) => (t.gprs = {p}_regs(s0.gprs)) ∧ ((t.memory = s0.memory) ∧ ({pre})),
            λ (s: MachineState<M>) => (s = s0) ∧ ((read_gpr(Rsp, s0.gprs) = stack.at(i)) ∧ (i + 8 <= stack.size ∧
                (True ∧ read_word(data, s0.memory, stack.at(i)) = Some(ret)))),
            λ (t: MachineState<M>) => (read_gpr(Rsp, t.gprs) = stack.at(i)) ∧
                ((read_word(data, t.memory, stack.at(i)) = Some(ret)) ∧
                    ((return_near_after(ret, t).gprs = {p}_popped({p}_regs(s0.gprs))) ∧ (return_near_after(ret, t).memory = s0.memory))),
            site.moves_block(stack.writes, trivial, 1, Start, 0, {p}_block0(), refl, refl,
                λ (g: Gprs) (m: M) => (g = s0.gprs) ∧ ((m = s0.memory) ∧ ({pre})),
                λ (g: Gprs) (m: M) => (g = {p}_regs(s0.gprs)) ∧ ((m = s0.memory) ∧ ({pre})),
                λ s m held => {{
                    let same: (execute_block_normal({p}_block0(), s).gprs = {p}_regs(s.gprs)) = refl;
                    ⟨trans(same, cong_fn<Gprs, Gprs>(λ g => {p}_regs(g), held.left)), held.right⟩
                }}),
            λ s held => {{
                let e = held.left;
                ⟨cong_fn<MachineState<M>, Gprs>(λ x => x.gprs, e), ⟨cong_fn<MachineState<M>, M>(λ x => x.memory, e),
                    ⟨held.right.left, held.right.right.right.right⟩⟩⟩
            }},
            λ t held => {{
                let rsp: (read_gpr(Rsp, t.gprs) = stack.at(i)) =
                    trans(cong_fn<Gprs, BitVec(64)>(λ g => read_gpr(Rsp, g), held.left), held.right.right.left);
                let mem = held.right.left;
                ⟨rsp, ⟨j(sym(mem), λ m _ => read_word(data, m, stack.at(i)) = Some(ret), held.right.right.right),
                    ⟨cong_fn<Gprs, Gprs>(λ g => {p}_popped(g), held.left), mem⟩⟩⟩
            }}))
}}
"#)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lifted_text(bytes: &[u8]) -> Vec<String> {
        lift(bytes).ok().unwrap().items.iter().map(|&(_, i)| item_text(i)).collect()
    }

    #[test]
    fn generated_comments_escape_metadata_controls() {
        assert_eq!(comment_text("name\r\n\t"), "name\\r\\n\\t");
        let found = Symbol { bytes: vec![0xc3], section: ".text\n theorem section_injected".into(), offset: 0, relocations: Vec::new() };
        let lifted = lift(&found.bytes).ok().unwrap();
        let text = module_text("safe", "symbol\n theorem symbol_injected", "object.o\r\n theorem object_injected", "digest", &found, &lifted);

        assert!(text.contains("`symbol\\n theorem symbol_injected`"), "{text}");
        assert!(text.contains("// object: object.o\\r\\n theorem object_injected, sha256 digest"), "{text}");
        assert!(text.contains("of `.text\\n theorem section_injected`"), "{text}");
        for injected in ["\n theorem symbol_injected", "\n theorem object_injected", "\n theorem section_injected"] {
            assert!(!text.contains(injected), "{text}");
        }
    }

    #[test]
    fn gcc_mix_lifts_to_register_forms() {
        // gcc -O2 -fcf-protection=none: (a ^ b) - (a & b).
        let bytes = [0x48, 0x89, 0xf8, 0x48, 0x21, 0xf7, 0x48, 0x31, 0xf0, 0x48, 0x29, 0xf8, 0xc3];
        assert_eq!(lifted_text(&bytes), ["MovRR(Rax, Rdi)", "AndRR(Rdi, Rsi)", "XorRR(Rax, Rsi)", "SubRR(Rax, Rdi)", "Ret"]);
        assert!(returns_shape(&lift(&bytes).ok().unwrap()).is_some());
    }

    #[test]
    fn gcc_leaf_forms_lift() {
        // gcc -O2's add2 with its default -fcf-protection: endbr64; lea rax, [rdi + rsi]; ret.
        let add2 = [0xf3, 0x0f, 0x1e, 0xfa, 0x48, 0x8d, 0x04, 0x37, 0xc3];
        assert_eq!(lifted_text(&add2), ["Endbr64", "Lea(Rax, SibPlain(BRdi, Rsi, Times1))", "Ret"]);
        assert!(returns_shape(&lift(&add2).ok().unwrap()).is_some());
        // max_u64: cmp rsi, rdi; mov rax, rdi; cmovae rax, rsi; ret.
        let max = [0x48, 0x39, 0xfe, 0x48, 0x89, 0xf8, 0x48, 0x0f, 0x43, 0xc6, 0xc3];
        assert_eq!(lifted_text(&max), ["CmpRR(Rsi, Rdi)", "MovRR(Rax, Rdi)", "Cmov(AE, Rax, Rsi)", "Ret"]);
        // is_zero: xor eax, eax; test rdi, rdi; sete al; ret.
        let is_zero = [0x31, 0xc0, 0x48, 0x85, 0xff, 0x0f, 0x94, 0xc0, 0xc3];
        assert_eq!(lifted_text(&is_zero), ["Alu32Low(Xor32, Eax, Eax)", "TestRR(Rdi, Rdi)", "SetEqual(Al)", "Ret"]);
        // movzx eax, dil; mov eax, edi; movsxd rax, edi; lea rax, [rdi + rdi*2 + 7]; test edi, 0x100; test dil, 1.
        let mix = [0x40, 0x0f, 0xb6, 0xc7, 0x89, 0xf8, 0x48, 0x63, 0xc7, 0x48, 0x8d, 0x44, 0x7f, 0x07,
            0xf7, 0xc7, 0x00, 0x01, 0x00, 0x00, 0x40, 0xf6, 0xc7, 0x01, 0xc3];
        assert_eq!(lifted_text(&mix), ["ExtendRex(ZeroByte, False, Rax, Rdi)", "Alu32Low(Mov32, Eax, Edi)", "Movsxd(Rax, Rdi)",
            "Lea(Rax, SibDisp8(Rdi, Rdi, Times2, BitVec::ofNat(0x7)))", "Test32RI(Rdi, BitVec::ofNat(0x100))", "TestRI8(Dil, BitVec::ofNat(0x1))", "Ret"]);
    }

    #[test]
    fn gcc_byte_scans_lift() {
        // gcc -O2's byte_of: endbr64; movzx eax, byte [rdi]; ret.
        let byte_of = [0xf3, 0x0f, 0x1e, 0xfa, 0x0f, 0xb6, 0x07, 0xc3];
        assert_eq!(lifted_text(&byte_of), ["Endbr64", "asm_memory(ByteRead(False, Rax, AtBase(PRdi)))", "Ret"]);
        // sum_bytes' loop: movzx edx, byte [rdi]; add rdi, 1; add rax, rdx;
        // cmp rdi, rsi; jne back; then xchg ax, ax as padding.
        let sum = [0x0f, 0xb6, 0x17, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x01, 0xd0, 0x48, 0x39, 0xf7, 0x75, 0xf1, 0x66, 0x90, 0xc3];
        assert_eq!(lifted_text(&sum), ["asm_memory(ByteRead(False, Rdx, AtBase(PRdi)))", "AddRI8(Rdi, BitVec::ofNat(0x1))", "AddRR(Rax, Rdx)",
            "CmpRR(Rdi, Rsi)", "JccShort(NE, 0)", "Nop(Nop2)", "Ret"]);
        // cmp byte [rax], dl; cmp byte [rdi], 0; movsx r8d, byte [rsi + rax + 3]; sub eax, r8d; mov r9d, eax.
        let more = [0x38, 0x10, 0x80, 0x3f, 0x00, 0x44, 0x0f, 0xbe, 0x44, 0x06, 0x03, 0x44, 0x29, 0xc0, 0x41, 0x89, 0xc1, 0xc3];
        assert_eq!(lifted_text(&more), ["asm_memory(CompareByteReg(AtBase(PRax), Dl))", "asm_memory(CompareByteImm(AtBase(PRdi), BitVec::ofNat(0x0)))",
            "asm_memory(ByteRead(True, R8, AtLea(SibDisp8(Rsi, Rax, Times1, BitVec::ofNat(0x3)))))", "Alu32Rex(Sub32, Rax, R8)", "Alu32Rex(Mov32, R9, Rax)", "Ret"]);
    }

    #[test]
    fn memory_forms_the_model_lacks_are_refused() {
        // movzx eax, byte [rip + 0]: RIP-relative, a relocation's operand.
        let rip = [0x0f, 0xb6, 0x05, 0, 0, 0, 0, 0xc3];
        let Err(r) = lift(&rip) else { panic!("lifted a RIP-relative movzx") };
        let text = r.describe(&rip);
        assert!(text.contains("byte offset 0x0") && text.contains("0f b6 05") && text.contains("MOVZX"), "{text}");
        // movzx eax, word [rdi]: a word.
        let word = [0x0f, 0xb7, 0x07, 0xc3];
        assert!(lift(&word).is_err());
        // An empty REX the form does not need: not GNU `as`'s encoding.
        let rex = [0x40, 0x80, 0x3f, 0x00, 0xc3];
        let Err(r) = lift(&rex) else { panic!("lifted a needless REX") };
        assert!(r.describe(&rex).contains("80 3f 00"), "{}", r.describe(&rex));
    }

    #[test]
    fn non_canonical_mov32_is_refused() {
        // 8b /r: mov eax, edi the other way round; the model writes 89 /r.
        let bytes = [0x8b, 0xc7, 0xc3];
        let Err(r) = lift(&bytes) else { panic!("lifted 8b /r") };
        let text = r.describe(&bytes);
        assert!(text.contains("Alu32Low(Mov32, Eax, Edi)") && text.contains("89 f8"), "{text}");
    }

    #[test]
    fn non_canonical_mov_is_refused() {
        // 8b /r: mov rax, rdi the other way round; the model writes 89 /r.
        let bytes = [0x48, 0x8b, 0xc7, 0xc3];
        let Err(r) = lift(&bytes) else { panic!("lifted 8b /r") };
        let text = r.describe(&bytes);
        assert!(text.contains("byte offset 0x0") && text.contains("MovRR(Rax, Rdi)") && text.contains("48 89 f8"), "{text}");
    }

    #[test]
    fn every_item_reads_back_as_itself() {
        let mut items = vec![Item::Ret, Item::Syscall];
        for a in 0..16u8 {
            for b in 0..16u8 {
                for op in RrOp::ALL { items.push(Item::Ins(Ins::Rr(op, a, b))); }
                items.push(Item::Ins(Ins::ImulRR(a, b)));
                items.push(Item::Load { dst: a, base: b });
                items.push(Item::LoadByte { dst: a, base: b });
                if b & 7 != 4 && b & 7 != 5 {
                    items.push(Item::Store { base: b, src: a });
                    items.push(Item::StoreByte { base: b, src: a });
                }
            }
            for s in [Shift::Shl, Shift::Shr, Shift::Sar] {
                items.extend([Item::Ins(Ins::ShiftOne(s, a)), Item::Ins(Ins::ShiftImm(s, a, 9)), Item::Ins(Ins::ShiftCl(s, a))]);
            }
            items.extend([Item::Ins(Ins::MovRI(a, 0x1122334455667788)), Item::Ins(Ins::AddRI8(a, 0xff)), Item::Ins(Ins::AddRI32(a, 0x8000_0000)),
                Item::Ins(Ins::Bswap32(a)), Item::Ins(Ins::CmpRI8(a, 3)), Item::Ins(Ins::CmpRI32(a, 1000)), Item::Ins(Ins::MovRI32(a, 7)),
                Item::Ins(Ins::MovSelf32(a)), Item::Ins(Ins::RorRI32(a, 7)), Item::Ins(Ins::MulR(a)), Item::Ins(Ins::DivR(a)),
                Item::Spill { src: a, off: 8 }, Item::Reload { dst: a, off: 0xf8 }, Item::SpillFar { src: a, off: 4096 }, Item::ReloadFar { dst: a, off: 4096 }]);
        }
        for &(r, _) in &LOW_BYTE {
            for cc in [SetCc::Below, SetCc::Less, SetCc::Equal] { items.push(Item::Ins(Ins::Set(cc, r))); }
            items.push(Item::Ins(Ins::TestRI8(r, 0x80)));
        }
        items.push(Item::Ins(Ins::Endbr64));
        for a in 0..16u8 {
            items.extend([Item::Ins(Ins::TestRI32(a, 0x100)), Item::Ins(Ins::Test32RI(a, 0x100))]);
            for b in 0..16u8 {
                items.push(Item::Ins(Ins::Movsxd(a, b)));
                for cc in 0..16 { items.push(Item::Ins(Ins::Cmov(cc, a, b))); }
                for k in Extend::ALL { items.extend([Item::Ins(Ins::ExtendRex(k, true, a, b)), Item::Ins(Ins::ExtendRex(k, false, a, b))]); }
                for scale in 0..4 {
                    if b & 7 != 5 { items.push(Item::Ins(Ins::Lea(a, Addr::SibPlain { base: b, index: a, scale }))); }
                    items.push(Item::Ins(Ins::Lea(a, Addr::SibDisp8 { base: b, index: 15 - a, scale, disp: 0x80 })));
                    items.push(Item::Ins(Ins::Lea(a, Addr::SibDisp32 { base: b, index: 4, scale, disp: 1000 })));
                }
                if b & 7 != 4 {
                    items.extend([Item::Ins(Ins::Lea(a, Addr::BaseDisp8 { base: b, disp: 1 })), Item::Ins(Ins::Lea(a, Addr::BaseDisp32 { base: b, disp: 4096 }))]);
                }
                if a < 8 && b < 8 {
                    for op in RrOp::ALL { items.push(Item::Ins(Ins::Alu32(op, a, b))); }
                    for k in Extend::ALL { items.push(Item::Ins(Ins::ExtendLow(k, a, b))); }
                }
            }
            if a < 8 { items.push(Item::Ins(Ins::MovRI32Low(a, 0xdead_beef))); }
        }
        for n in 1..=11 { items.push(Item::Ins(Ins::Nop(n))); }
        // Stage D2c: every register under a REX, EAX–EDI without one.
        for rex in [false, true] {
            for a in 0..if rex { 16u8 } else { 8 } {
                let d = R32 { rex, r: a };
                for op in [0, 1, 4, 5, 6, 7] { items.extend([Item::Ins(Ins::Alu32RI8(op, d, 0x80)), Item::Ins(Ins::Alu32RI32(op, d, 0x1234_5678))]); }
                for op in [0, 4, 5, 7] {
                    items.extend([Item::Ins(Ins::Shift32(op, d, Count::Imm(3))), Item::Ins(Ins::Shift32(op, d, Count::One)), Item::Ins(Ins::Shift32(op, d, Count::Cl))]);
                }
                items.extend([Item::Ins(Ins::Unary32(false, d)), Item::Ins(Ins::Unary32(true, d)), Item::Ins(Ins::CmpR8I(d, 0x2f))]);
                for b in 0..if rex { 16u8 } else { 8 } {
                    let p = R32Pair { rex, rm: a, reg: b };
                    items.extend([Item::Ins(Ins::Byte8RR(false, p)), Item::Ins(Ins::Byte8RR(true, p)), Item::Ins(Ins::Imul32RI(p, 0x0100_0193))]);
                }
            }
        }
        for a in 0..16u8 {
            for b in 0..16u8 {
                for op in RrOp::ALL {
                    // MOV r32, r32 to itself in 89 /r is MovSelf32.
                    items.push(Item::Ins(Ins::Alu32Rex(op, a, b)));
                }
                let mut addrs = vec![MAddr::Lea(Addr::SibDisp8 { base: b, index: a, scale: 1, disp: 0xff }),
                    MAddr::Lea(Addr::SibDisp32 { base: b, index: 15 - a, scale: 3, disp: 0x100 })];
                if b & 7 != 4 && b & 7 != 5 { addrs.push(MAddr::Base(b)); }
                if b & 7 != 5 { addrs.push(MAddr::Lea(Addr::SibPlain { base: b, index: a, scale: 2 })); }
                if b & 7 != 4 { addrs.extend([MAddr::Lea(Addr::BaseDisp8 { base: b, disp: 3 }), MAddr::Lea(Addr::BaseDisp32 { base: b, disp: 4096 })]); }
                for addr in addrs {
                    items.extend([Item::Mem(Mem::Read { sign: false, dst: a, addr }), Item::Mem(Mem::Read { sign: true, dst: a, addr }),
                        Item::Mem(Mem::CmpImm { addr, imm: 0x80 })]);
                    if LOW_BYTE.iter().any(|&(r, _)| r == a) { items.push(Item::Mem(Mem::CmpReg { addr, src: a })); }
                }
            }
        }
        for item in items {
            let mut bytes = encode(item, 0);
            bytes.extend([0xc3; 8]);
            match decode(&bytes, 0) {
                Ok(back) => assert_eq!(back, item, "{item:?} as {}", hex_bytes(&encode(item, 0))),
                Err(r) => panic!("{item:?}: {}", r.describe(&bytes)),
            }
        }
    }
}
