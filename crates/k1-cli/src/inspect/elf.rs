//! Zero-dependency, `#![forbid(unsafe_code)]` ELF64, ELF Note, `heather-contract-v1`,
//! and GNU/SysV Unix `ar` `.a` archive inspector mirroring Heather's proved specifications:
//! - `lib/native/elf/parse.hthr` (`Elf::Raw::parse_elf_deep`, error codes `0..=25`)
//! - `lib/native/elf/note.hthr` (`Elf::Note::read_notes`, 4B/8B + `ld.lld` 8->4 fallback)
//! - `lib/native/contract.hthr` (`heather-contract-v1` + `NT_HEATHER_PROOF`)
//! - `lib/native/archive/format.hthr` (`Native::Archive::read`, `"/"` symtab soundness)

use std::collections::BTreeMap;

// ELF64 constants matching `lib/native/object/constants.hthr` and `lib/native/elf/parse.hthr`.
pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const ET_CORE: u16 = 4;

pub const EM_X86_64: u16 = 62;
pub const EM_AARCH64: u16 = 183;
pub const EM_RISCV: u16 = 243;

pub const PT_NULL: u32 = 0;
pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_NOTE: u32 = 4;
pub const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;

pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;

pub const SHT_NULL: u32 = 0;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_DYNAMIC: u32 = 6;
pub const SHT_NOTE: u32 = 7;
pub const SHT_NOBITS: u32 = 8;
pub const SHT_DYNSYM: u32 = 11;
pub const SHT_GROUP: u32 = 17;
pub const SHT_SYMTAB_SHNDX: u32 = 18;

pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXECINSTR: u64 = 4;

pub const SHN_UNDEF: u16 = 0;
pub const SHN_XINDEX: u16 = 0xffff;

pub const STB_GLOBAL: u8 = 1;
pub const STB_WEAK: u8 = 2;
pub const STT_FUNC: u8 = 2;

pub const DT_NULL: u64 = 0;
pub const DT_FLAGS_1: u64 = 0x6fff_fffb;
pub const DF_1_PIE: u64 = 0x0800_0000;

pub const HEATHER_NOTE_NAME: &[u8] = b"HEATHER\0";
pub const GNU_NOTE_NAME: &[u8] = b"GNU\0";
pub const NT_HEATHER_CONTRACT: u32 = 1;
pub const NT_HEATHER_PROOF: u32 = 2;
pub const NT_GNU_ABI_TAG: u32 = 1;
pub const NT_GNU_BUILD_ID: u32 = 3;
pub const NT_GNU_PROPERTY_TYPE_0: u32 = 5;

pub const AR_MAGIC: &[u8] = b"!<arch>\n";

pub fn error_name(code: u64) -> &'static str {
    match code {
        0 => "ok",
        1 => "ERR_TRUNCATED_HEADER",
        2 => "ERR_BAD_MAGIC",
        3 => "ERR_BAD_CLASS",
        4 => "ERR_BAD_DATA",
        5 => "ERR_BAD_VERSION",
        6 => "ERR_BAD_EHSIZE",
        7 => "ERR_BAD_PHENTSIZE",
        8 => "ERR_PHDR_TABLE_OOB",
        9 => "ERR_BAD_SHENTSIZE",
        10 => "ERR_SHDR_TABLE_OOB",
        11 => "ERR_BAD_SHSTRNDX",
        12 => "ERR_BAD_PT_LOAD",
        13 => "ERR_BAD_PHDR_OOB",
        14 => "ERR_BAD_SHDR_ALIGN",
        15 => "ERR_BAD_SHDR_OOB",
        16 => "ERR_BAD_SYMTAB_SIZE",
        17 => "ERR_BAD_SYMTAB_LINK",
        18 => "ERR_BAD_SYM_NAME",
        19 => "ERR_BAD_RELA_SIZE",
        20 => "ERR_BAD_RELA_LINK",
        21 => "ERR_BAD_RELA_SYM",
        22 => "ERR_BAD_DYNAMIC",
        23 => "ERR_BAD_SHNDX",
        24 => "ERR_BAD_NOTE",
        25 => "ERR_BAD_GROUP",
        _ => "ERR_UNKNOWN",
    }
}

pub fn error_detail(code: u64) -> &'static str {
    match code {
        0 => "valid ELF64 little-endian binary",
        1 => "file shorter than 64-byte ELF64 header",
        2 => "missing 0x7f 'E' 'L' 'F' magic bytes",
        3 => "not 64-bit ELF (EI_CLASS != 2)",
        4 => "not little-endian ELF (EI_DATA != 1)",
        5 => "unsupported ELF version (EI_VERSION or e_version != 1)",
        6 => "invalid e_ehsize (< 64)",
        7 => "invalid e_phentsize (< 56)",
        8 => "program header table out of file bounds",
        9 => "invalid e_shentsize (< 64)",
        10 => "section header table out of file bounds",
        11 => "invalid e_shstrndx",
        12 => "invalid PT_LOAD segment (bounds, filesz > memsz, or alignment)",
        13 => "non-PT_LOAD program header out of file bounds",
        14 => "section sh_addralign is neither 0 nor a power of two",
        15 => "non-NOBITS section payload out of file bounds",
        16 => "invalid SHT_SYMTAB / SHT_DYNSYM entry size or size alignment",
        17 => "invalid SHT_SYMTAB / SHT_DYNSYM sh_link or sh_info",
        18 => "symbol st_name out of string table bounds or missing NUL terminator",
        19 => "invalid SHT_RELA entry size or size alignment",
        20 => "invalid SHT_RELA sh_link or sh_info",
        21 => "relocation r_sym exceeds linked symbol table count",
        22 => "invalid SHT_DYNAMIC / PT_DYNAMIC table",
        23 => "invalid SHT_SYMTAB_SHNDX table",
        24 => "malformed SHT_NOTE / PT_NOTE note record",
        25 => "malformed SHT_GROUP section",
        _ => "unknown ELF validation error",
    }
}

pub fn elf_type_name(e_type: u16) -> &'static str {
    match e_type {
        ET_REL => "ET_REL",
        ET_EXEC => "ET_EXEC",
        ET_DYN => "ET_DYN",
        ET_CORE => "ET_CORE",
        _ => "ET_OTHER",
    }
}

pub fn machine_name(e_machine: u16) -> &'static str {
    match e_machine {
        EM_X86_64 => "x86-64",
        EM_AARCH64 => "aarch64",
        EM_RISCV => "riscv64",
        _ => "other",
    }
}

#[inline]
fn u16_le(bytes: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([bytes[off], bytes[off + 1]])
}

#[inline]
fn u32_le(bytes: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
}

#[inline]
fn u64_le(bytes: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3],
        bytes[off + 4], bytes[off + 5], bytes[off + 6], bytes[off + 7],
    ])
}

#[inline]
fn is_pow2(a: u64) -> bool { a != 0 && (a & (a - 1)) == 0 }

#[inline]
fn range_fits(off: u64, sz: u64, n: u64) -> bool { off <= n && sz <= n - off }

#[inline]
fn align_up(x: u64, a: u64) -> u64 {
    let r = x & (a - 1);
    if r == 0 { x } else { x + (a - r) }
}

#[inline]
fn note_step(raw_align: u64, namesz: u64, descsz: u64) -> u64 {
    let a = if raw_align == 8 { 8 } else { 4 };
    align_up(align_up(12 + namesz, a) + descsz, a)
}

#[derive(Debug, Clone)]
pub struct ElfHeader {
    pub osabi: u8,
    pub e_type: u16,
    pub e_machine: u16,
    pub e_entry: u64,
    pub e_phoff: u64,
    pub e_shoff: u64,
    pub e_flags: u32,
    pub e_phentsize: u16,
    pub e_phnum: u16,
    pub e_shentsize: u16,
    pub e_shnum: u16,
    pub e_shstrndx: u16,
}

#[derive(Debug, Clone)]
pub struct Phdr {
    pub p_type: u32,
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_filesz: u64,
    pub p_align: u64,
}

#[derive(Debug, Clone)]
pub struct Shdr {
    pub sh_name: u32,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_addralign: u64,
    pub sh_entsize: u64,
}

#[derive(Debug, Clone)]
pub struct NoteEntry {
    pub source: &'static str, // "SHT_NOTE" or "PT_NOTE"
    pub name_raw: Vec<u8>,
    pub name: String,
    pub kind: u32,
    pub desc: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct HeatherContract {
    pub raw: String,
    pub version: String,
    pub claim: String,
    pub kind: String,
    pub fields: BTreeMap<String, String>,
    pub exports: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct FuncRela {
    pub r_offset: u64,
    pub r_type: u32,
    pub symbol: String,
}

#[derive(Debug, Clone)]
pub struct FuncSymbol {
    pub name: String,
    pub section_name: String,
    pub st_value: u64,
    pub st_size: u64,
    pub bytes: Vec<u8>,
    pub relocations: Vec<FuncRela>,
}

#[derive(Debug, Clone)]
pub struct ElfReport {
    pub size: usize,
    pub sha256: String,
    pub base_error: u64,
    pub deep_error: u64,
    pub header: Option<ElfHeader>,
    pub pt_load_count: usize,
    pub wx_clean: bool,
    pub has_nx_stack: bool,
    pub has_gnu_stack_section: bool,
    pub rel_wx_clean: bool,
    pub has_relro: bool,
    pub has_interp: bool,
    pub is_static_pie: bool,
    pub symbols_count: u64,
    pub relas_count: u64,
    pub dynamic_count: u64,
    pub notes_count: u64,
    pub groups_count: u64,
    pub defined_globals: Vec<String>,
    pub undefined_globals: Vec<String>,
    pub functions: Vec<FuncSymbol>,
    pub notes: Vec<NoteEntry>,
    pub has_heather_note: bool,
    pub heather_contract: Option<HeatherContract>,
    pub heather_proof_receipt: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ArchiveMemberReport {
    pub name: String,
    pub header_offset: u64,
    pub size: usize,
    pub elf: ElfReport,
}

#[derive(Debug, Clone)]
pub struct ArchiveReport {
    pub size: usize,
    pub sha256: String,
    pub symtab_entries: usize,
    pub symtab_sound: bool,
    pub symtab_issues: Vec<String>,
    pub members: Vec<ArchiveMemberReport>,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    heather_k1_modules::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Exact Layer-1 validation matching `Elf::Raw::validate_elf64_u64` (`0..=15`).
pub fn validate_elf64_base(bytes: &[u8]) -> u64 {
    let n = bytes.len() as u64;
    if n < 64 { return 1; }
    if &bytes[0..4] != b"\x7fELF" { return 2; }
    if bytes[4] != 2 { return 3; }
    if bytes[5] != 1 { return 4; }
    if bytes[6] != 1 || u32_le(bytes, 20) != 1 { return 5; }
    if u16_le(bytes, 52) < 64 { return 6; }

    let e_phoff = u64_le(bytes, 32);
    let e_shoff = u64_le(bytes, 40);
    let e_phentsize = u16_le(bytes, 54) as u64;
    let e_phnum = u16_le(bytes, 56) as u64;
    let e_shentsize = u16_le(bytes, 58) as u64;
    let e_shnum = u16_le(bytes, 60) as u64;
    let e_shstrndx = u16_le(bytes, 62) as u64;

    if e_phnum != 0 && e_phentsize < 56 { return 7; }
    if e_phnum != 0 && !range_fits(e_phoff, e_phnum.wrapping_mul(e_phentsize), n) { return 8; }
    if e_shnum != 0 && e_shentsize < 64 { return 9; }
    if e_shnum != 0 && !range_fits(e_shoff, e_shnum.wrapping_mul(e_shentsize), n) { return 10; }
    if e_shstrndx != 0 && e_shnum <= e_shstrndx && (e_shstrndx != 0xffff || e_shnum == 0) { return 11; }

    let mut pos = e_phoff;
    for _ in 0..e_phnum {
        if pos > n || e_phentsize > n - pos { return 8; }
        let off = pos as usize;
        let p_type = u32_le(bytes, off);
        let p_offset = u64_le(bytes, off + 8);
        let p_vaddr = u64_le(bytes, off + 16);
        let p_filesz = u64_le(bytes, off + 32);
        let p_memsz = u64_le(bytes, off + 40);
        let p_align = u64_le(bytes, off + 48);
        if p_type == PT_LOAD {
            let align_ok = p_align <= 1 || (is_pow2(p_align) && (p_offset & (p_align - 1)) == (p_vaddr & (p_align - 1)));
            if !(p_filesz <= p_memsz && range_fits(p_offset, p_filesz, n) && align_ok) { return 12; }
        } else if p_type != PT_NULL && p_filesz != 0 && !range_fits(p_offset, p_filesz, n) {
            return 13;
        }
        pos += e_phentsize;
    }

    let mut spos = e_shoff;
    for _ in 0..e_shnum {
        if spos > n || e_shentsize > n - spos { return 10; }
        let off = spos as usize;
        let sh_type = u32_le(bytes, off + 4);
        let sh_offset = u64_le(bytes, off + 24);
        let sh_size = u64_le(bytes, off + 32);
        let sh_addralign = u64_le(bytes, off + 48);
        if sh_addralign > 1 && !is_pow2(sh_addralign) { return 14; }
        if sh_type != SHT_NULL && sh_type != SHT_NOBITS && !range_fits(sh_offset, sh_size, n) { return 15; }
        spos += e_shentsize;
    }

    // Extended `SHN_XINDEX` check when `e_shstrndx == 0xffff` (matching `validate_elf64_buf`).
    if e_shstrndx == 0xffff && e_shnum > 0 {
        let s0_off = e_shoff as usize;
        let sh_link = u32_le(bytes, s0_off + 40) as u64;
        if sh_link >= e_shnum { return 11; }
    }

    0
}

fn check_note_region(bytes: &[u8], off: u64, sz: u64, raw_align: u64) -> u64 {
    let n = bytes.len() as u64;
    if !range_fits(off, sz, n) { return 24; }
    let end = off + sz;
    let mut cur = off;
    while cur < end {
        let rem = end - cur;
        if rem < 12 { return 24; }
        let namesz = u32_le(bytes, cur as usize) as u64;
        let descsz = u32_le(bytes, cur as usize + 4) as u64;
        let step = note_step(raw_align, namesz, descsz);
        if step > rem { return 24; }
        cur += step;
    }
    0
}

fn decode_note_region(bytes: &[u8], off: u64, sz: u64, raw_align: u64, source: &'static str) -> Option<Vec<NoteEntry>> {
    if check_note_region(bytes, off, sz, raw_align) != 0 { return None; }
    let a = if raw_align == 8 { 8 } else { 4 };
    let end = off + sz;
    let mut cur = off;
    let mut out = Vec::new();
    while cur < end {
        let namesz = u32_le(bytes, cur as usize) as u64;
        let descsz = u32_le(bytes, cur as usize + 4) as u64;
        let kind = u32_le(bytes, cur as usize + 8);
        let name_start = (cur + 12) as usize;
        let name_end = (cur + 12 + namesz) as usize;
        let name_raw = bytes[name_start..name_end].to_vec();
        let trimmed = name_raw.strip_suffix(b"\0").unwrap_or(&name_raw);
        let name = String::from_utf8_lossy(trimmed).into_owned();
        let desc_off = cur + align_up(12 + namesz, a);
        let desc = bytes[desc_off as usize..(desc_off + descsz) as usize].to_vec();
        out.push(NoteEntry { source, name_raw, name, kind, desc });
        cur += note_step(raw_align, namesz, descsz);
    }
    Some(out)
}

fn check_note_segment(bytes: &[u8], off: u64, sz: u64, p_align: u64) -> u64 {
    let err = check_note_region(bytes, off, sz, p_align);
    if err != 0 && p_align == 8 { check_note_region(bytes, off, sz, 4) } else { err }
}

fn decode_note_segment(bytes: &[u8], off: u64, sz: u64, p_align: u64) -> Option<Vec<NoteEntry>> {
    decode_note_region(bytes, off, sz, p_align, "PT_NOTE")
        .or_else(|| if p_align == 8 { decode_note_region(bytes, off, sz, 4, "PT_NOTE") } else { None })
}

/// Exact Layer-2 deep validation matching `Elf::Raw::validate_elf64_deep_u64` (`0..=25`).
pub fn validate_elf64_deep(bytes: &[u8]) -> (u64, u64) {
    let base = validate_elf64_base(bytes);
    if base != 0 { return (base, base); }
    let n = bytes.len() as u64;
    let e_phoff = u64_le(bytes, 32);
    let e_shoff = u64_le(bytes, 40);
    let e_phentsize = u16_le(bytes, 54) as u64;
    let e_phnum = u16_le(bytes, 56) as u64;
    let e_shentsize = u16_le(bytes, 58) as u64;
    let e_shnum = u16_le(bytes, 60) as u64;

    let shdr_off = |idx: u64| -> Option<usize> {
        if idx >= e_shnum || e_shentsize < 64 { return None; }
        let loff = e_shoff.checked_add(idx.checked_mul(e_shentsize)?)?;
        if range_fits(loff, e_shentsize, n) { Some(loff as usize) } else { None }
    };

    for idx in 0..e_shnum {
        let Some(off) = shdr_off(idx) else { return (0, 10); };
        let sh_type = u32_le(bytes, off + 4);
        let sh_offset = u64_le(bytes, off + 24);
        let sh_size = u64_le(bytes, off + 32);
        let sh_link = u32_le(bytes, off + 40) as u64;
        let sh_info = u32_le(bytes, off + 44) as u64;
        let sh_addralign = u64_le(bytes, off + 48);
        let sh_entsize = u64_le(bytes, off + 56);

        match sh_type {
            SHT_SYMTAB | SHT_DYNSYM => {
                if sh_entsize < 24 || !sh_size.is_multiple_of(sh_entsize) { return (0, 16); }
                let count = sh_size / sh_entsize;
                if count < sh_info { return (0, 17); }
                let Some(loff) = shdr_off(sh_link) else { return (0, 17); };
                if u32_le(bytes, loff + 4) != SHT_STRTAB { return (0, 17); }
                let str_off = u64_le(bytes, loff + 24);
                let str_size = u64_le(bytes, loff + 32);
                if count > 0 {
                    if str_size == 0 || !range_fits(str_off, str_size, n) { return (0, 18); }
                    let str_slice = &bytes[str_off as usize..(str_off + str_size) as usize];
                    let last_nul = *str_slice.last().unwrap_or(&1) == 0;
                    let mut spos = sh_offset;
                    for _ in 0..count {
                        if !range_fits(spos, sh_entsize, n) { return (0, 16); }
                        let st_name = u32_le(bytes, spos as usize) as u64;
                        if st_name >= str_size { return (0, 18); }
                        if !last_nul && !str_slice[st_name as usize..].contains(&0) { return (0, 18); }
                        spos += sh_entsize;
                    }
                }
            }
            SHT_RELA => {
                if sh_entsize < 24 || !sh_size.is_multiple_of(sh_entsize) { return (0, 19); }
                if sh_info >= e_shnum { return (0, 20); }
                if sh_link != 0 {
                    let Some(loff) = shdr_off(sh_link) else { return (0, 20); };
                    let ltype = u32_le(bytes, loff + 4);
                    let lsize = u64_le(bytes, loff + 32);
                    let lentsize = u64_le(bytes, loff + 56);
                    if (ltype != SHT_SYMTAB && ltype != SHT_DYNSYM) || lentsize < 24 || !lsize.is_multiple_of(lentsize) {
                        return (0, 20);
                    }
                    let sym_count = lsize / lentsize;
                    let count = sh_size / sh_entsize;
                    let mut rpos = sh_offset;
                    for _ in 0..count {
                        if !range_fits(rpos, sh_entsize, n) { return (0, 19); }
                        let r_sym = u32_le(bytes, rpos as usize + 12) as u64;
                        if r_sym >= sym_count { return (0, 21); }
                        rpos += sh_entsize;
                    }
                }
            }
            SHT_DYNAMIC => {
                if sh_entsize < 16 || !sh_size.is_multiple_of(sh_entsize) { return (0, 22); }
                if sh_link != 0 {
                    let Some(loff) = shdr_off(sh_link) else { return (0, 22); };
                    if u32_le(bytes, loff + 4) != SHT_STRTAB { return (0, 22); }
                }
            }
            SHT_NOTE => {
                let err = check_note_region(bytes, sh_offset, sh_size, sh_addralign);
                if err != 0 { return (0, err); }
            }
            SHT_GROUP => {
                if sh_entsize != 4 || sh_size < 4 || !sh_size.is_multiple_of(4) || !range_fits(sh_offset, sh_size, n) {
                    return (0, 25);
                }
                let Some(loff) = shdr_off(sh_link) else { return (0, 25); };
                let ltype = u32_le(bytes, loff + 4);
                if ltype != SHT_SYMTAB && ltype != SHT_DYNSYM { return (0, 25); }
                let count = (sh_size - 4) / 4;
                for m in 0..count {
                    let m_idx = u32_le(bytes, (sh_offset + 4 + m * 4) as usize) as u64;
                    if m_idx >= e_shnum { return (0, 25); }
                }
            }
            SHT_SYMTAB_SHNDX => {
                if sh_entsize != 4 || !sh_size.is_multiple_of(4) || !range_fits(sh_offset, sh_size, n) { return (0, 23); }
                let Some(loff) = shdr_off(sh_link) else { return (0, 23); };
                let ltype = u32_le(bytes, loff + 4);
                let lsize = u64_le(bytes, loff + 32);
                let lentsize = u64_le(bytes, loff + 56);
                if (ltype != SHT_SYMTAB && ltype != SHT_DYNSYM)
                    || lentsize < 24
                    || !lsize.is_multiple_of(lentsize)
                    || sh_size / 4 != lsize / lentsize
                {
                    return (0, 23);
                }
            }
            _ => {}
        }
    }

    for idx in 0..e_phnum {
        let pos = e_phoff + idx * e_phentsize;
        if !range_fits(pos, e_phentsize, n) { return (0, 8); }
        let off = pos as usize;
        let p_type = u32_le(bytes, off);
        let p_offset = u64_le(bytes, off + 8);
        let p_filesz = u64_le(bytes, off + 32);
        let p_align = u64_le(bytes, off + 48);
        if p_type == PT_DYNAMIC {
            if !p_filesz.is_multiple_of(16) || !range_fits(p_offset, p_filesz, n) { return (0, 22); }
        } else if p_type == PT_NOTE {
            let err = check_note_segment(bytes, p_offset, p_filesz, p_align);
            if err != 0 { return (0, err); }
        }
    }

    (0, 0)
}

fn cstr_at(table: &[u8], off: usize) -> Option<String> {
    let slice = table.get(off..)?;
    let end = slice.iter().position(|&b| b == 0)?;
    Some(String::from_utf8_lossy(&slice[..end]).into_owned())
}

fn parse_heather_contract(desc: &[u8]) -> Option<HeatherContract> {
    let raw = std::str::from_utf8(desc).ok()?.to_string();
    let mut lines = raw.lines();
    let version = lines.next()?.trim().to_string();
    if !version.starts_with("heather-contract-") { return None; }
    let mut claim = String::new();
    let mut kind = String::new();
    let mut fields = BTreeMap::new();
    let mut exports = Vec::new();
    for line in lines {
        let line = line.trim();
        if line.is_empty() { continue; }
        if let Some((k, v)) = line.split_once('=') {
            if k == "claim" {
                claim = v.to_string();
            } else if k == "kind" {
                kind = v.to_string();
            } else if let Some(exp) = k.strip_prefix("export.") {
                exports.push((exp.to_string(), v.to_string()));
            } else {
                fields.insert(k.to_string(), v.to_string());
            }
        }
    }
    Some(HeatherContract { raw, version, claim, kind, fields, exports })
}

pub fn inspect_elf(bytes: &[u8]) -> ElfReport {
    let sha256 = sha256_hex(bytes);
    let (base_error, deep_error) = validate_elf64_deep(bytes);
    if base_error != 0 {
        return ElfReport {
            size: bytes.len(),
            sha256,
            base_error,
            deep_error,
            header: None,
            pt_load_count: 0,
            wx_clean: false,
            has_nx_stack: false,
            has_gnu_stack_section: false,
            rel_wx_clean: false,
            has_relro: false,
            has_interp: false,
            is_static_pie: false,
            symbols_count: 0,
            relas_count: 0,
            dynamic_count: 0,
            notes_count: 0,
            groups_count: 0,
            defined_globals: Vec::new(),
            undefined_globals: Vec::new(),
            functions: Vec::new(),
            notes: Vec::new(),
            has_heather_note: false,
            heather_contract: None,
            heather_proof_receipt: None,
        };
    }

    let header = ElfHeader {
        osabi: bytes[7],
        e_type: u16_le(bytes, 16),
        e_machine: u16_le(bytes, 18),
        e_entry: u64_le(bytes, 24),
        e_phoff: u64_le(bytes, 32),
        e_shoff: u64_le(bytes, 40),
        e_flags: u32_le(bytes, 48),
        e_phentsize: u16_le(bytes, 54),
        e_phnum: u16_le(bytes, 56),
        e_shentsize: u16_le(bytes, 58),
        e_shnum: u16_le(bytes, 60),
        e_shstrndx: u16_le(bytes, 62),
    };

    let mut phdrs = Vec::with_capacity(header.e_phnum as usize);
    for i in 0..header.e_phnum as u64 {
        let off = (header.e_phoff + i * header.e_phentsize as u64) as usize;
        phdrs.push(Phdr {
            p_type: u32_le(bytes, off),
            p_flags: u32_le(bytes, off + 4),
            p_offset: u64_le(bytes, off + 8),
            p_filesz: u64_le(bytes, off + 32),
            p_align: u64_le(bytes, off + 48),
        });
    }

    let mut shdrs = Vec::with_capacity(header.e_shnum as usize);
    for i in 0..header.e_shnum as u64 {
        let off = (header.e_shoff + i * header.e_shentsize as u64) as usize;
        shdrs.push(Shdr {
            sh_name: u32_le(bytes, off),
            sh_type: u32_le(bytes, off + 4),
            sh_flags: u64_le(bytes, off + 8),
            sh_offset: u64_le(bytes, off + 24),
            sh_size: u64_le(bytes, off + 32),
            sh_link: u32_le(bytes, off + 40),
            sh_info: u32_le(bytes, off + 44),
            sh_addralign: u64_le(bytes, off + 48),
            sh_entsize: u64_le(bytes, off + 56),
        });
    }

    let shstr_idx: Option<usize> = if header.e_shstrndx == 0 {
        None
    } else if header.e_shstrndx == SHN_XINDEX {
        shdrs.first().map(|s0| s0.sh_link as usize)
    } else {
        Some(header.e_shstrndx as usize)
    };
    let shstr_slice: &[u8] = shstr_idx
        .and_then(|idx| shdrs.get(idx))
        .filter(|s| s.sh_type == SHT_STRTAB && range_fits(s.sh_offset, s.sh_size, bytes.len() as u64))
        .map(|s| &bytes[s.sh_offset as usize..(s.sh_offset + s.sh_size) as usize])
        .unwrap_or(&[]);
    let sec_name = |s: &Shdr| cstr_at(shstr_slice, s.sh_name as usize).unwrap_or_default();

    let pt_load_count = phdrs.iter().filter(|p| p.p_type == PT_LOAD).count();
    let wx_clean = phdrs.iter().filter(|p| p.p_type == PT_LOAD).all(|p| (p.p_flags & (PF_W | PF_X)) != (PF_W | PF_X));
    let has_nx_stack = phdrs.iter().any(|p| p.p_type == PT_GNU_STACK && (p.p_flags & PF_X) == 0);
    let has_relro = phdrs.iter().any(|p| p.p_type == PT_GNU_RELRO);
    let has_interp = phdrs.iter().any(|p| p.p_type == PT_INTERP);
    let rel_wx_clean = shdrs.iter().all(|s| (s.sh_flags & (SHF_WRITE | SHF_EXECINSTR)) != (SHF_WRITE | SHF_EXECINSTR));
    let has_gnu_stack_section = shdrs.iter().any(|s| sec_name(s) == ".note.GNU-stack" && (s.sh_flags & SHF_EXECINSTR) == 0);

    if deep_error != 0 {
        return ElfReport {
            size: bytes.len(),
            sha256,
            base_error,
            deep_error,
            header: Some(header),
            pt_load_count,
            wx_clean,
            has_nx_stack,
            has_gnu_stack_section,
            rel_wx_clean,
            has_relro,
            has_interp,
            is_static_pie: false,
            symbols_count: 0,
            relas_count: 0,
            dynamic_count: 0,
            notes_count: 0,
            groups_count: 0,
            defined_globals: Vec::new(),
            undefined_globals: Vec::new(),
            functions: Vec::new(),
            notes: Vec::new(),
            has_heather_note: false,
            heather_contract: None,
            heather_proof_receipt: None,
        };
    }

    // Layer-2 counts and dynamic entries (mirroring `lib/native/elf/parse.hthr`).
    let mut symbols_count = 0u64;
    let mut relas_count = 0u64;
    let mut groups_count = 0u64;
    for s in &shdrs {
        match s.sh_type {
            SHT_SYMTAB | SHT_DYNSYM if s.sh_entsize >= 24 => symbols_count += s.sh_size / s.sh_entsize,
            SHT_RELA if s.sh_entsize >= 24 => relas_count += s.sh_size / s.sh_entsize,
            SHT_GROUP => groups_count += 1,
            _ => {}
        }
    }

    // Dynamic entries (`PT_DYNAMIC` preferred over `SHT_DYNAMIC`, stopping at and including `DT_NULL`).
    let dyn_entries = {
        let mut out = Vec::new();
        let mut found_pt = false;
        for p in &phdrs {
            if p.p_type == PT_DYNAMIC {
                found_pt = true;
                let count = p.p_filesz / 16;
                for i in 0..count {
                    let off = (p.p_offset + i * 16) as usize;
                    let d_tag = u64_le(bytes, off);
                    let d_val = u64_le(bytes, off + 8);
                    out.push((d_tag, d_val));
                    if d_tag == DT_NULL { break; }
                }
                break;
            }
        }
        if !found_pt {
            for s in &shdrs {
                if s.sh_type == SHT_DYNAMIC && s.sh_entsize >= 16 {
                    let count = s.sh_size / s.sh_entsize;
                    for i in 0..count {
                        let off = (s.sh_offset + i * s.sh_entsize) as usize;
                        let d_tag = u64_le(bytes, off);
                        let d_val = u64_le(bytes, off + 8);
                        out.push((d_tag, d_val));
                        if d_tag == DT_NULL { break; }
                    }
                    break;
                }
            }
        }
        out
    };
    let dynamic_count = dyn_entries.len() as u64;
    let has_df1_pie = dyn_entries.iter().any(|&(tag, val)| tag == DT_FLAGS_1 && (val & DF_1_PIE) != 0);
    let is_static_pie = header.e_type == ET_DYN && !has_interp && has_df1_pie;

    // Notes: `SHT_NOTE` takes precedence over `PT_NOTE` (matching `count_notes_u64` & `readelf -n`).
    let mut notes = Vec::new();
    let has_sht_note = shdrs.iter().any(|s| s.sh_type == SHT_NOTE);
    if has_sht_note {
        for s in &shdrs {
            if s.sh_type == SHT_NOTE
                && let Some(mut chunk) = decode_note_region(bytes, s.sh_offset, s.sh_size, s.sh_addralign, "SHT_NOTE")
            {
                notes.append(&mut chunk);
            }
        }
    } else {
        for p in &phdrs {
            if p.p_type == PT_NOTE
                && let Some(mut chunk) = decode_note_segment(bytes, p.p_offset, p.p_filesz, p.p_align)
            {
                notes.append(&mut chunk);
            }
        }
    }
    let notes_count = notes.len() as u64;

    let mut has_heather_note = false;
    let mut heather_contract = None;
    let mut heather_proof_receipt = None;
    for note in &notes {
        if note.name_raw == HEATHER_NOTE_NAME {
            has_heather_note = true;
            if note.kind == NT_HEATHER_CONTRACT && heather_contract.is_none() {
                heather_contract = parse_heather_contract(&note.desc);
            } else if note.kind == NT_HEATHER_PROOF && heather_proof_receipt.is_none() {
                heather_proof_receipt = std::str::from_utf8(&note.desc).ok().map(str::to_string);
            }
        }
    }

    // Build per-section relocation index for symbol inspection & Track #3 auditing.
    let symtab_idx = shdrs.iter().position(|s| s.sh_type == SHT_SYMTAB)
        .or_else(|| shdrs.iter().position(|s| s.sh_type == SHT_DYNSYM));
    let mut defined_globals = Vec::new();
    let mut undefined_globals = Vec::new();
    let mut functions = Vec::new();

    if let Some(st_idx) = symtab_idx {
        let symtab = &shdrs[st_idx];
        let strtab = &shdrs[symtab.sh_link as usize];
        let str_slice = &bytes[strtab.sh_offset as usize..(strtab.sh_offset + strtab.sh_size) as usize];
        let shndx_table: Option<Vec<u32>> = shdrs.iter()
            .find(|s| s.sh_type == SHT_SYMTAB_SHNDX && s.sh_link as usize == st_idx)
            .map(|s| {
                let count = (s.sh_size / 4) as usize;
                (0..count).map(|i| u32_le(bytes, s.sh_offset as usize + i * 4)).collect()
            });

        let sym_count = (symtab.sh_size / symtab.sh_entsize) as usize;
        let mut sym_names = Vec::with_capacity(sym_count);
        for i in 0..sym_count {
            let off = (symtab.sh_offset + i as u64 * symtab.sh_entsize) as usize;
            let st_name = u32_le(bytes, off) as usize;
            sym_names.push(cstr_at(str_slice, st_name).unwrap_or_default());
        }

        // Collect relocations targeting each section from `SHT_RELA` sections linked to `st_idx`.
        let mut relas_by_sec: BTreeMap<u32, Vec<FuncRela>> = BTreeMap::new();
        for s in &shdrs {
            if s.sh_type == SHT_RELA && s.sh_entsize >= 24 && (s.sh_link == 0 || s.sh_link as usize == st_idx) {
                let count = (s.sh_size / s.sh_entsize) as usize;
                let entry = relas_by_sec.entry(s.sh_info).or_default();
                for i in 0..count {
                    let off = (s.sh_offset + i as u64 * s.sh_entsize) as usize;
                    let r_offset = u64_le(bytes, off);
                    let r_type = u32_le(bytes, off + 8);
                    let r_sym = u32_le(bytes, off + 12) as usize;
                    let symbol = sym_names.get(r_sym).cloned().unwrap_or_else(|| format!("sym#{r_sym}"));
                    entry.push(FuncRela { r_offset, r_type, symbol });
                }
            }
        }

        for (i, name) in sym_names.iter().enumerate().take(sym_count).skip(1) {
            let off = (symtab.sh_offset + i as u64 * symtab.sh_entsize) as usize;
            let st_info = bytes[off + 4];
            let bind = st_info >> 4;
            let st_type = st_info & 0x0f;
            let raw_shndx = u16_le(bytes, off + 6);
            let sec_idx = if raw_shndx == SHN_XINDEX {
                shndx_table.as_ref().and_then(|t| t.get(i).copied()).unwrap_or(0)
            } else {
                raw_shndx as u32
            };
            let st_value = u64_le(bytes, off + 8);
            let st_size = u64_le(bytes, off + 16);

            if !name.is_empty() && (bind == STB_GLOBAL || bind == STB_WEAK) {
                if raw_shndx == SHN_UNDEF {
                    undefined_globals.push(name.clone());
                } else {
                    defined_globals.push(name.clone());
                }
            }

            // Collect defined `STT_FUNC` symbols in loaded executable sections for Track #3 auditing.
            if st_type == STT_FUNC && raw_shndx != SHN_UNDEF && st_size > 0 && !name.is_empty()
                && let Some(sec) = shdrs.get(sec_idx as usize)
                && sec.sh_type != SHT_NOBITS
                && (sec.sh_flags & (SHF_ALLOC | SHF_EXECINSTR)) == (SHF_ALLOC | SHF_EXECINSTR)
                && range_fits(st_value, st_size, sec.sh_size)
                && range_fits(sec.sh_offset + st_value, st_size, bytes.len() as u64)
            {
                let start = (sec.sh_offset + st_value) as usize;
                let end = start + st_size as usize;
                let relocations = relas_by_sec
                    .get(&sec_idx)
                    .map(|rs| {
                        rs.iter()
                            .filter(|r| r.r_offset >= st_value && r.r_offset < st_value + st_size)
                            .cloned()
                            .collect()
                    })
                    .unwrap_or_default();
                functions.push(FuncSymbol {
                    name: name.clone(),
                    section_name: sec_name(sec),
                    st_value,
                    st_size,
                    bytes: bytes[start..end].to_vec(),
                    relocations,
                });
            }
        }
    }

    ElfReport {
        size: bytes.len(),
        sha256,
        base_error,
        deep_error,
        header: Some(header),
        pt_load_count,
        wx_clean,
        has_nx_stack,
        has_gnu_stack_section,
        rel_wx_clean,
        has_relro,
        has_interp,
        is_static_pie,
        symbols_count,
        relas_count,
        dynamic_count,
        notes_count,
        groups_count,
        defined_globals,
        undefined_globals,
        functions,
        notes,
        has_heather_note,
        heather_contract,
        heather_proof_receipt,
    }
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.starts_with(AR_MAGIC)
}

pub fn inspect_archive(bytes: &[u8]) -> Result<ArchiveReport, String> {
    if !is_archive(bytes) {
        return Err("missing Unix archive magic `!<arch>\\n`".into());
    }
    let sha256 = sha256_hex(bytes);
    let mut pos = AR_MAGIC.len();
    let mut symtab_entries: Vec<(u64, String)> = Vec::new();
    let mut longtab: Vec<u8> = Vec::new();
    let mut members = Vec::new();

    while pos < bytes.len() {
        if pos + 60 > bytes.len() {
            return Err(format!("truncated archive member header at offset {pos}"));
        }
        let hdr = &bytes[pos..pos + 60];
        if &hdr[58..60] != b"`\n" {
            return Err(format!("invalid archive header trailer at offset {pos}"));
        }
        let raw_name = &hdr[0..16];
        let size_str = std::str::from_utf8(&hdr[48..58])
            .map_err(|_| format!("non-UTF-8 member size at offset {pos}"))?
            .trim();
        let size: usize = size_str
            .parse()
            .map_err(|_| format!("invalid archive member size `{size_str}` at offset {pos}"))?;
        let body_start = pos + 60;
        let body_end = body_start.checked_add(size).ok_or("archive member size overflow")?;
        if body_end > bytes.len() {
            return Err(format!("archive member at offset {pos} extends past end of file"));
        }
        let body = &bytes[body_start..body_end];
        let header_offset = pos as u64;

        if raw_name == b"/               " {
            if body.len() < 4 {
                return Err("archive `/` symbol table shorter than 4 bytes".into());
            }
            let count = u32::from_be_bytes([body[0], body[1], body[2], body[3]]) as usize;
            let offsets_end = 4usize.checked_add(count.checked_mul(4).ok_or("symtab overflow")?)
                .ok_or("symtab overflow")?;
            if offsets_end > body.len() {
                return Err("archive `/` symbol table truncated in offset array".into());
            }
            let mut offsets = Vec::with_capacity(count);
            for i in 0..count {
                let off = 4 + i * 4;
                offsets.push(u32::from_be_bytes([body[off], body[off + 1], body[off + 2], body[off + 3]]) as u64);
            }
            let mut cursor = offsets_end;
            for off in offsets {
                let rest = body.get(cursor..).ok_or("archive `/` symbol table truncated in names")?;
                let nul = rest.iter().position(|&b| b == 0)
                    .ok_or("archive `/` symbol name missing NUL terminator")?;
                let name = String::from_utf8_lossy(&rest[..nul]).into_owned();
                symtab_entries.push((off, name));
                cursor += nul + 1;
            }
        } else if raw_name == b"//              " {
            longtab = body.to_vec();
        } else {
            let name = if let Some(rest) = raw_name.strip_prefix(b"/") {
                let s = std::str::from_utf8(rest).unwrap_or("").trim();
                let off: usize = s.parse()
                    .map_err(|_| format!("invalid long-name offset `/{s}` at offset {pos}"))?;
                let slice = longtab.get(off..)
                    .ok_or_else(|| format!("long-name offset `/{off}` out of bounds"))?;
                let end = slice.iter().position(|&b| b == b'/' || b == b'\n').unwrap_or(slice.len());
                String::from_utf8_lossy(&slice[..end]).into_owned()
            } else {
                let s = String::from_utf8_lossy(raw_name);
                let trimmed = s.trim_end_matches(' ');
                trimmed.strip_suffix('/').unwrap_or(trimmed).to_string()
            };
            members.push(ArchiveMemberReport {
                name,
                header_offset,
                size,
                elf: inspect_elf(body),
            });
        }

        pos = body_end + (size % 2);
    }

    // Verify `/` symbol table soundness against parsed ELF members.
    let mut symtab_issues = Vec::new();
    for (off, sym) in &symtab_entries {
        match members.iter().find(|m| m.header_offset == *off) {
            None => symtab_issues.push(format!("symbol `{sym}` points to unknown member offset {off}")),
            Some(m) if m.elf.deep_error != 0 => symtab_issues.push(format!(
                "symbol `{sym}` points to invalid ELF member `{}` ({})",
                m.name,
                error_name(m.elf.deep_error)
            )),
            Some(m) if !m.elf.defined_globals.iter().any(|g| g == sym) => symtab_issues.push(format!(
                "symbol `{sym}` is not a defined global symbol of member `{}`",
                m.name
            )),
            Some(_) => {}
        }
    }

    Ok(ArchiveReport {
        size: bytes.len(),
        sha256,
        symtab_entries: symtab_entries.len(),
        symtab_sound: symtab_issues.is_empty(),
        symtab_issues,
        members,
    })
}
