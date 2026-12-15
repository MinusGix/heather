//! `heather obj sim` (`heather sim-obj`):
//! Rung 3 Phase B full mechanistic `M_full(θ)` x86-64 execution + timing
//! simulator, multi-counter hardware validator (`--validate`), and residual
//! profile fitter (`--fit-out`) (docs/native/performance-models-design.md §3–4, §7).
//!
//! Zero `unsafe` Rust: executes real ELF64 x86-64 functions (both Heather
//! `owned fn` `.o` files and GCC/Clang `-O3` `.o` files) over concrete inputs
//! while driving an out-of-order timing core with:
//!   - ROB circular retirement window + front-end issue width
//!   - Per-port execution reservations (ALU, Load AGU, Store, Branch, MUL, DIV)
//!   - Zero idioms, MOV elimination, and CMP/TEST+Jcc macro-fusion
//!   - Store Queue + PC-indexed Predictive Store Forwarding (PSF) + STLF + 4K alias
//!   - Multi-level set-associative LRU caches (L1D / L2 / L3 / DRAM) + MSHRs (MLP)
//!   - Two-level LRU dTLB + PC-indexed hardware stride prefetcher
//!   - Tournament Bimodal/GShare branch predictor + speculative OoO dispatch & flush

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::color;
use crate::perf_obj::CoreProfile;

const USAGE: &str = "usage: heather obj sim <file.o> [symbol] [--workload <eytzinger:N|eytzinger-sweep|stree:N|stree-sweep|sparse:CAP|uf:N|swiss:CAP|swiss-miss:CAP|rh:CAP|rh-miss:CAP|scan:LEN>] [--queries <n>] [--cpu <name>] [--profile-file <path.json>] [--compare <other.o>] [--compare-symbol <sym>] [--validate] [--fit-out <fitted.json>] [--hotspots] [--json]";

// ===========================================================================
// 1. Full Microarchitecture Profile `θ_full` (extending `CoreProfile`)

#[derive(Clone, Debug)]
pub(crate) struct FullProfile {
    pub(crate) core: CoreProfile,
    pub(crate) l1_sets: usize,
    pub(crate) l1_ways: usize,
    pub(crate) l2_sets: usize,
    pub(crate) l2_ways: usize,
    pub(crate) l3_sets: usize,
    pub(crate) l3_ways: usize,
    pub(crate) l1_mshrs: usize,
    pub(crate) dtlb_l1_entries: usize,
    pub(crate) dtlb_l2_entries: usize,
    pub(crate) dtlb_l2_lat: u64,
    pub(crate) dtlb_miss_lat: u64,
    pub(crate) store_queue_size: usize,
    pub(crate) psf_entries: usize,
    pub(crate) stlf_psf_lat: u64,
    pub(crate) stlf_4k_alias_lat: u64,
    pub(crate) split_access_lat: u64,
    pub(crate) prefetch_threshold: u8,
    pub(crate) prefetch_depth: usize,
    pub(crate) macro_fusion: bool,
    pub(crate) bp_gshare_bits: usize,
}

impl FullProfile {
    pub(crate) fn from_core(core: CoreProfile) -> Self {
        let lower = core.name.to_ascii_lowercase();
        let is_intel_big = lower.contains("alderlake")
            || lower.contains("golden")
            || lower.contains("sapphire")
            || lower.contains("icelake");
        let is_skylake = lower.contains("skylake");
        let is_zen4 = lower.contains("zen4");

        let (l1_sets, l1_ways) = if is_intel_big { (64, 12) } else { (64, 8) }; // 48 KiB vs 32 KiB
        let (l2_sets, l2_ways) = if is_zen4 {
            (2048, 8) // 1 MiB
        } else if is_intel_big {
            (2048, 10) // 1.25 MiB
        } else if is_skylake {
            (1024, 4) // 256 KiB
        } else {
            (1024, 8) // Zen 2/3: 512 KiB
        };
        let (l3_sets, l3_ways) = (32768, 16); // 32 MiB default (Ryzen 7 5700X exact)
        let l1_mshrs = if is_skylake { 12 } else if is_intel_big { 16 } else { 22 };
        let psf_entries = if is_skylake { 0 } else { 16 };
        let store_queue_size = if is_skylake { 42 } else if is_intel_big { 72 } else { 64 };
        let split_access_lat = if lower == "unit" { 1 } else if is_skylake { 4 } else { 3 };

        Self {
            core,
            l1_sets,
            l1_ways,
            l2_sets,
            l2_ways,
            l3_sets,
            l3_ways,
            l1_mshrs,
            dtlb_l1_entries: 64,
            dtlb_l2_entries: 2048,
            dtlb_l2_lat: 7,
            dtlb_miss_lat: 32,
            store_queue_size,
            psf_entries,
            stlf_psf_lat: 4,
            stlf_4k_alias_lat: 14,
            split_access_lat,
            prefetch_threshold: 2,
            prefetch_depth: 4,
            macro_fusion: true,
            bp_gshare_bits: 14,
        }
    }

    pub(crate) fn apply_extra_json(mut self, text: &str) -> Self {
        // Parse any extended M_full fields present alongside CoreProfile JSON keys.
        let inner = text.trim().trim_start_matches('{').trim_end_matches('}');
        let mut depth = 0i32;
        let mut in_str = false;
        let mut esc = false;
        let mut start = 0usize;
        let bytes = inner.as_bytes();
        let mut parts = Vec::new();
        for (i, &b) in bytes.iter().enumerate() {
            if in_str {
                if esc { esc = false; }
                else if b == b'\\' { esc = true; }
                else if b == b'"' { in_str = false; }
                continue;
            }
            match b {
                b'"' => in_str = true,
                b'{' | b'[' => depth += 1,
                b'}' | b']' => depth -= 1,
                b',' if depth == 0 => {
                    parts.push(&inner[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
        if start < inner.len() { parts.push(&inner[start..]); }
        for part in parts {
            let Some((k, v)) = part.split_once(':') else { continue };
            let key = k.trim().trim_matches('"');
            let val = v.trim();
            let parse_u64 = || val.parse::<u64>().ok().or_else(|| val.parse::<f64>().ok().map(|f| f.round().max(0.0) as u64));
            match key {
                "l1_sets" => if let Some(n) = parse_u64() { self.l1_sets = (n as usize).max(1); },
                "l1_ways" => if let Some(n) = parse_u64() { self.l1_ways = (n as usize).max(1); },
                "l2_sets" => if let Some(n) = parse_u64() { self.l2_sets = (n as usize).max(1); },
                "l2_ways" => if let Some(n) = parse_u64() { self.l2_ways = (n as usize).max(1); },
                "l3_sets" => if let Some(n) = parse_u64() { self.l3_sets = (n as usize).max(1); },
                "l3_ways" => if let Some(n) = parse_u64() { self.l3_ways = (n as usize).max(1); },
                "l1_mshrs" => if let Some(n) = parse_u64() { self.l1_mshrs = (n as usize).max(1); },
                "dtlb_l1_entries" => if let Some(n) = parse_u64() { self.dtlb_l1_entries = (n as usize).max(1); },
                "dtlb_l2_entries" => if let Some(n) = parse_u64() { self.dtlb_l2_entries = (n as usize).max(1); },
                "dtlb_l2_lat" => if let Some(n) = parse_u64() { self.dtlb_l2_lat = n; },
                "dtlb_miss_lat" => if let Some(n) = parse_u64() { self.dtlb_miss_lat = n; },
                "store_queue_size" => if let Some(n) = parse_u64() { self.store_queue_size = (n as usize).max(4); },
                "psf_entries" => if let Some(n) = parse_u64() { self.psf_entries = n as usize; },
                "stlf_psf_lat" => if let Some(n) = parse_u64() { self.stlf_psf_lat = n; },
                "stlf_4k_alias_lat" => if let Some(n) = parse_u64() { self.stlf_4k_alias_lat = n; },
                "split_access_lat" => if let Some(n) = parse_u64() { self.split_access_lat = n; },
                "prefetch_threshold" => if let Some(n) = parse_u64() { self.prefetch_threshold = (n as u8).max(1); },
                "prefetch_depth" => if let Some(n) = parse_u64() { self.prefetch_depth = n as usize; },
                "macro_fusion" => if val == "true" { self.macro_fusion = true; } else if val == "false" { self.macro_fusion = false; },
                "bp_gshare_bits" => if let Some(n) = parse_u64() { self.bp_gshare_bits = (n as usize).clamp(6, 18); },
                _ => {}
            }
        }
        self
    }

    pub(crate) fn to_json(&self) -> String {
        let c = &self.core;
        let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
        format!(
r#"{{
  "name": "{}",
  "issue_width": {},
  "rob_size": {},
  "alu_pipes": {},
  "agu_load_pipes": {},
  "store_pipes": {},
  "branch_pipes": {},
  "mul_pipes": {},
  "fetch_window_bytes": {},
  "alu_lat": {},
  "lea_simple_lat": {},
  "lea_complex_lat": {},
  "shift_lat": {},
  "shift_cl_lat": {},
  "mul_lat": {},
  "div_lat": {},
  "popcnt_lat": {},
  "tzcnt_lat": {},
  "lzcnt_lat": {},
  "bswap_lat": {},
  "bswap_uops": {},
  "cmov_lat": {},
  "cmov_uops": {},
  "setcc_lat": {},
  "setcc_uops": {},
  "mov_elim": {},
  "load_l1_lat": {},
  "load_l2_lat": {},
  "load_l3_lat": {},
  "dram_lat": {},
  "store_lat": {},
  "stlf_fast_lat": {},
  "branch_mispredict_cost": {},
  "l1_sets": {},
  "l1_ways": {},
  "l2_sets": {},
  "l2_ways": {},
  "l3_sets": {},
  "l3_ways": {},
  "l1_mshrs": {},
  "dtlb_l1_entries": {},
  "dtlb_l2_entries": {},
  "dtlb_l2_lat": {},
  "dtlb_miss_lat": {},
  "store_queue_size": {},
  "psf_entries": {},
  "stlf_psf_lat": {},
  "stlf_4k_alias_lat": {},
  "split_access_lat": {},
  "prefetch_threshold": {},
  "prefetch_depth": {},
  "macro_fusion": {},
  "bp_gshare_bits": {}
}}
"#,
            esc(&c.name), c.issue_width, c.rob_size, c.alu_pipes, c.agu_load_pipes,
            c.store_pipes, c.branch_pipes, c.mul_pipes, c.fetch_window_bytes,
            c.alu_lat, c.lea_simple_lat, c.lea_complex_lat, c.shift_lat, c.shift_cl_lat,
            c.mul_lat, c.div_lat, c.popcnt_lat, c.tzcnt_lat, c.lzcnt_lat,
            c.bswap_lat, c.bswap_uops, c.cmov_lat, c.cmov_uops, c.setcc_lat, c.setcc_uops,
            c.mov_elim, c.load_l1_lat, c.load_l2_lat, c.load_l3_lat, c.dram_lat,
            c.store_lat, c.stlf_fast_lat, c.branch_mispredict_cost,
            self.l1_sets, self.l1_ways, self.l2_sets, self.l2_ways, self.l3_sets, self.l3_ways,
            self.l1_mshrs, self.dtlb_l1_entries, self.dtlb_l2_entries, self.dtlb_l2_lat, self.dtlb_miss_lat,
            self.store_queue_size, self.psf_entries, self.stlf_psf_lat, self.stlf_4k_alias_lat,
            self.split_access_lat, self.prefetch_threshold, self.prefetch_depth, self.macro_fusion, self.bp_gshare_bits
        )
    }
}

// ===========================================================================
// 2. Minimal ELF64 Function Loader (zero `unsafe`)

#[derive(Clone, Debug)]
struct ElfFunc {
    name: String,
    code: Vec<u8>,
}

fn r16(b: &[u8], o: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(o..o + 2)?.try_into().ok()?))
}
fn r32(b: &[u8], o: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(o..o + 4)?.try_into().ok()?))
}
fn r64(b: &[u8], o: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(o..o + 8)?.try_into().ok()?))
}
fn cstr(tab: &[u8], off: usize) -> String {
    let slice = tab.get(off..).unwrap_or(&[]);
    let end = slice.iter().position(|&c| c == 0).unwrap_or(slice.len());
    String::from_utf8_lossy(&slice[..end]).into_owned()
}

fn load_elf_func(path: &Path, wanted: Option<&str>) -> Result<ElfFunc, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("reading `{}`: {e}", path.display()))?;
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return Err(format!("`{}` is not a little-endian ELF64 file", path.display()));
    }
    let shoff = r64(&bytes, 40).ok_or("truncated ELF header")? as usize;
    let shentsize = r16(&bytes, 58).ok_or("truncated ELF header")? as usize;
    let shnum = r16(&bytes, 60).ok_or("truncated ELF header")? as usize;

    struct Shdr { ty: u32, offset: usize, size: usize, link: usize, entsize: usize }
    let mut shdrs = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let base = shoff + i * shentsize;
        shdrs.push(Shdr {
            ty: r32(&bytes, base + 4).ok_or("truncated shdr")?,
            offset: r64(&bytes, base + 24).ok_or("truncated shdr")? as usize,
            size: r64(&bytes, base + 32).ok_or("truncated shdr")? as usize,
            link: r32(&bytes, base + 40).ok_or("truncated shdr")? as usize,
            entsize: r64(&bytes, base + 56).ok_or("truncated shdr")? as usize,
        });
    }

    let mut funcs = Vec::new();
    for sh in &shdrs {
        if sh.ty != 2 || sh.entsize < 24 { continue; } // SHT_SYMTAB
        let strtab = shdrs.get(sh.link).and_then(|s| bytes.get(s.offset..s.offset + s.size)).unwrap_or(&[]);
        let count = sh.size / sh.entsize;
        for i in 0..count {
            let e = sh.offset + i * sh.entsize;
            let st_name = r32(&bytes, e).unwrap_or(0) as usize;
            let st_info = *bytes.get(e + 4).unwrap_or(&0);
            let st_shndx = r16(&bytes, e + 6).unwrap_or(0) as usize;
            let st_value = r64(&bytes, e + 8).unwrap_or(0) as usize;
            let st_size = r64(&bytes, e + 16).unwrap_or(0) as usize;
            let st_type = st_info & 0xf;
            if st_type != 2 || st_shndx == 0 || st_shndx >= shdrs.len() || st_size == 0 {
                continue;
            }
            let name = cstr(strtab, st_name);
            let sec = &shdrs[st_shndx];
            if let Some(code) = bytes.get(sec.offset + st_value..sec.offset + st_value + st_size) {
                funcs.push(ElfFunc { name, code: code.to_vec() });
            }
        }
    }

    if let Some(sym) = wanted {
        funcs.into_iter().find(|f| f.name == sym)
            .ok_or_else(|| format!("symbol `{sym}` not found in `{}`", path.display()))
    } else {
        funcs.into_iter().next()
            .ok_or_else(|| format!("no function symbols found in `{}`", path.display()))
    }
}

// ===========================================================================
// 3. Concrete x86-64 ISA Representation & Decoder (Heather + GCC -O3)

const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RSP: u8 = 4;
const RSI: u8 = 6;
const RDI: u8 = 7;
const R8: u8 = 8;
const R9: u8 = 9;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MemAddr {
    base: Option<u8>,
    index: Option<u8>,
    scale: u8, // 0..=3 -> shift left
    disp: i64,
    rip_rel: bool,
}

impl MemAddr {
    fn is_complex(&self) -> bool {
        self.index.is_some() && (self.scale > 0 || self.base.is_some())
    }
    /// Zen 3 AGU fast-path handles `[base + disp]` in 4 cycles; scaled indexed
    /// addressing `[base + idx*scale]` or 3-component `[base + idx + disp]` adds +1 AGU cycle.
    fn has_agu_extra(&self) -> bool {
        self.index.is_some() && (self.scale > 0 || (self.base.is_some() && self.disp != 0))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AluOp { Add, Sub, And, Or, Xor, Cmp, Test, Adc, Sbb }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ShiftOp { Shl, Shr, Sar, Rol, Ror }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BitOp { Tzcnt, Lzcnt, Popcnt, Bsf, Bsr }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OpKind {
    Nop,
    MovRR { dst: u8, src: u8, w: u8 },
    MovRI { dst: u8, imm: u64, w: u8 },
    MovRM { dst: u8, mem: MemAddr, w: u8 },
    MovMR { mem: MemAddr, src: u8, w: u8 },
    MovMI { mem: MemAddr, imm: u64, w: u8 },
    MovZxR { dst: u8, src: u8, src_w: u8 },
    MovZxM { dst: u8, mem: MemAddr, src_w: u8 },
    MovSxR { dst: u8, src: u8, src_w: u8, dst_w: u8 },
    MovSxM { dst: u8, mem: MemAddr, src_w: u8, dst_w: u8 },
    Lea { dst: u8, mem: MemAddr, w: u8 },
    PushR { src: u8 },
    PushM { mem: MemAddr },
    PopR { dst: u8 },
    AluRR { op: AluOp, dst: u8, src: u8, w: u8 },
    AluRI { op: AluOp, dst: u8, imm: i64, w: u8 },
    AluRM { op: AluOp, dst: u8, mem: MemAddr, w: u8 },
    AluMR { op: AluOp, mem: MemAddr, src: u8, w: u8 },
    AluMI { op: AluOp, mem: MemAddr, imm: i64, w: u8 },
    IncR { dst: u8, w: u8 },
    DecR { dst: u8, w: u8 },
    NegR { dst: u8, w: u8 },
    NotR { dst: u8, w: u8 },
    ShiftI { op: ShiftOp, dst: u8, imm: u8, w: u8 },
    ShiftCl { op: ShiftOp, dst: u8, w: u8 },
    ShiftVex { op: ShiftOp, dst: u8, src: u8, cnt: u8, w: u8 }, // shrx/shlx/sarx
    ImulRR { dst: u8, src: u8, w: u8 },
    ImulRRI { dst: u8, src: u8, imm: i64, w: u8 },
    ImulRM { dst: u8, mem: MemAddr, w: u8 },
    Mul1 { src: u8, w: u8 },
    Div1 { src: u8, w: u8, signed: bool },
    BitCountR { op: BitOp, dst: u8, src: u8, w: u8 },
    BitCountM { op: BitOp, dst: u8, mem: MemAddr, w: u8 },
    Bswap { dst: u8, w: u8 },
    CmovRR { cc: u8, dst: u8, src: u8, w: u8 },
    CmovRM { cc: u8, dst: u8, mem: MemAddr, w: u8 },
    SetccR { cc: u8, dst: u8 },
    Jcc { cc: u8, target: usize },
    Jmp { target: usize },
    CallRel { target: usize },
    Ret,
    Prefetch { mem: MemAddr },
    Cqo { w: u8 },
}

#[derive(Clone, Debug)]
struct DecodedInst {
    offset: usize,
    len: usize,
    kind: OpKind,
    mnemonic: &'static str,
}

#[derive(Clone, Copy)]
struct ModRM {
    len: usize,
    is_reg: bool,
    rm_reg: u8,
    reg_field: u8,
    mem: MemAddr,
}

fn parse_modrm(b: &[u8], rex_r: u8, rex_x: u8, rex_b: u8) -> Option<ModRM> {
    let m = *b.first()?;
    let md = m >> 6;
    let reg_field = ((m >> 3) & 7) | (rex_r << 3);
    let rm = m & 7;
    if md == 3 {
        return Some(ModRM {
            len: 1,
            is_reg: true,
            rm_reg: rm | (rex_b << 3),
            reg_field,
            mem: MemAddr { base: None, index: None, scale: 0, disp: 0, rip_rel: false },
        });
    }
    let mut len = 1usize;
    let mut base = None;
    let mut index = None;
    let mut scale = 0u8;
    let mut disp = 0i64;
    let mut rip_rel = false;
    if rm == 4 {
        let sib = *b.get(1)?;
        len += 1;
        scale = sib >> 6;
        let idx = ((sib >> 3) & 7) | (rex_x << 3);
        if idx != 4 { index = Some(idx); }
        let bl = sib & 7;
        if md == 0 && bl == 5 {
            disp = i32::from_le_bytes(b.get(len..len + 4)?.try_into().ok()?) as i64;
            len += 4;
        } else {
            base = Some(bl | (rex_b << 3));
        }
    } else if md == 0 && rm == 5 {
        disp = i32::from_le_bytes(b.get(len..len + 4)?.try_into().ok()?) as i64;
        len += 4;
        rip_rel = true;
    } else {
        base = Some(rm | (rex_b << 3));
    }
    if md == 1 {
        disp = (*b.get(len)? as i8) as i64;
        len += 1;
    } else if md == 2 {
        disp = i32::from_le_bytes(b.get(len..len + 4)?.try_into().ok()?) as i64;
        len += 4;
    }
    Some(ModRM {
        len,
        is_reg: false,
        rm_reg: 0,
        reg_field,
        mem: MemAddr { base, index, scale, disp, rip_rel },
    })
}

fn read_i8(b: &[u8], o: usize) -> Option<i64> { Some((*b.get(o)? as i8) as i64) }
fn read_i32(b: &[u8], o: usize) -> Option<i64> {
    Some(i32::from_le_bytes(b.get(o..o + 4)?.try_into().ok()?) as i64)
}
fn read_u64_le(b: &[u8], o: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(o..o + 8)?.try_into().ok()?))
}
fn rel_tgt(off: usize, len: usize, rel: i64) -> usize {
    (off as isize + len as isize + rel as isize).max(0) as usize
}

fn decode_one(code: &[u8], offset: usize) -> Result<DecodedInst, String> {
    let b = &code[offset..];
    let mut i = 0usize;
    let mut has_66 = false;
    let mut has_f2 = false;
    let mut has_f3 = false;

    // Legacy prefixes
    while i < b.len() {
        match b[i] {
            0x66 => { has_66 = true; i += 1; }
            0xF2 => { has_f2 = true; i += 1; }
            0xF3 => { has_f3 = true; i += 1; }
            0x2E | 0x3E | 0x26 | 0x36 | 0x64 | 0x65 => { i += 1; }
            _ => break,
        }
    }
    if i >= b.len() { return Err(format!("truncated prefix at 0x{offset:x}")); }

    // VEX 3-byte (0xC4) for BMI2 SHRX/SHLX/SARX emitted by GCC -march=znver3
    if b[i] == 0xC4 && i + 4 < b.len() {
        let p1 = b[i + 1];
        let p2 = b[i + 2];
        let op = b[i + 3];
        let rex_r = ((p1 >> 7) ^ 1) & 1;
        let rex_x = ((p1 >> 6) ^ 1) & 1;
        let rex_b = ((p1 >> 5) ^ 1) & 1;
        let map = p1 & 0x1F;
        let w = if (p2 & 0x80) != 0 { 8 } else { 4 };
        let vvvv = ((!p2) >> 3) & 0xF;
        let pp = p2 & 3;
        if map == 2 && op == 0xF7 {
            let m = parse_modrm(&b[i + 4..], rex_r, rex_x, rex_b)
                .ok_or_else(|| format!("bad VEX modrm at 0x{offset:x}"))?;
            if m.is_reg {
                let (sop, mn) = match pp {
                    1 => (ShiftOp::Shl, "shlx"),
                    2 => (ShiftOp::Sar, "sarx"),
                    3 => (ShiftOp::Shr, "shrx"),
                    _ => return Err(format!("unsupported VEX 0xF7 pp={pp} at 0x{offset:x}")),
                };
                return Ok(DecodedInst {
                    offset,
                    len: i + 4 + m.len,
                    kind: OpKind::ShiftVex { op: sop, dst: m.reg_field, src: m.rm_reg, cnt: vvvv, w },
                    mnemonic: mn,
                });
            }
        }
        return Err(format!("unsupported VEX opcode 0x{op:02x} at 0x{offset:x}"));
    }

    // REX prefix
    let mut rex_w = 0u8;
    let mut rex_r = 0u8;
    let mut rex_x = 0u8;
    let mut rex_b = 0u8;
    if (b[i] & 0xF0) == 0x40 {
        let rex = b[i];
        rex_w = (rex >> 3) & 1;
        rex_r = (rex >> 2) & 1;
        rex_x = (rex >> 1) & 1;
        rex_b = rex & 1;
        i += 1;
    }
    if i >= b.len() { return Err(format!("truncated REX at 0x{offset:x}")); }

    let w_def: u8 = if rex_w != 0 { 8 } else if has_66 { 2 } else { 4 };
    let op = b[i];
    i += 1;

    // 2-byte escape 0x0F
    if op == 0x0F {
        let op2 = *b.get(i).ok_or_else(|| format!("truncated 0F at 0x{offset:x}"))?;
        i += 1;
        // ENDBR64 (F3 0F 1E FA)
        if has_f3 && op2 == 0x1E && b.get(i) == Some(&0xFA) {
            return Ok(DecodedInst { offset, len: i + 1, kind: OpKind::Nop, mnemonic: "endbr64" });
        }
        // Multi-byte NOP (0F 1F /0)
        if op2 == 0x1F {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad 0F 1F")?;
            return Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::Nop, mnemonic: "nop" });
        }
        // PREFETCH (0F 18 /0..3) and hint NOP (0F 18 /4..7 or mod=3)
        if op2 == 0x18 {
            let m = parse_modrm(&b[i..], 0, rex_x, rex_b).ok_or("bad 0F 18")?;
            let sub = m.reg_field & 7;
            let (kind, mn) = if m.is_reg || sub > 3 {
                (OpKind::Nop, "nop")
            } else {
                let mn = match sub {
                    0 => "prefetchnta",
                    1 => "prefetcht0",
                    2 => "prefetcht1",
                    _ => "prefetcht2",
                };
                (OpKind::Prefetch { mem: m.mem }, mn)
            };
            return Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: mn });
        }
        // Jcc rel32 (0F 80..8F)
        if (0x80..=0x8F).contains(&op2) {
            let rel = read_i32(b, i).ok_or("bad jcc32")?;
            let len = i + 4;
            return Ok(DecodedInst { offset, len, kind: OpKind::Jcc { cc: op2 & 0xF, target: rel_tgt(offset, len, rel) }, mnemonic: "jcc" });
        }
        // CMOVcc (0F 40..4F)
        if (0x40..=0x4F).contains(&op2) {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad cmov")?;
            let kind = if m.is_reg {
                OpKind::CmovRR { cc: op2 & 0xF, dst: m.reg_field, src: m.rm_reg, w: w_def }
            } else {
                OpKind::CmovRM { cc: op2 & 0xF, dst: m.reg_field, mem: m.mem, w: w_def }
            };
            return Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "cmovcc" });
        }
        // SETcc (0F 90..9F)
        if (0x90..=0x9F).contains(&op2) {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad setcc")?;
            return Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::SetccR { cc: op2 & 0xF, dst: m.rm_reg }, mnemonic: "setcc" });
        }
        // IMUL r, r/m (0F AF)
        if op2 == 0xAF {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad imul")?;
            let kind = if m.is_reg {
                OpKind::ImulRR { dst: m.reg_field, src: m.rm_reg, w: w_def }
            } else {
                OpKind::ImulRM { dst: m.reg_field, mem: m.mem, w: w_def }
            };
            return Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "imul" });
        }
        // MOVZX r, r/m8 (0F B6) or r/m16 (0F B7)
        if op2 == 0xB6 || op2 == 0xB7 {
            let src_w = if op2 == 0xB6 { 1 } else { 2 };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad movzx")?;
            let kind = if m.is_reg {
                OpKind::MovZxR { dst: m.reg_field, src: m.rm_reg, src_w }
            } else {
                OpKind::MovZxM { dst: m.reg_field, mem: m.mem, src_w }
            };
            return Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "movzx" });
        }
        // MOVSX r, r/m8 (0F BE) or r/m16 (0F BF)
        if op2 == 0xBE || op2 == 0xBF {
            let src_w = if op2 == 0xBE { 1 } else { 2 };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad movsx")?;
            let kind = if m.is_reg {
                OpKind::MovSxR { dst: m.reg_field, src: m.rm_reg, src_w, dst_w: w_def }
            } else {
                OpKind::MovSxM { dst: m.reg_field, mem: m.mem, src_w, dst_w: w_def }
            };
            return Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "movsx" });
        }
        // POPCNT (F3 0F B8), TZCNT (F3 0F BC), LZCNT (F3 0F BD), BSF (0F BC), BSR (0F BD)
        if op2 == 0xB8 || op2 == 0xBC || op2 == 0xBD {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad bitcount")?;
            let (bop, mn) = match (op2, has_f3) {
                (0xB8, true) => (BitOp::Popcnt, "popcnt"),
                (0xBC, true) => (BitOp::Tzcnt, "tzcnt"),
                (0xBD, true) => (BitOp::Lzcnt, "lzcnt"),
                (0xBC, false) => (BitOp::Bsf, "bsf"),
                (0xBD, false) => (BitOp::Bsr, "bsr"),
                _ => return Err(format!("unsupported 0F {op2:02x} at 0x{offset:x}")),
            };
            let kind = if m.is_reg {
                OpKind::BitCountR { op: bop, dst: m.reg_field, src: m.rm_reg, w: w_def }
            } else {
                OpKind::BitCountM { op: bop, dst: m.reg_field, mem: m.mem, w: w_def }
            };
            return Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: mn });
        }
        // BSWAP (0F C8..CF)
        if (0xC8..=0xCF).contains(&op2) {
            let dst = (op2 & 7) | (rex_b << 3);
            return Ok(DecodedInst { offset, len: i, kind: OpKind::Bswap { dst, w: w_def }, mnemonic: "bswap" });
        }
        return Err(format!("unsupported 0F {op2:02x} at 0x{offset:x}"));
    }

    // 1-byte opcodes
    let alu_from_code = |c: u8| -> (AluOp, &'static str) {
        match c {
            0 => (AluOp::Add, "add"),
            1 => (AluOp::Or, "or"),
            2 => (AluOp::Adc, "adc"),
            3 => (AluOp::Sbb, "sbb"),
            4 => (AluOp::And, "and"),
            5 => (AluOp::Sub, "sub"),
            6 => (AluOp::Xor, "xor"),
            _ => (AluOp::Cmp, "cmp"),
        }
    };

    match op {
        // NOP / XCHG eax, eax
        0x90 => Ok(DecodedInst { offset, len: i, kind: OpKind::Nop, mnemonic: "nop" }),
        // CDQ / CQO
        0x99 => Ok(DecodedInst { offset, len: i, kind: OpKind::Cqo { w: w_def }, mnemonic: "cqo" }),
        // PUSH r64 (50..57)
        0x50..=0x57 => Ok(DecodedInst { offset, len: i, kind: OpKind::PushR { src: (op & 7) | (rex_b << 3) }, mnemonic: "push" }),
        // POP r64 (58..5F)
        0x58..=0x5F => Ok(DecodedInst { offset, len: i, kind: OpKind::PopR { dst: (op & 7) | (rex_b << 3) }, mnemonic: "pop" }),
        // MOVSXD r, r/m32 (63)
        0x63 => {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad movsxd")?;
            let kind = if m.is_reg {
                OpKind::MovSxR { dst: m.reg_field, src: m.rm_reg, src_w: 4, dst_w: w_def }
            } else {
                OpKind::MovSxM { dst: m.reg_field, mem: m.mem, src_w: 4, dst_w: w_def }
            };
            Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "movsxd" })
        }
        // IMUL r, r/m, imm32 (69) / imm8 (6B)
        0x69 | 0x6B => {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad imul imm")?;
            let (imm, il) = if op == 0x6B {
                (read_i8(b, i + m.len).ok_or("bad imul imm8")?, 1)
            } else {
                (read_i32(b, i + m.len).ok_or("bad imul imm32")?, 4)
            };
            let kind = if m.is_reg {
                OpKind::ImulRRI { dst: m.reg_field, src: m.rm_reg, imm, w: w_def }
            } else {
                return Err(format!("unsupported imul mem imm at 0x{offset:x}"));
            };
            Ok(DecodedInst { offset, len: i + m.len + il, kind, mnemonic: "imul" })
        }
        // Jcc rel8 (70..7F)
        0x70..=0x7F => {
            let rel = read_i8(b, i).ok_or("bad jcc8")?;
            let len = i + 1;
            Ok(DecodedInst { offset, len, kind: OpKind::Jcc { cc: op & 0xF, target: rel_tgt(offset, len, rel) }, mnemonic: "jcc" })
        }
        // Standard ALU r/m, r & r, r/m (00..3B step 8)
        0x00..=0x3B if (op & 7) <= 3 => {
            let (aop, mn) = alu_from_code(op >> 3);
            let sub = op & 7;
            let w = if (sub & 1) == 0 { 1 } else { w_def };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad alu modrm")?;
            let kind = if sub <= 1 {
                // r/m <- op(r/m, r)
                if m.is_reg { OpKind::AluRR { op: aop, dst: m.rm_reg, src: m.reg_field, w } }
                else { OpKind::AluMR { op: aop, mem: m.mem, src: m.reg_field, w } }
            } else {
                // r <- op(r, r/m)
                if m.is_reg { OpKind::AluRR { op: aop, dst: m.reg_field, src: m.rm_reg, w } }
                else { OpKind::AluRM { op: aop, dst: m.reg_field, mem: m.mem, w } }
            };
            Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: mn })
        }
        // Standard ALU al/eax/rax, imm (04/05, 0C/0D, ..., 3C/3D)
        0x04..=0x3D if (op & 7) == 4 || (op & 7) == 5 => {
            let (aop, mn) = alu_from_code(op >> 3);
            let (w, il, imm) = if (op & 1) == 0 {
                (1, 1, read_i8(b, i).ok_or("bad alu imm8")?)
            } else if has_66 && rex_w == 0 {
                (2, 2, (r16(b, i).ok_or("bad alu imm16")? as i16) as i64)
            } else {
                (w_def, 4, read_i32(b, i).ok_or("bad alu imm32")?)
            };
            Ok(DecodedInst { offset, len: i + il, kind: OpKind::AluRI { op: aop, dst: RAX, imm, w }, mnemonic: mn })
        }
        // Group 1 ALU r/m, imm (80, 81, 83)
        0x80 | 0x81 | 0x83 => {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad grp1")?;
            let (aop, mn) = alu_from_code(m.reg_field & 7);
            let w = if op == 0x80 { 1 } else { w_def };
            let (imm, il) = if op == 0x80 || op == 0x83 {
                (read_i8(b, i + m.len).ok_or("bad grp1 imm8")?, 1)
            } else if has_66 && rex_w == 0 {
                ((r16(b, i + m.len).ok_or("bad grp1 imm16")? as i16) as i64, 2)
            } else {
                (read_i32(b, i + m.len).ok_or("bad grp1 imm32")?, 4)
            };
            let kind = if m.is_reg {
                OpKind::AluRI { op: aop, dst: m.rm_reg, imm, w }
            } else {
                OpKind::AluMI { op: aop, mem: m.mem, imm, w }
            };
            Ok(DecodedInst { offset, len: i + m.len + il, kind, mnemonic: mn })
        }
        // TEST r/m, r (84, 85)
        0x84 | 0x85 => {
            let w = if op == 0x84 { 1 } else { w_def };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad test")?;
            let kind = if m.is_reg {
                OpKind::AluRR { op: AluOp::Test, dst: m.rm_reg, src: m.reg_field, w }
            } else {
                OpKind::AluMR { op: AluOp::Test, mem: m.mem, src: m.reg_field, w }
            };
            Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "test" })
        }
        // MOV r/m, r (88, 89) and MOV r, r/m (8A, 8B)
        0x88 | 0x89 | 0x8A | 0x8B => {
            let w = if (op & 1) == 0 { 1 } else { w_def };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad mov")?;
            let kind = if op <= 0x89 {
                if m.is_reg { OpKind::MovRR { dst: m.rm_reg, src: m.reg_field, w } }
                else { OpKind::MovMR { mem: m.mem, src: m.reg_field, w } }
            } else if m.is_reg {
                OpKind::MovRR { dst: m.reg_field, src: m.rm_reg, w }
            } else {
                OpKind::MovRM { dst: m.reg_field, mem: m.mem, w }
            };
            Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "mov" })
        }
        // LEA r, m (8D)
        0x8D => {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad lea")?;
            Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::Lea { dst: m.reg_field, mem: m.mem, w: w_def }, mnemonic: "lea" })
        }
        // TEST al/eax/rax, imm (A8, A9)
        0xA8 | 0xA9 => {
            let (w, il, imm) = if op == 0xA8 {
                (1, 1, (*b.get(i).ok_or("bad test imm8")?) as i64)
            } else {
                (w_def, 4, read_i32(b, i).ok_or("bad test imm32")?)
            };
            Ok(DecodedInst { offset, len: i + il, kind: OpKind::AluRI { op: AluOp::Test, dst: RAX, imm, w }, mnemonic: "test" })
        }
        // MOV r8, imm8 (B0..B7)
        0xB0..=0xB7 => {
            let imm = *b.get(i).ok_or("bad mov r8 imm8")? as u64;
            Ok(DecodedInst { offset, len: i + 1, kind: OpKind::MovRI { dst: (op & 7) | (rex_b << 3), imm, w: 1 }, mnemonic: "mov" })
        }
        // MOV r, imm32 / MOVABS r64, imm64 (B8..BF)
        0xB8..=0xBF => {
            let dst = (op & 7) | (rex_b << 3);
            if rex_w != 0 {
                let imm = read_u64_le(b, i).ok_or("bad movabs")?;
                Ok(DecodedInst { offset, len: i + 8, kind: OpKind::MovRI { dst, imm, w: 8 }, mnemonic: "movabs" })
            } else {
                let imm = r32(b, i).ok_or("bad mov imm32")? as u64;
                Ok(DecodedInst { offset, len: i + 4, kind: OpKind::MovRI { dst, imm, w: 4 }, mnemonic: "mov" })
            }
        }
        // Shifts (C0/C1 imm8, D0/D1 by 1, D2/D3 by cl)
        0xC0 | 0xC1 | 0xD0 | 0xD1 | 0xD2 | 0xD3 => {
            let w = if (op & 1) == 0 { 1 } else { w_def };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad shift")?;
            let (sop, mn) = match m.reg_field & 7 {
                0 => (ShiftOp::Rol, "rol"),
                1 => (ShiftOp::Ror, "ror"),
                4 => (ShiftOp::Shl, "shl"),
                5 => (ShiftOp::Shr, "shr"),
                7 => (ShiftOp::Sar, "sar"),
                other => return Err(format!("unsupported shift /{other} at 0x{offset:x}")),
            };
            if !m.is_reg { return Err(format!("unsupported mem shift at 0x{offset:x}")); }
            match op {
                0xC0 | 0xC1 => {
                    let imm = *b.get(i + m.len).ok_or("bad shift imm8")?;
                    Ok(DecodedInst { offset, len: i + m.len + 1, kind: OpKind::ShiftI { op: sop, dst: m.rm_reg, imm, w }, mnemonic: mn })
                }
                0xD0 | 0xD1 => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::ShiftI { op: sop, dst: m.rm_reg, imm: 1, w }, mnemonic: mn }),
                _ => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::ShiftCl { op: sop, dst: m.rm_reg, w }, mnemonic: mn }),
            }
        }
        // RET (C3)
        0xC3 => Ok(DecodedInst { offset, len: i, kind: OpKind::Ret, mnemonic: "ret" }),
        // MOV r/m, imm (C6, C7)
        0xC6 | 0xC7 => {
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad mov imm")?;
            let (w, il, imm) = if op == 0xC6 {
                (1, 1, (*b.get(i + m.len).ok_or("bad c6")?) as u64)
            } else {
                (w_def, 4, read_i32(b, i + m.len).ok_or("bad c7")? as u64)
            };
            let kind = if m.is_reg {
                OpKind::MovRI { dst: m.rm_reg, imm, w }
            } else {
                OpKind::MovMI { mem: m.mem, imm, w }
            };
            Ok(DecodedInst { offset, len: i + m.len + il, kind, mnemonic: "mov" })
        }
        // CALL rel32 (E8)
        0xE8 => {
            let rel = read_i32(b, i).ok_or("bad call")?;
            let len = i + 4;
            Ok(DecodedInst { offset, len, kind: OpKind::CallRel { target: rel_tgt(offset, len, rel) }, mnemonic: "call" })
        }
        // JMP rel32 (E9) / rel8 (EB)
        0xE9 => {
            let rel = read_i32(b, i).ok_or("bad jmp32")?;
            let len = i + 4;
            Ok(DecodedInst { offset, len, kind: OpKind::Jmp { target: rel_tgt(offset, len, rel) }, mnemonic: "jmp" })
        }
        0xEB => {
            let rel = read_i8(b, i).ok_or("bad jmp8")?;
            let len = i + 1;
            Ok(DecodedInst { offset, len, kind: OpKind::Jmp { target: rel_tgt(offset, len, rel) }, mnemonic: "jmp" })
        }
        // Group 3: TEST imm, NOT, NEG, MUL, IMUL, DIV, IDIV (F6, F7)
        0xF6 | 0xF7 => {
            let w = if op == 0xF6 { 1 } else { w_def };
            let m = parse_modrm(&b[i..], rex_r, rex_x, rex_b).ok_or("bad grp3")?;
            match m.reg_field & 7 {
                0 | 1 => {
                    let (il, imm) = if op == 0xF6 {
                        (1, (*b.get(i + m.len).ok_or("bad f6 test")?) as i64)
                    } else {
                        (4, read_i32(b, i + m.len).ok_or("bad f7 test")?)
                    };
                    let kind = if m.is_reg {
                        OpKind::AluRI { op: AluOp::Test, dst: m.rm_reg, imm, w }
                    } else {
                        OpKind::AluMI { op: AluOp::Test, mem: m.mem, imm, w }
                    };
                    Ok(DecodedInst { offset, len: i + m.len + il, kind, mnemonic: "test" })
                }
                2 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::NotR { dst: m.rm_reg, w }, mnemonic: "not" }),
                3 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::NegR { dst: m.rm_reg, w }, mnemonic: "neg" }),
                4 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::Mul1 { src: m.rm_reg, w }, mnemonic: "mul" }),
                6 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::Div1 { src: m.rm_reg, w, signed: false }, mnemonic: "div" }),
                7 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::Div1 { src: m.rm_reg, w, signed: true }, mnemonic: "idiv" }),
                other => Err(format!("unsupported F6/F7 /{other} at 0x{offset:x}")),
            }
        }
        // Group 4/5: INC/DEC (FE, FF) and PUSH r/m64 (FF /6)
        0xFE | 0xFF => {
            let w = if op == 0xFE { 1 } else { w_def };
            let m = parse_modrm(&b[i..], 0, rex_x, rex_b).ok_or("bad grp5")?;
            match m.reg_field & 7 {
                0 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::IncR { dst: m.rm_reg, w }, mnemonic: "inc" }),
                1 if m.is_reg => Ok(DecodedInst { offset, len: i + m.len, kind: OpKind::DecR { dst: m.rm_reg, w }, mnemonic: "dec" }),
                6 if op == 0xFF => {
                    let kind = if m.is_reg {
                        OpKind::PushR { src: m.rm_reg }
                    } else {
                        OpKind::PushM { mem: m.mem }
                    };
                    Ok(DecodedInst { offset, len: i + m.len, kind, mnemonic: "push" })
                }
                other => Err(format!("unsupported FE/FF /{other} at 0x{offset:x}")),
            }
        }
        _ => {
            let _ = has_f2;
            Err(format!("unsupported opcode 0x{op:02x} at 0x{offset:x}"))
        }
    }
}

struct DecodedProgram {
    name: String,
    insts: Vec<DecodedInst>,
    pc_to_idx: Vec<Option<usize>>,
}

fn decode_function(func: &ElfFunc) -> Result<DecodedProgram, String> {
    let mut insts = Vec::new();
    let mut pc_to_idx = vec![None; func.code.len() + 1];
    let mut off = 0usize;
    while off < func.code.len() {
        let ins = decode_one(&func.code, off)?;
        let len = ins.len.max(1);
        pc_to_idx[off] = Some(insts.len());
        insts.push(ins);
        off += len;
    }
    Ok(DecodedProgram { name: func.name.clone(), insts, pc_to_idx })
}

// ===========================================================================
// 4. Virtual Flat Aligned Memory (`SimMemory`, zero `unsafe`)

struct MemRegion {
    base: u64,
    data: Vec<u8>,
}

struct SimMemory {
    regions: Vec<MemRegion>,
    next_base: u64,
}

impl SimMemory {
    fn new() -> Self {
        let mut m = Self { regions: Vec::new(), next_base: 0x0001_0000_0000 };
        // Reserve a 2 MiB stack region at 0x7FFF_FFE0_0000 .. 0x8000_0000_0000
        m.regions.push(MemRegion { base: 0x7FFF_FFE0_0000, data: vec![0u8; 2 * 1024 * 1024] });
        m
    }

    fn initial_rsp(&self) -> u64 {
        0x7FFF_FFFF_F000
    }

    fn alloc_aligned(&mut self, bytes: usize) -> u64 {
        let aligned_base = (self.next_base + 4095) & !4095;
        self.next_base = aligned_base + ((bytes as u64) + 8192);
        self.regions.push(MemRegion { base: aligned_base, data: vec![0u8; bytes.max(64)] });
        aligned_base
    }

    #[inline(always)]
    fn is_mapped(&self, addr: u64) -> bool {
        for r in &self.regions {
            if addr >= r.base && (addr - r.base) < (r.data.len() as u64) {
                return true;
            }
        }
        false
    }

    fn write_bytes(&mut self, addr: u64, src: &[u8]) {
        for r in &mut self.regions {
            if addr >= r.base && (addr - r.base) as usize + src.len() <= r.data.len() {
                let off = (addr - r.base) as usize;
                r.data[off..off + src.len()].copy_from_slice(src);
                return;
            }
        }
    }

    #[inline(always)]
    fn read_u64(&self, addr: u64, w: u8) -> Result<u64, String> {
        for r in &self.regions {
            if addr >= r.base {
                let off = (addr - r.base) as usize;
                let sz = w as usize;
                if off + sz <= r.data.len() {
                    return Ok(match w {
                        1 => r.data[off] as u64,
                        2 => u16::from_le_bytes([r.data[off], r.data[off + 1]]) as u64,
                        4 => u32::from_le_bytes([r.data[off], r.data[off + 1], r.data[off + 2], r.data[off + 3]]) as u64,
                        _ => u64::from_le_bytes([
                            r.data[off], r.data[off + 1], r.data[off + 2], r.data[off + 3],
                            r.data[off + 4], r.data[off + 5], r.data[off + 6], r.data[off + 7],
                        ]),
                    });
                }
            }
        }
        Err(format!("memory read out of bounds at 0x{addr:x} (size {w})"))
    }

    #[inline(always)]
    fn write_u64(&mut self, addr: u64, val: u64, w: u8) -> Result<(), String> {
        for r in &mut self.regions {
            if addr >= r.base {
                let off = (addr - r.base) as usize;
                let sz = w as usize;
                if off + sz <= r.data.len() {
                    let le = val.to_le_bytes();
                    r.data[off..off + sz].copy_from_slice(&le[..sz]);
                    return Ok(());
                }
            }
        }
        Err(format!("memory write out of bounds at 0x{addr:x} (size {w})"))
    }
}

// ===========================================================================
// 5. Mechanistic `M_full(θ)` Out-of-Order + Cache + MSHR + Prefetch + BP Core

#[derive(Clone, Copy)]
struct CacheLine {
    tag: u64,
    lru: u64,
    valid: bool,
    valid_from_cyc: u64,
    prefetched: bool,
}

struct CacheLevel {
    sets: usize,
    ways: usize,
    lines: Vec<CacheLine>,
    clock: u64,
}

impl CacheLevel {
    fn new(sets: usize, ways: usize) -> Self {
        Self {
            sets: sets.max(1),
            ways: ways.max(1),
            lines: vec![CacheLine { tag: 0, lru: 0, valid: false, valid_from_cyc: 0, prefetched: false }; sets.max(1) * ways.max(1)],
            clock: 0,
        }
    }

    #[inline(always)]
    fn contains(&self, line_addr: u64) -> bool {
        let set = (line_addr as usize) % self.sets;
        let base = set * self.ways;
        for w in 0..self.ways {
            let slot = &self.lines[base + w];
            if slot.valid && slot.tag == line_addr {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    fn lookup(&mut self, line_addr: u64) -> Option<(u64, bool)> {
        self.clock += 1;
        let set = (line_addr as usize) % self.sets;
        let base = set * self.ways;
        for w in 0..self.ways {
            let slot = &mut self.lines[base + w];
            if slot.valid && slot.tag == line_addr {
                slot.lru = self.clock;
                let was_pref = slot.prefetched;
                slot.prefetched = false;
                return Some((slot.valid_from_cyc, was_pref));
            }
        }
        None
    }

    #[inline(always)]
    fn insert(&mut self, line_addr: u64, valid_from_cyc: u64, prefetched: bool) {
        self.clock += 1;
        let set = (line_addr as usize) % self.sets;
        let base = set * self.ways;
        let mut victim = base;
        let mut oldest = u64::MAX;
        for w in 0..self.ways {
            let idx = base + w;
            if self.lines[idx].valid && self.lines[idx].tag == line_addr {
                self.lines[idx].lru = self.clock;
                self.lines[idx].valid_from_cyc = self.lines[idx].valid_from_cyc.min(valid_from_cyc);
                return;
            }
            if !self.lines[idx].valid {
                victim = idx;
                break;
            }
            if self.lines[idx].lru < oldest {
                oldest = self.lines[idx].lru;
                victim = idx;
            }
        }
        self.lines[victim] = CacheLine {
            tag: line_addr,
            lru: self.clock,
            valid: true,
            valid_from_cyc,
            prefetched,
        };
    }
}

struct TlbLevel {
    entries: Vec<(u64, u64)>, // (page, lru)
    clock: u64,
}

impl TlbLevel {
    fn new(cap: usize) -> Self {
        Self { entries: vec![(u64::MAX, 0); cap.max(1)], clock: 0 }
    }

    #[inline(always)]
    fn access(&mut self, page: u64) -> bool {
        self.clock += 1;
        let mut victim = 0usize;
        let mut oldest = u64::MAX;
        for (i, e) in self.entries.iter_mut().enumerate() {
            if e.0 == page {
                e.1 = self.clock;
                return true;
            }
            if e.0 == u64::MAX {
                victim = i;
                oldest = 0;
            } else if e.1 < oldest {
                oldest = e.1;
                victim = i;
            }
        }
        self.entries[victim] = (page, self.clock);
        false
    }
}

#[derive(Clone, Copy)]
struct StoreEntry {
    pc: usize,
    addr: u64,
    size: u8,
    data_ready: u64,
    retire_cyc: u64,
}

#[derive(Clone, Copy)]
struct MshrEntry {
    line: u64,
    ready_cyc: u64,
}

#[derive(Clone, Copy, Default)]
struct StrideEntry {
    pc: usize,
    last_addr: u64,
    stride: i64,
    conf: u8,
}

#[derive(Clone, Copy)]
struct LoopPredEntry {
    pc: usize,
    loop_dir: bool,
    cur_iter: u16,
    trip_count: u16,
    conf: u8,
}

impl Default for LoopPredEntry {
    fn default() -> Self {
        Self { pc: usize::MAX, loop_dir: true, cur_iter: 0, trip_count: 0, conf: 0 }
    }
}

/// Tournament Bimodal + GShare + 128-entry polarity-aware Loop-Exit branch predictor
/// (learns fixed trip-count loops of either polarity — both GCC bottom-tested
/// back-edges and Heather top-tested exit guards — like Zen 3's BPU, while
/// realistically mispredicting ~50% of random data-dependent branches).
struct BranchPredictor {
    bimodal: Vec<u8>,  // 2-bit counters (0..3), 1024 entries
    gshare: Vec<u8>,   // 2-bit counters (0..3), 2^bits entries
    chooser: Vec<u8>,  // 2-bit selector (0..3), 1024 entries (>=2 chooses gshare)
    loops: [LoopPredEntry; 128],
    gshare_mask: usize,
    ghr: usize,
}

impl BranchPredictor {
    fn new(bits: usize) -> Self {
        let gsz = 1usize << bits.clamp(6, 18);
        Self {
            bimodal: vec![2; 1024],
            gshare: vec![2; gsz],
            chooser: vec![2; 1024],
            loops: [LoopPredEntry::default(); 128],
            gshare_mask: gsz - 1,
            ghr: 0,
        }
    }

    #[inline(always)]
    fn predict_and_update(&mut self, pc: usize, taken: bool) -> bool {
        let b_idx = pc & 1023;
        let g_idx = (pc ^ self.ghr) & self.gshare_mask;
        let b_pred = self.bimodal[b_idx] >= 2;
        let g_pred = self.gshare[g_idx] >= 2;
        let mut pred = if self.chooser[b_idx] >= 2 { g_pred } else { b_pred };

        // Check polarity-aware hardware loop-exit predictor (overrides once confident on fixed trip count)
        let l_idx = (pc ^ (pc >> 3)) & 127;
        let lp = &mut self.loops[l_idx];
        if lp.pc == pc && lp.conf >= 3 && lp.trip_count >= 2 {
            pred = if lp.cur_iter < lp.trip_count { lp.loop_dir } else { !lp.loop_dir };
        }
        let correct = pred == taken;

        // Update polarity-aware loop predictor
        if lp.pc != pc {
            *lp = LoopPredEntry { pc, loop_dir: taken, cur_iter: 1, trip_count: 0, conf: 0 };
        } else if taken == lp.loop_dir {
            lp.cur_iter = lp.cur_iter.saturating_add(1);
            if lp.trip_count > 0 && lp.cur_iter > lp.trip_count {
                lp.conf = 0;
            }
        } else if lp.cur_iter >= 2 {
            if lp.cur_iter == lp.trip_count {
                lp.conf = lp.conf.saturating_add(1).min(4);
            } else {
                lp.trip_count = lp.cur_iter;
                lp.conf = 1;
            }
            lp.cur_iter = 0;
        } else if lp.cur_iter == 0 {
            // Consecutive non-loop outcomes right after an exit: switch dominant direction.
            lp.loop_dir = taken;
            lp.cur_iter = 2;
            lp.trip_count = 0;
            lp.conf = 0;
        } else {
            // Single isolated outcome (random branch or first sample landed on the exit edge).
            lp.loop_dir = taken;
            lp.cur_iter = 1;
            lp.trip_count = 0;
            lp.conf = 0;
        }

        // Update chooser when predictors disagree
        if b_pred != g_pred {
            if g_pred == taken {
                self.chooser[b_idx] = (self.chooser[b_idx] + 1).min(3);
            } else {
                self.chooser[b_idx] = self.chooser[b_idx].saturating_sub(1);
            }
        }
        // Update 2-bit saturating counters
        if taken {
            self.bimodal[b_idx] = (self.bimodal[b_idx] + 1).min(3);
            self.gshare[g_idx] = (self.gshare[g_idx] + 1).min(3);
        } else {
            self.bimodal[b_idx] = self.bimodal[b_idx].saturating_sub(1);
            self.gshare[g_idx] = self.gshare[g_idx].saturating_sub(1);
        }
        self.ghr = ((self.ghr << 1) | (taken as usize)) & self.gshare_mask;
        correct
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct PcHotspot {
    pub(crate) offset: usize,
    pub(crate) mnemonic: &'static str,
    pub(crate) execs: u64,
    pub(crate) l1_misses: u64,
    pub(crate) l3_misses: u64,
    pub(crate) branch_misses: u64,
    pub(crate) latency_sum: u64,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct SimStats {
    pub(crate) calls: u64,
    pub(crate) cycles: u64,
    pub(crate) instructions: u64,
    pub(crate) uops: u64,
    pub(crate) l1_accesses: u64,
    pub(crate) l1d_demand_misses: u64,
    pub(crate) l1d_prefetch_fills: u64,
    pub(crate) l1d_total_fills: u64,
    pub(crate) line_splits: u64,
    pub(crate) l2_misses: u64,
    pub(crate) l3_misses: u64,
    pub(crate) dtlb_misses: u64,
    pub(crate) prefetches_issued: u64,
    pub(crate) prefetches_useful: u64,
    pub(crate) stlf_psf_hits: u64,
    pub(crate) stlf_sq_hits: u64,
    pub(crate) stlf_4k_aliases: u64,
    pub(crate) cond_branches: u64,
    pub(crate) branch_misses: u64,
    pub(crate) stall_rob_full: u64,
    pub(crate) stall_mshr_full: u64,
    pub(crate) stall_branch_misp: u64,
    pub(crate) stall_port_pressure: u64,
    pub(crate) mshr_occupancy_sum: u64,
    pub(crate) mshr_samples: u64,
    pub(crate) hotspots: BTreeMap<usize, PcHotspot>,
}

impl SimStats {
    #[inline(always)]
    fn record_l1d_demand_miss(&mut self) {
        self.l1d_demand_misses += 1;
        self.l1d_total_fills = self.l1d_demand_misses + self.l1d_prefetch_fills;
    }

    #[inline(always)]
    fn record_l1d_prefetch_fill(&mut self) {
        self.l1d_prefetch_fills += 1;
        self.l1d_total_fills = self.l1d_demand_misses + self.l1d_prefetch_fills;
    }

    fn avg_mlp(&self) -> f64 {
        if self.mshr_samples == 0 { 0.0 }
        else { self.mshr_occupancy_sum as f64 / self.mshr_samples as f64 }
    }
}

/// True out-of-order per-cycle port reservation calendar (circular ring).
/// Unlike a single scalar `next_free` timestamp, an instruction dependent on a
/// 45-cycle L3 load reserving cycle `t + 45` never falsely blocks an independent
/// instruction ready at cycle `t + 1`!
const CAL_LEN: usize = 4096;
const CAL_MASK: usize = CAL_LEN - 1;

struct PortCalendar {
    width: u8,
    base_cyc: u64,
    used: Vec<u8>,
}

impl PortCalendar {
    fn new(width: u64) -> Self {
        Self {
            width: (width.clamp(1, 32)) as u8,
            base_cyc: 0,
            used: vec![0; CAL_LEN],
        }
    }

    #[inline(always)]
    fn advance_base(&mut self, new_base: u64) {
        if new_base <= self.base_cyc { return; }
        let span = (new_base - self.base_cyc) as usize;
        if span >= CAL_LEN {
            self.used.fill(0);
        } else {
            let mut c = self.base_cyc;
            while c < new_base {
                self.used[(c as usize) & CAL_MASK] = 0;
                c += 1;
            }
        }
        self.base_cyc = new_base;
    }

    #[inline(always)]
    fn reserve(&mut self, ready: u64, stall_acc: &mut u64) -> u64 {
        let mut t = ready.max(self.base_cyc);
        let limit = self.base_cyc + (CAL_LEN as u64) - 2;
        if t >= limit {
            self.advance_base(t.saturating_sub(256));
        }
        let mut scanned = 0usize;
        while scanned < 64 && self.used[(t as usize) & CAL_MASK] >= self.width {
            t += 1;
            scanned += 1;
        }
        if t > ready { *stall_acc += t - ready; }
        self.used[(t as usize) & CAL_MASK] = self.used[(t as usize) & CAL_MASK].saturating_add(1);
        t
    }
}

struct OoOMachine {
    prof: FullProfile,
    reg_ready: [u64; 16],
    flags_ready: u64,
    fetch_cyc: u64,
    uops_this_cyc: u64,
    bytes_this_cyc: u64,
    rob: Vec<u64>,
    rob_head: usize,
    last_retire: u64,
    alu_pipes: PortCalendar,
    load_pipes: PortCalendar,
    store_pipes: PortCalendar,
    branch_pipes: PortCalendar,
    mul_pipes: PortCalendar,
    div_pipe: u64,
    sq: Vec<StoreEntry>,
    sq_head: usize,
    psf_table: Vec<(usize, usize)>, // (store_pc, load_pc)
    psf_next: usize,
    l1: CacheLevel,
    l2: CacheLevel,
    l3: CacheLevel,
    mshrs: Vec<MshrEntry>,
    tlb_l1: TlbLevel,
    tlb_l2: TlbLevel,
    stride: Vec<StrideEntry>,
    bp: BranchPredictor,
    prev_was_cmp_test: bool,
    stats: SimStats,
}

impl OoOMachine {
    fn new(prof: FullProfile) -> Self {
        let rob_sz = (prof.core.rob_size as usize).max(16);
        let sq_sz = prof.store_queue_size.max(8);
        let l1 = CacheLevel::new(prof.l1_sets, prof.l1_ways);
        let l2 = CacheLevel::new(prof.l2_sets, prof.l2_ways);
        let l3 = CacheLevel::new(prof.l3_sets, prof.l3_ways);
        let tlb_l1 = TlbLevel::new(prof.dtlb_l1_entries);
        let tlb_l2 = TlbLevel::new(prof.dtlb_l2_entries);
        let bp = BranchPredictor::new(prof.bp_gshare_bits);
        let alu_pipes = PortCalendar::new(prof.core.alu_pipes);
        let load_pipes = PortCalendar::new(prof.core.agu_load_pipes);
        let store_pipes = PortCalendar::new(prof.core.store_pipes);
        let branch_pipes = PortCalendar::new(prof.core.branch_pipes);
        let mul_pipes = PortCalendar::new(prof.core.mul_pipes);
        let psf_entries = prof.psf_entries;
        Self {
            prof,
            reg_ready: [0; 16],
            flags_ready: 0,
            fetch_cyc: 0,
            uops_this_cyc: 0,
            bytes_this_cyc: 0,
            rob: vec![0; rob_sz],
            rob_head: 0,
            last_retire: 0,
            alu_pipes,
            load_pipes,
            store_pipes,
            branch_pipes,
            mul_pipes,
            div_pipe: 0,
            sq: vec![StoreEntry { pc: usize::MAX, addr: 0, size: 0, data_ready: 0, retire_cyc: 0 }; sq_sz],
            sq_head: 0,
            psf_table: vec![(usize::MAX, usize::MAX); psf_entries],
            psf_next: 0,
            l1,
            l2,
            l3,
            mshrs: Vec::with_capacity(32),
            tlb_l1,
            tlb_l2,
            stride: vec![StrideEntry::default(); 64],
            bp,
            prev_was_cmp_test: false,
            stats: SimStats::default(),
        }
    }

    /// Populate caches with the newly constructed workload buffer (just as
    /// building/populating the array in memory warms L1/L2/L3 according to its
    /// size before queries start, overflowing smaller levels naturally).
    fn warm_buffer(&mut self, base: u64, bytes: usize) {
        let mut off = 0usize;
        while off < bytes {
            let line = (base + off as u64) >> 6;
            self.l3.insert(line, 0, false);
            self.l2.insert(line, 0, false);
            self.l1.insert(line, 0, false);
            off += 64;
        }
        let mut poff = 0usize;
        while poff < bytes {
            let page = (base + poff as u64) >> 12;
            let _ = self.tlb_l2.access(page);
            let _ = self.tlb_l1.access(page);
            poff += 4096;
        }
    }

    #[inline(always)]
    fn reserve_pipe(pipes: &mut PortCalendar, ready: u64, stall_acc: &mut u64) -> u64 {
        pipes.reserve(ready, stall_acc)
    }

    #[inline(always)]
    fn fetch_bytes(&mut self, ins_bytes: u64) {
        let win = self.prof.core.fetch_window_bytes.max(16);
        if self.bytes_this_cyc + ins_bytes > win {
            self.fetch_cyc += 1;
            self.uops_this_cyc = 0;
            self.bytes_this_cyc = ins_bytes;
        } else {
            self.bytes_this_cyc += ins_bytes;
        }
    }

    #[inline(always)]
    fn end_fetch_packet(&mut self, from_cyc: u64, bubble: u64) {
        self.fetch_cyc = self.fetch_cyc.max(from_cyc) + bubble;
        self.uops_this_cyc = 0;
        self.bytes_this_cyc = 0;
    }

    #[inline(always)]
    fn dispatch_uops(&mut self, uops: u64) -> u64 {
        if uops == 0 { return self.fetch_cyc; }
        let width = self.prof.core.issue_width.max(1);
        if self.uops_this_cyc + uops > width {
            self.fetch_cyc += 1;
            self.uops_this_cyc = uops;
            self.bytes_this_cyc = 0;
        } else {
            self.uops_this_cyc += uops;
        }
        // Check ROB oldest slot retirement
        let oldest_retire = self.rob[self.rob_head];
        if oldest_retire > self.fetch_cyc {
            self.stats.stall_rob_full += oldest_retire - self.fetch_cyc;
            self.fetch_cyc = oldest_retire;
            self.uops_this_cyc = uops;
            self.bytes_this_cyc = 0;
        }
        // Keep port calendars swept up to fetch_cyc
        let sweep = self.fetch_cyc;
        self.alu_pipes.advance_base(sweep);
        self.load_pipes.advance_base(sweep);
        self.store_pipes.advance_base(sweep);
        self.branch_pipes.advance_base(sweep);
        self.mul_pipes.advance_base(sweep);
        self.fetch_cyc
    }

    #[inline(always)]
    fn retire_uops(&mut self, uops: u64, done_cyc: u64) {
        let retire = self.last_retire.max(done_cyc);
        self.last_retire = retire;
        let rlen = self.rob.len();
        for _ in 0..uops.max(1) {
            self.rob[self.rob_head] = retire;
            self.rob_head = (self.rob_head + 1) % rlen;
        }
    }

    fn issue_prefetch(&mut self, line: u64, issue_cyc: u64, is_sw: bool) {
        self.mshrs.retain(|m| m.ready_cyc > issue_cyc);
        if self.l1.contains(line) { return; }
        if self.mshrs.iter().any(|m| m.line == line) { return; }
        let limit = if is_sw { self.prof.l1_mshrs } else { self.prof.l1_mshrs.saturating_sub(2) };
        if self.mshrs.len() >= limit { return; } // never starve demand loads
        let lat = if self.l2.lookup(line).is_some() {
            self.prof.core.load_l2_lat
        } else if self.l3.lookup(line).is_some() {
            self.l2.insert(line, issue_cyc + self.prof.core.load_l3_lat, true);
            self.prof.core.load_l3_lat
        } else {
            self.l3.insert(line, issue_cyc + self.prof.core.dram_lat, true);
            self.l2.insert(line, issue_cyc + self.prof.core.dram_lat, true);
            self.prof.core.dram_lat
        };
        let ready = issue_cyc + lat;
        self.l1.insert(line, ready, true);
        self.mshrs.push(MshrEntry { line, ready_cyc: ready });
        self.stats.prefetches_issued += 1;
        if is_sw {
            self.stats.record_l1d_prefetch_fill();
        }
    }

    #[inline(always)]
    fn lookup_tlb(&mut self, page: u64) -> u64 {
        if self.tlb_l1.access(page) {
            0
        } else if self.tlb_l2.access(page) {
            self.prof.dtlb_l2_lat
        } else {
            self.stats.dtlb_misses += 1;
            self.prof.dtlb_miss_lat
        }
    }

    fn lookup_l1_demand(
        &mut self,
        line: u64,
        issue: &mut u64,
        agu_extra: u64,
        alias_pen: u64,
        tlb_pen: u64,
    ) -> (u64, bool, bool) {
        self.mshrs.retain(|m| m.ready_cyc > *issue);
        if let Some(m) = self.mshrs.iter().find(|m| m.line == line) {
            // Coalesce with in-flight MSHR (or in-flight prefetch)
            let ready_cyc = m.ready_cyc;
            if let Some((_, true)) = self.l1.lookup(line) {
                self.stats.prefetches_useful += 1;
            }
            let done = ready_cyc.max(*issue + self.prof.core.load_l1_lat + agu_extra) + alias_pen + tlb_pen;
            return (done, false, false);
        }
        if let Some((valid_from, was_pref)) = self.l1.lookup(line) {
            if was_pref { self.stats.prefetches_useful += 1; }
            let done = valid_from.max(*issue + self.prof.core.load_l1_lat + agu_extra) + alias_pen + tlb_pen;
            return (done, false, false);
        }
        self.stats.record_l1d_demand_miss();
        // MSHR capacity backpressure
        while self.mshrs.len() >= self.prof.l1_mshrs {
            let earliest = self.mshrs.iter().map(|m| m.ready_cyc).min().unwrap_or(*issue + 1);
            if earliest > *issue {
                self.stats.stall_mshr_full += earliest - *issue;
                *issue = earliest;
            }
            self.mshrs.retain(|m| m.ready_cyc > *issue);
        }
        let mut l3_miss = false;
        let lat = if self.l2.lookup(line).is_some() {
            self.prof.core.load_l2_lat
        } else {
            self.stats.l2_misses += 1;
            if self.l3.lookup(line).is_some() {
                self.l2.insert(line, *issue + self.prof.core.load_l3_lat, false);
                self.prof.core.load_l3_lat
            } else {
                l3_miss = true;
                self.stats.l3_misses += 1;
                self.l3.insert(line, *issue + self.prof.core.dram_lat, false);
                self.l2.insert(line, *issue + self.prof.core.dram_lat, false);
                self.prof.core.dram_lat
            }
        };
        let fill_done = *issue + lat + agu_extra + alias_pen + tlb_pen;
        self.l1.insert(line, fill_done, false);
        self.mshrs.push(MshrEntry { line, ready_cyc: fill_done });
        self.stats.mshr_occupancy_sum += self.mshrs.len() as u64;
        self.stats.mshr_samples += 1;
        (fill_done, true, l3_miss)
    }

    fn write_allocate_line(&mut self, line: u64, start: u64) {
        if self.l1.lookup(line).is_none() {
            let lat = if self.l2.lookup(line).is_some() {
                self.prof.core.load_l2_lat
            } else if self.l3.lookup(line).is_some() {
                self.l2.insert(line, start + self.prof.core.load_l3_lat, false);
                self.prof.core.load_l3_lat
            } else {
                self.l3.insert(line, start + self.prof.core.dram_lat, false);
                self.l2.insert(line, start + self.prof.core.dram_lat, false);
                self.prof.core.dram_lat
            };
            self.l1.insert(line, start + lat, false);
        }
    }

    fn step_load(&mut self, pc: usize, addr: u64, size: u8, addr_ready: u64, dispatch: u64, complex_agu: bool) -> (u64, bool, bool) {
        self.stats.l1_accesses += 1;
        let agu_extra = if complex_agu { 1 } else { 0 };
        let is_split = size > 1 && ((addr & 63) + (size as u64) > 64);
        if is_split {
            self.stats.line_splits += 1;
        }

        // 1. Check Store Queue for STLF / PSF / 4K aliasing
        let mut sq_match: Option<StoreEntry> = None;
        let mut sq_overlap_ready: u64 = 0;
        let mut alias_4k = false;
        let sq_len = self.sq.len();
        let load_end = addr.saturating_add(size as u64);
        for back in 1..=sq_len {
            let idx = (self.sq_head + sq_len - back) % sq_len;
            let st = self.sq[idx];
            if st.pc == usize::MAX || st.retire_cyc <= dispatch { continue; }
            if !is_split && st.addr == addr && st.size >= size {
                sq_match = Some(st);
                break;
            }
            if is_split {
                let st_end = st.addr.saturating_add(st.size as u64);
                if st.addr < load_end && addr < st_end {
                    sq_overlap_ready = sq_overlap_ready.max(st.data_ready);
                }
            }
            if (st.addr & 0xFFF) == (addr & 0xFFF) && st.addr != addr {
                alias_4k = true;
            }
        }
        if let Some(st) = sq_match {
            let psf_hit = self.prof.psf_entries > 0
                && self.psf_table.iter().any(|&(spc, lpc)| spc == st.pc && lpc == pc);
            if psf_hit {
                self.stats.stlf_psf_hits += 1;
                // Zen 3 PSF avoids waiting on unrelated older store addresses, but still
                // consumes a load AGU pipe and incurs store-to-load forwarding latency.
                let start = Self::reserve_pipe(&mut self.load_pipes, addr_ready.max(st.data_ready), &mut self.stats.stall_port_pressure);
                return (start + self.prof.stlf_psf_lat, false, false);
            } else {
                if self.prof.psf_entries > 0 {
                    let slot = self.psf_next % self.prof.psf_entries;
                    self.psf_table[slot] = (st.pc, pc);
                    self.psf_next += 1;
                }
                self.stats.stlf_sq_hits += 1;
                let start = Self::reserve_pipe(&mut self.load_pipes, addr_ready.max(st.data_ready), &mut self.stats.stall_port_pressure);
                return (start + self.prof.core.stlf_fast_lat, false, false);
            }
        }

        // 2. Reserve Load AGU pipe
        let effective_ready = addr_ready.max(sq_overlap_ready);
        let mut issue = Self::reserve_pipe(&mut self.load_pipes, effective_ready, &mut self.stats.stall_port_pressure);
        let alias_pen = if alias_4k {
            self.stats.stlf_4k_aliases += 1;
            self.prof.stlf_4k_alias_lat
        } else { 0 };

        // 3. Two-level dTLB lookup (L1 dTLB hit = 0c, L2 dTLB hit = +dtlb_l2_lat, page walk = +dtlb_miss_lat)
        let page1 = addr >> 12;
        let tlb_pen1 = self.lookup_tlb(page1);

        // 4-5. Cache hierarchy (MSHR coalescing -> L1D -> L2 -> L3 -> DRAM), including 64B line splits
        let line1 = addr >> 6;
        let (done1, m1a, m3a) = self.lookup_l1_demand(line1, &mut issue, agu_extra, alias_pen, tlb_pen1);
        let (done, l1_miss, l3_miss) = if is_split {
            self.stats.l1_accesses += 1;
            let last_addr = addr.saturating_add((size as u64).saturating_sub(1));
            let line2 = last_addr >> 6;
            let page2 = last_addr >> 12;
            let tlb_pen2 = if page2 != page1 { self.lookup_tlb(page2) } else { 0 };
            let mut issue2 = Self::reserve_pipe(&mut self.load_pipes, issue, &mut self.stats.stall_port_pressure);
            let (done2, m1b, m3b) = self.lookup_l1_demand(line2, &mut issue2, agu_extra, 0, tlb_pen2);
            (done1.max(done2) + self.prof.split_access_lat, m1a || m1b, m3a || m3b)
        } else {
            (done1, m1a, m3a)
        };

        // 6. Hardware stride prefetcher (PC-indexed)
        if self.prof.prefetch_depth > 0 {
            let slot_idx = pc & 63;
            let mut se = self.stride[slot_idx];
            if se.pc == pc && se.last_addr != 0 {
                let delta = addr as i64 - se.last_addr as i64;
                if delta != 0 && delta == se.stride {
                    se.conf = se.conf.saturating_add(1).min(8);
                } else {
                    se.stride = delta;
                    se.conf = 1;
                }
            } else {
                se.pc = pc;
                se.stride = 0;
                se.conf = 0;
            }
            se.last_addr = addr;
            self.stride[slot_idx] = se;

            if se.conf >= self.prof.prefetch_threshold && se.stride.abs() >= 8 && se.stride.abs() <= 4096 {
                let depth = self.prof.prefetch_depth;
                for d in 1..=depth {
                    let paddr = addr.wrapping_add((se.stride * d as i64) as u64);
                    self.issue_prefetch(paddr >> 6, issue, false);
                }
            }
        }

        (done, l1_miss, l3_miss)
    }

    fn step_store(&mut self, pc: usize, addr: u64, size: u8, addr_ready: u64, data_ready: u64, dispatch: u64) -> u64 {
        let is_split = size > 1 && ((addr & 63) + (size as u64) > 64);
        let sq_len = self.sq.len();
        let oldest = self.sq[self.sq_head].retire_cyc;
        let ready = addr_ready.max(data_ready).max(dispatch).max(oldest);
        let start = Self::reserve_pipe(&mut self.store_pipes, ready, &mut self.stats.stall_port_pressure);
        let split_pen = if is_split {
            self.stats.line_splits += 1;
            let _ = Self::reserve_pipe(&mut self.store_pipes, start, &mut self.stats.stall_port_pressure);
            self.prof.split_access_lat
        } else {
            0
        };
        let done = start + self.prof.core.store_lat + split_pen;
        // Write-allocate line(s) in L1/L2/L3 asynchronously
        let line1 = addr >> 6;
        self.write_allocate_line(line1, start);
        if is_split {
            let line2 = addr.saturating_add((size as u64).saturating_sub(1)) >> 6;
            self.write_allocate_line(line2, start);
        }
        let retire = self.last_retire.max(done);
        self.sq[self.sq_head] = StoreEntry { pc, addr, size, data_ready: done, retire_cyc: retire };
        self.sq_head = (self.sq_head + 1) % sq_len;
        done
    }
}

// ===========================================================================
// 6. Concrete x86-64 Functional Executor + Co-Simulator (`CpuSim`)

#[derive(Clone, Copy, Default)]
struct Flags {
    cf: bool,
    zf: bool,
    sf: bool,
    of: bool,
}

impl Flags {
    #[inline(always)]
    fn eval_cc(&self, cc: u8) -> bool {
        match cc & 0xF {
            0x0 => self.of,                             // O
            0x1 => !self.of,                            // NO
            0x2 => self.cf,                             // B / NAE / C
            0x3 => !self.cf,                            // AE / NB / NC
            0x4 => self.zf,                             // E / Z
            0x5 => !self.zf,                            // NE / NZ
            0x6 => self.cf || self.zf,                  // BE / NA
            0x7 => !self.cf && !self.zf,                // A / NBE
            0x8 => self.sf,                             // S
            0x9 => !self.sf,                            // NS
            0xA => false,                               // P (unused in integer kernels)
            0xB => true,                                // NP
            0xC => self.sf != self.of,                  // L / NGE
            0xD => self.sf == self.of,                  // GE / NL
            0xE => self.zf || (self.sf != self.of),     // LE / NG
            _ => !self.zf && (self.sf == self.of),      // G / NLE
        }
    }
}

#[inline(always)]
fn mask_w(v: u64, w: u8) -> u64 {
    match w {
        1 => v & 0xFF,
        2 => v & 0xFFFF,
        4 => v & 0xFFFF_FFFF,
        _ => v,
    }
}

#[inline(always)]
fn sign_bit(v: u64, w: u8) -> bool {
    match w {
        1 => (v & 0x80) != 0,
        2 => (v & 0x8000) != 0,
        4 => (v & 0x8000_0000) != 0,
        _ => (v & 0x8000_0000_0000_0000) != 0,
    }
}

#[inline(always)]
fn write_reg(regs: &mut [u64; 16], r: u8, val: u64, w: u8) {
    let idx = (r & 15) as usize;
    match w {
        1 => regs[idx] = (regs[idx] & !0xFF) | (val & 0xFF),
        2 => regs[idx] = (regs[idx] & !0xFFFF) | (val & 0xFFFF),
        4 => regs[idx] = val & 0xFFFF_FFFF, // 32-bit write zero-extends to 64-bit!
        _ => regs[idx] = val,
    }
}

#[inline(always)]
fn eval_alu(op: AluOp, a: u64, b: u64, w: u8, old_cf: bool) -> (u64, Flags) {
    let am = mask_w(a, w);
    let bm = mask_w(b, w);
    let bits: u32 = match w { 1 => 8, 2 => 16, 4 => 32, _ => 64 };
    match op {
        AluOp::Add | AluOp::Adc => {
            let cin = if op == AluOp::Adc && old_cf { 1u128 } else { 0u128 };
            let full = am as u128 + bm as u128 + cin;
            let res = mask_w(full as u64, w);
            let cf = (full >> bits) != 0;
            let sa = sign_bit(am, w);
            let sb = sign_bit(bm, w);
            let sr = sign_bit(res, w);
            let of = (sa == sb) && (sr != sa);
            (res, Flags { cf, zf: res == 0, sf: sr, of })
        }
        AluOp::Sub | AluOp::Cmp | AluOp::Sbb => {
            let bin = if op == AluOp::Sbb && old_cf { 1u128 } else { 0u128 };
            let sub = bm as u128 + bin;
            let cf = (am as u128) < sub;
            let res = mask_w((am as u128).wrapping_sub(sub) as u64, w);
            let sa = sign_bit(am, w);
            let sb = sign_bit(bm, w);
            let sr = sign_bit(res, w);
            let of = (sa != sb) && (sr != sa);
            (res, Flags { cf, zf: res == 0, sf: sr, of })
        }
        AluOp::And | AluOp::Test => {
            let res = mask_w(am & bm, w);
            (res, Flags { cf: false, zf: res == 0, sf: sign_bit(res, w), of: false })
        }
        AluOp::Or => {
            let res = mask_w(am | bm, w);
            (res, Flags { cf: false, zf: res == 0, sf: sign_bit(res, w), of: false })
        }
        AluOp::Xor => {
            let res = mask_w(am ^ bm, w);
            (res, Flags { cf: false, zf: res == 0, sf: sign_bit(res, w), of: false })
        }
    }
}

#[inline(always)]
fn eval_shift(op: ShiftOp, a: u64, cnt_raw: u8, w: u8, old_f: Flags) -> (u64, Flags) {
    let shift_mask = if w == 8 { 63 } else { 31 };
    let c = (cnt_raw & shift_mask) as u32;
    let am = mask_w(a, w);
    if c == 0 {
        return (am, old_f);
    }
    let res = match op {
        ShiftOp::Shl => mask_w(am.wrapping_shl(c), w),
        ShiftOp::Shr => mask_w(am.wrapping_shr(c), w),
        ShiftOp::Sar => match w {
            1 => mask_w(((am as i8).wrapping_shr(c)) as u64, 1),
            2 => mask_w(((am as i16).wrapping_shr(c)) as u64, 2),
            4 => mask_w(((am as i32).wrapping_shr(c)) as u64, 4),
            _ => ((am as i64).wrapping_shr(c)) as u64,
        },
        ShiftOp::Rol => match w {
            1 => (am as u8).rotate_left(c) as u64,
            2 => (am as u16).rotate_left(c) as u64,
            4 => (am as u32).rotate_left(c) as u64,
            _ => am.rotate_left(c),
        },
        ShiftOp::Ror => match w {
            1 => (am as u8).rotate_right(c) as u64,
            2 => (am as u16).rotate_right(c) as u64,
            4 => (am as u32).rotate_right(c) as u64,
            _ => am.rotate_right(c),
        },
    };
    let cf = match op {
        ShiftOp::Shl => sign_bit(am.wrapping_shl(c - 1), w),
        ShiftOp::Shr | ShiftOp::Sar => ((am.wrapping_shr(c - 1)) & 1) != 0,
        ShiftOp::Rol => (res & 1) != 0,
        ShiftOp::Ror => sign_bit(res, w),
    };
    (res, Flags { cf, zf: res == 0, sf: sign_bit(res, w), of: false })
}

#[inline(always)]
fn eval_mem_addr(regs: &[u64; 16], mem: &MemAddr, next_pc: usize) -> u64 {
    let mut a = if mem.rip_rel { next_pc as u64 } else { 0 };
    if let Some(b) = mem.base { a = a.wrapping_add(regs[b as usize]); }
    if let Some(i) = mem.index { a = a.wrapping_add(regs[i as usize].wrapping_shl(mem.scale as u32)); }
    a.wrapping_add(mem.disp as u64)
}

#[inline(always)]
fn mem_addr_ready(reg_ready: &[u64; 16], mem: &MemAddr, dispatch: u64) -> u64 {
    let mut r = dispatch;
    if let Some(b) = mem.base { r = r.max(reg_ready[b as usize]); }
    if let Some(i) = mem.index { r = r.max(reg_ready[i as usize]); }
    r
}

const RET_SENTINEL: u64 = 0xDEAD_BEEF_CAFE_0000;

/// Execute one SysV ABI call `prog(args[0..6]) -> rax`, updating `mem` and
/// advancing `ooo` cycle-accurately (if `record_timing` is true).
fn exec_call(
    prog: &DecodedProgram,
    mem: &mut SimMemory,
    ooo: &mut OoOMachine,
    args: [u64; 6],
    record_timing: bool,
    step_limit: u64,
) -> Result<u64, String> {
    let mut regs = [0u64; 16];
    regs[RDI as usize] = args[0];
    regs[RSI as usize] = args[1];
    regs[RDX as usize] = args[2];
    regs[RCX as usize] = args[3];
    regs[R8 as usize] = args[4];
    regs[R9 as usize] = args[5];
    let rsp0 = mem.initial_rsp();
    regs[RSP as usize] = rsp0 - 8;
    mem.write_u64(regs[RSP as usize], RET_SENTINEL, 8)?;
    let mut flags = Flags::default();
    let mut pc = 0usize;
    let mut steps = 0u64;

    if record_timing {
        ooo.stats.calls += 1;
        ooo.prev_was_cmp_test = false;
    }

    while steps < step_limit {
        steps += 1;
        let idx = *prog.pc_to_idx.get(pc).and_then(|o| o.as_ref())
            .ok_or_else(|| format!("pc 0x{pc:x} outside decoded instructions of `{}`", prog.name))?;
        let ins = &prog.insts[idx];
        let next_pc = ins.offset + ins.len;
        if record_timing {
            ooo.fetch_bytes(ins.len as u64);
        }

        // Dispatch & compute timing alongside exact functional execution.
        let mut l1_miss = false;
        let mut l3_miss = false;
        let mut br_miss = false;
        let mut inst_lat = 0u64;
        let mut this_is_cmp_test = false;

        match ins.kind {
            OpKind::Nop => {
                if record_timing {
                    let d = ooo.dispatch_uops(0);
                    ooo.retire_uops(0, d);
                }
                pc = next_pc;
            }
            OpKind::MovRR { dst, src, w } => {
                let v = regs[src as usize];
                write_reg(&mut regs, dst, v, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let src_r = d.max(ooo.reg_ready[src as usize]);
                    // Explicit RSP read/write forces stack-engine sync and cannot be MOV-eliminated.
                    let done = if ooo.prof.core.mov_elim && dst != src && w >= 4 && src != RSP && dst != RSP {
                        src_r // Zero-cycle rename-stage MOV elimination
                    } else {
                        let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, src_r, &mut ooo.stats.stall_port_pressure);
                        st + ooo.prof.core.alu_lat
                    };
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(src_r);
                }
                pc = next_pc;
            }
            OpKind::MovRI { dst, imm, w } => {
                write_reg(&mut regs, dst, imm, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let done = if imm == 0 && w >= 4 {
                        d // Zero-idiom / rename-time immediate zero
                    } else {
                        let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, d, &mut ooo.stats.stall_port_pressure);
                        st + ooo.prof.core.alu_lat
                    };
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(d);
                }
                pc = next_pc;
            }
            OpKind::MovRM { dst, mem: m, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let val = mem.read_u64(addr, w)?;
                write_reg(&mut regs, dst, val, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::MovMR { mem: m, src, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                mem.write_u64(addr, regs[src as usize], w)?;
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let dr = d.max(ooo.reg_ready[src as usize]);
                    let done = ooo.step_store(ins.offset, addr, w, ar, dr, d);
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar.max(dr));
                }
                pc = next_pc;
            }
            OpKind::MovMI { mem: m, imm, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                mem.write_u64(addr, imm, w)?;
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let done = ooo.step_store(ins.offset, addr, w, ar, d, d);
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::MovZxR { dst, src, src_w } => {
                let v = mask_w(regs[src as usize], src_w);
                write_reg(&mut regs, dst, v, 8);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[src as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::MovZxM { dst, mem: m, src_w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let val = mem.read_u64(addr, src_w)?;
                write_reg(&mut regs, dst, val, 8);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (done, m1, m3) = ooo.step_load(ins.offset, addr, src_w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::MovSxR { dst, src, src_w, dst_w } => {
                let raw = mask_w(regs[src as usize], src_w);
                let ext = match src_w {
                    1 => (raw as i8) as i64 as u64,
                    2 => (raw as i16) as i64 as u64,
                    _ => (raw as i32) as i64 as u64,
                };
                write_reg(&mut regs, dst, ext, dst_w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[src as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::MovSxM { dst, mem: m, src_w, dst_w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let raw = mem.read_u64(addr, src_w)?;
                let ext = match src_w {
                    1 => (raw as i8) as i64 as u64,
                    2 => (raw as i16) as i64 as u64,
                    _ => (raw as i32) as i64 as u64,
                };
                write_reg(&mut regs, dst, ext, dst_w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (done, m1, m3) = ooo.step_load(ins.offset, addr, src_w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::Lea { dst, mem: m, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                write_reg(&mut regs, dst, addr, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let lat = if m.is_complex() { ooo.prof.core.lea_complex_lat } else { ooo.prof.core.lea_simple_lat };
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, ar, &mut ooo.stats.stall_port_pressure);
                    let done = st + lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::PushR { src } => {
                regs[RSP as usize] = regs[RSP as usize].wrapping_sub(8);
                let addr = regs[RSP as usize];
                mem.write_u64(addr, regs[src as usize], 8)?;
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = d.max(ooo.reg_ready[RSP as usize]);
                    let dr = d.max(ooo.reg_ready[src as usize]);
                    let done = ooo.step_store(ins.offset, addr, 8, ar, dr, d);
                    // Stack engine tracks RSP delta without ALU latency while preserving explicit RSP deps
                    ooo.reg_ready[RSP as usize] = ar;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar.max(dr));
                }
                pc = next_pc;
            }
            OpKind::PushM { mem: m } => {
                // x86-64 PUSH m64 evaluates the source address using the OLD RSP before decrementing RSP.
                let src_addr = eval_mem_addr(&regs, &m, next_pc);
                let val = mem.read_u64(src_addr, 8)?;
                regs[RSP as usize] = regs[RSP as usize].wrapping_sub(8);
                let dst_addr = regs[RSP as usize];
                mem.write_u64(dst_addr, val, 8)?;
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let src_ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, src_addr, 8, src_ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let sp_ar = d.max(ooo.reg_ready[RSP as usize]);
                    let done = ooo.step_store(ins.offset, dst_addr, 8, sp_ar, ld_done, d);
                    ooo.reg_ready[RSP as usize] = sp_ar;
                    ooo.retire_uops(2, done);
                    inst_lat = done.saturating_sub(src_ar);
                }
                pc = next_pc;
            }
            OpKind::PopR { dst } => {
                let addr = regs[RSP as usize];
                let val = mem.read_u64(addr, 8)?;
                regs[RSP as usize] = addr.wrapping_add(8);
                regs[dst as usize] = val;
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = d.max(ooo.reg_ready[RSP as usize]);
                    let (done, m1, m3) = ooo.step_load(ins.offset, addr, 8, ar, d, false);
                    l1_miss = m1; l3_miss = m3;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.reg_ready[RSP as usize] = ar;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::AluRR { op, dst, src, w } => {
                let (res, f) = eval_alu(op, regs[dst as usize], regs[src as usize], w, flags.cf);
                flags = f;
                if !matches!(op, AluOp::Cmp | AluOp::Test) {
                    write_reg(&mut regs, dst, res, w);
                } else {
                    this_is_cmp_test = true;
                }
                if record_timing {
                    let is_zero = matches!(op, AluOp::Xor | AluOp::Sub) && dst == src && w >= 4;
                    let d = ooo.dispatch_uops(1);
                    let (done, lat) = if is_zero {
                        (d, 0) // Zeroing idiom: breaks register dependency at rename!
                    } else {
                        let mut sr = d.max(ooo.reg_ready[dst as usize]).max(ooo.reg_ready[src as usize]);
                        if matches!(op, AluOp::Adc | AluOp::Sbb) { sr = sr.max(ooo.flags_ready); }
                        let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                        let done = st + ooo.prof.core.alu_lat;
                        (done, done.saturating_sub(sr))
                    };
                    if !matches!(op, AluOp::Cmp | AluOp::Test) {
                        ooo.reg_ready[dst as usize] = done;
                    }
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = lat;
                }
                pc = next_pc;
            }
            OpKind::AluRI { op, dst, imm, w } => {
                let (res, f) = eval_alu(op, regs[dst as usize], imm as u64, w, flags.cf);
                flags = f;
                if !matches!(op, AluOp::Cmp | AluOp::Test) {
                    write_reg(&mut regs, dst, res, w);
                } else {
                    this_is_cmp_test = true;
                }
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let mut sr = d.max(ooo.reg_ready[dst as usize]);
                    if matches!(op, AluOp::Adc | AluOp::Sbb) { sr = sr.max(ooo.flags_ready); }
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    if !matches!(op, AluOp::Cmp | AluOp::Test) {
                        ooo.reg_ready[dst as usize] = done;
                    }
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::AluRM { op, dst, mem: m, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let mv = mem.read_u64(addr, w)?;
                let (res, f) = eval_alu(op, regs[dst as usize], mv, w, flags.cf);
                flags = f;
                if !matches!(op, AluOp::Cmp | AluOp::Test) {
                    write_reg(&mut regs, dst, res, w);
                } else {
                    this_is_cmp_test = true;
                }
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let sr = ld_done.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    if !matches!(op, AluOp::Cmp | AluOp::Test) {
                        ooo.reg_ready[dst as usize] = done;
                    }
                    ooo.flags_ready = done;
                    ooo.retire_uops(2, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::AluMR { op, mem: m, src, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let mv = mem.read_u64(addr, w)?;
                let (res, f) = eval_alu(op, mv, regs[src as usize], w, flags.cf);
                flags = f;
                let is_store = !matches!(op, AluOp::Cmp | AluOp::Test);
                if is_store {
                    mem.write_u64(addr, res, w)?;
                } else {
                    this_is_cmp_test = true;
                }
                if record_timing {
                    let uops = if is_store { 3 } else { 2 };
                    let d = ooo.dispatch_uops(uops);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let sr = ld_done.max(ooo.reg_ready[src as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let alu_done = st + ooo.prof.core.alu_lat;
                    ooo.flags_ready = alu_done;
                    let done = if is_store {
                        ooo.step_store(ins.offset, addr, w, ar, alu_done, d)
                    } else { alu_done };
                    ooo.retire_uops(uops, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::AluMI { op, mem: m, imm, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let mv = mem.read_u64(addr, w)?;
                let (res, f) = eval_alu(op, mv, imm as u64, w, flags.cf);
                flags = f;
                let is_store = !matches!(op, AluOp::Cmp | AluOp::Test);
                if is_store {
                    mem.write_u64(addr, res, w)?;
                } else {
                    this_is_cmp_test = true;
                }
                if record_timing {
                    let uops = if is_store { 3 } else { 2 };
                    let d = ooo.dispatch_uops(uops);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, ld_done, &mut ooo.stats.stall_port_pressure);
                    let alu_done = st + ooo.prof.core.alu_lat;
                    ooo.flags_ready = alu_done;
                    let done = if is_store {
                        ooo.step_store(ins.offset, addr, w, ar, alu_done, d)
                    } else { alu_done };
                    ooo.retire_uops(uops, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::IncR { dst, w } | OpKind::DecR { dst, w } => {
                let aop = if matches!(ins.kind, OpKind::IncR { .. }) { AluOp::Add } else { AluOp::Sub };
                let old_cf = flags.cf;
                let (res, mut f) = eval_alu(aop, regs[dst as usize], 1, w, false);
                f.cf = old_cf;
                flags = f;
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::NegR { dst, w } => {
                let (res, f) = eval_alu(AluOp::Sub, 0, regs[dst as usize], w, false);
                flags = f;
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::NotR { dst, w } => {
                let v = !regs[dst as usize];
                write_reg(&mut regs, dst, v, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::ShiftI { op, dst, imm, w } => {
                let (res, f) = eval_shift(op, regs[dst as usize], imm, w, flags);
                flags = f;
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.shift_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::ShiftCl { op, dst, w } => {
                let (res, f) = eval_shift(op, regs[dst as usize], (regs[RCX as usize] & 0xFF) as u8, w, flags);
                flags = f;
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[dst as usize]).max(ooo.reg_ready[RCX as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.shift_cl_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::ShiftVex { op, dst, src, cnt, w } => {
                let (res, _) = eval_shift(op, regs[src as usize], (regs[cnt as usize] & 0xFF) as u8, w, flags);
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[src as usize]).max(ooo.reg_ready[cnt as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.shift_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::ImulRR { dst, src, w } => {
                let res = mask_w(regs[dst as usize].wrapping_mul(regs[src as usize]), w);
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[dst as usize]).max(ooo.reg_ready[src as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.mul_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.mul_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::ImulRRI { dst, src, imm, w } => {
                let res = mask_w(regs[src as usize].wrapping_mul(imm as u64), w);
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[src as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.mul_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.mul_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::ImulRM { dst, mem: m, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let mv = mem.read_u64(addr, w)?;
                let res = mask_w(regs[dst as usize].wrapping_mul(mv), w);
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let sr = ld_done.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.mul_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.mul_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(2, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::Mul1 { src, w } => {
                let a = mask_w(regs[RAX as usize], w) as u128;
                let b = mask_w(regs[src as usize], w) as u128;
                let prod = a * b;
                let bits = (w as u32) * 8;
                write_reg(&mut regs, RAX, prod as u64, w);
                write_reg(&mut regs, RDX, (prod >> bits) as u64, w);
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let sr = d.max(ooo.reg_ready[RAX as usize]).max(ooo.reg_ready[src as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.mul_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.mul_lat + 1;
                    ooo.reg_ready[RAX as usize] = done;
                    ooo.reg_ready[RDX as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(2, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::Div1 { src, w, signed } => {
                let dv = mask_w(regs[src as usize], w);
                if dv == 0 { return Err(format!("divide by zero at 0x{:x}", ins.offset)); }
                let bits = (w as u32) * 8;
                if signed {
                    let num = ((regs[RDX as usize] as i128) << bits) | (mask_w(regs[RAX as usize], w) as i128);
                    let den = if w == 4 { (dv as i32) as i128 } else { (dv as i64) as i128 };
                    write_reg(&mut regs, RAX, (num / den) as u64, w);
                    write_reg(&mut regs, RDX, (num % den) as u64, w);
                } else {
                    let num = ((mask_w(regs[RDX as usize], w) as u128) << bits) | (mask_w(regs[RAX as usize], w) as u128);
                    let den = dv as u128;
                    write_reg(&mut regs, RAX, (num / den) as u64, w);
                    write_reg(&mut regs, RDX, (num % den) as u64, w);
                }
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let sr = d.max(ooo.reg_ready[RAX as usize]).max(ooo.reg_ready[RDX as usize]).max(ooo.reg_ready[src as usize]);
                    let start = sr.max(ooo.div_pipe);
                    if start > sr { ooo.stats.stall_port_pressure += start - sr; }
                    ooo.div_pipe = start + (ooo.prof.core.div_lat / 2).max(1);
                    let done = start + ooo.prof.core.div_lat;
                    ooo.reg_ready[RAX as usize] = done;
                    ooo.reg_ready[RDX as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(2, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::BitCountR { op, dst, src, w } => {
                let v = mask_w(regs[src as usize], w);
                let bits = (w as u32) * 8;
                let res: u64 = match op {
                    BitOp::Popcnt => v.count_ones() as u64,
                    BitOp::Tzcnt => if v == 0 { bits as u64 } else { v.trailing_zeros() as u64 },
                    BitOp::Lzcnt => if v == 0 { bits as u64 } else { (v.leading_zeros() - (64 - bits)) as u64 },
                    BitOp::Bsf => if v == 0 { regs[dst as usize] } else { v.trailing_zeros() as u64 },
                    BitOp::Bsr => if v == 0 { regs[dst as usize] } else { (63 - v.leading_zeros()) as u64 },
                };
                flags.zf = v == 0;
                flags.cf = matches!(op, BitOp::Tzcnt | BitOp::Lzcnt) && v == 0;
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[src as usize]);
                    let lat = match op {
                        BitOp::Popcnt => ooo.prof.core.popcnt_lat,
                        BitOp::Tzcnt | BitOp::Bsf => ooo.prof.core.tzcnt_lat,
                        BitOp::Lzcnt | BitOp::Bsr => ooo.prof.core.lzcnt_lat,
                    };
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(1, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::BitCountM { op, dst, mem: m, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let v = mask_w(mem.read_u64(addr, w)?, w);
                let bits = (w as u32) * 8;
                let res: u64 = match op {
                    BitOp::Popcnt => v.count_ones() as u64,
                    BitOp::Tzcnt => if v == 0 { bits as u64 } else { v.trailing_zeros() as u64 },
                    BitOp::Lzcnt => if v == 0 { bits as u64 } else { (v.leading_zeros() - (64 - bits)) as u64 },
                    BitOp::Bsf => if v == 0 { regs[dst as usize] } else { v.trailing_zeros() as u64 },
                    BitOp::Bsr => if v == 0 { regs[dst as usize] } else { (63 - v.leading_zeros()) as u64 },
                };
                flags.zf = v == 0;
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let lat = match op {
                        BitOp::Popcnt => ooo.prof.core.popcnt_lat,
                        BitOp::Tzcnt | BitOp::Bsf => ooo.prof.core.tzcnt_lat,
                        BitOp::Lzcnt | BitOp::Bsr => ooo.prof.core.lzcnt_lat,
                    };
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, ld_done, &mut ooo.stats.stall_port_pressure);
                    let done = st + lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.flags_ready = done;
                    ooo.retire_uops(2, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::Bswap { dst, w } => {
                let res = if w == 4 { (regs[dst as usize] as u32).swap_bytes() as u64 } else { regs[dst as usize].swap_bytes() };
                write_reg(&mut regs, dst, res, w);
                if record_timing {
                    let u = ooo.prof.core.bswap_uops.max(1);
                    let d = ooo.dispatch_uops(u);
                    let sr = d.max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.bswap_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(u, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::CmovRR { cc, dst, src, w } => {
                if flags.eval_cc(cc) {
                    let v = regs[src as usize];
                    write_reg(&mut regs, dst, v, w);
                } else if w == 4 {
                    let v = regs[dst as usize];
                    write_reg(&mut regs, dst, v, 4);
                }
                if record_timing {
                    let u = ooo.prof.core.cmov_uops.max(1);
                    let d = ooo.dispatch_uops(u);
                    let sr = d.max(ooo.reg_ready[dst as usize]).max(ooo.reg_ready[src as usize]).max(ooo.flags_ready);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.cmov_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(u, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::CmovRM { cc, dst, mem: m, w } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                let mv = mem.read_u64(addr, w)?;
                if flags.eval_cc(cc) {
                    write_reg(&mut regs, dst, mv, w);
                } else if w == 4 {
                    let v = regs[dst as usize];
                    write_reg(&mut regs, dst, v, 4);
                }
                if record_timing {
                    let u = ooo.prof.core.cmov_uops.max(1) + 1;
                    let d = ooo.dispatch_uops(u);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, w, ar, d, m.has_agu_extra());
                    l1_miss = m1; l3_miss = m3;
                    let sr = ld_done.max(ooo.reg_ready[dst as usize]).max(ooo.flags_ready);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.cmov_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(u, done);
                    inst_lat = done.saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::SetccR { cc, dst } => {
                let v = if flags.eval_cc(cc) { 1u64 } else { 0u64 };
                write_reg(&mut regs, dst, v, 1);
                if record_timing {
                    let u = ooo.prof.core.setcc_uops.max(1);
                    let d = ooo.dispatch_uops(u);
                    // Partial 8-bit write on dst depends on flags (and dst if not cleared)
                    let sr = d.max(ooo.flags_ready).max(ooo.reg_ready[dst as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.setcc_lat;
                    ooo.reg_ready[dst as usize] = done;
                    ooo.retire_uops(u, done);
                    inst_lat = done.saturating_sub(sr);
                }
                pc = next_pc;
            }
            OpKind::Jcc { cc, target } => {
                let taken = flags.eval_cc(cc);
                if record_timing {
                    ooo.stats.cond_branches += 1;
                    let fused = ooo.prof.macro_fusion && ooo.prev_was_cmp_test;
                    let u = if fused { 0 } else { 1 };
                    let d = ooo.dispatch_uops(u);
                    let sr = d.max(ooo.flags_ready);
                    let resolve = if fused {
                        sr
                    } else {
                        let st = OoOMachine::reserve_pipe(&mut ooo.branch_pipes, sr, &mut ooo.stats.stall_port_pressure);
                        st + 1
                    };
                    let correct = ooo.bp.predict_and_update(ins.offset, taken);
                    if !correct {
                        br_miss = true;
                        ooo.stats.branch_misses += 1;
                        let resume = resolve + ooo.prof.core.branch_mispredict_cost;
                        if resume > ooo.fetch_cyc {
                            ooo.stats.stall_branch_misp += resume - ooo.fetch_cyc;
                            ooo.fetch_cyc = resume;
                            ooo.uops_this_cyc = 0;
                            ooo.bytes_this_cyc = 0;
                        }
                        inst_lat = ooo.prof.core.branch_mispredict_cost;
                    } else {
                        inst_lat = resolve.saturating_sub(sr);
                        if taken {
                            // Taken conditional branch ends the current front-end fetch packet
                            ooo.end_fetch_packet(d, 1);
                        }
                    }
                    ooo.retire_uops(u, resolve);
                } else {
                    // Still train branch predictor during warmup!
                    let _ = ooo.bp.predict_and_update(ins.offset, taken);
                }
                pc = if taken { target } else { next_pc };
            }
            OpKind::Jmp { target } => {
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let st = OoOMachine::reserve_pipe(&mut ooo.branch_pipes, d, &mut ooo.stats.stall_port_pressure);
                    ooo.retire_uops(1, st + 1);
                    if target != next_pc {
                        // Taken unconditional branch ends the current front-end fetch packet
                        ooo.end_fetch_packet(d, 1);
                    }
                }
                pc = target;
            }
            OpKind::CallRel { target } => {
                regs[RSP as usize] = regs[RSP as usize].wrapping_sub(8);
                let addr = regs[RSP as usize];
                mem.write_u64(addr, next_pc as u64, 8)?;
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let sp_ar = d.max(ooo.reg_ready[RSP as usize]);
                    let st_done = ooo.step_store(ins.offset, addr, 8, sp_ar, d, d);
                    let br_start = OoOMachine::reserve_pipe(&mut ooo.branch_pipes, d, &mut ooo.stats.stall_port_pressure);
                    let done = st_done.max(br_start + 1);
                    ooo.reg_ready[RSP as usize] = sp_ar;
                    ooo.retire_uops(2, done);
                    // Call redirects front-end fetch (RAS push + target fetch bubble)
                    ooo.end_fetch_packet(d, 1);
                    inst_lat = done.saturating_sub(d);
                }
                pc = target;
            }
            OpKind::Ret => {
                let addr = regs[RSP as usize];
                let ret_addr = mem.read_u64(addr, 8)?;
                regs[RSP as usize] = addr.wrapping_add(8);
                if record_timing {
                    let d = ooo.dispatch_uops(2);
                    let sp_ar = d.max(ooo.reg_ready[RSP as usize]);
                    let (ld_done, m1, m3) = ooo.step_load(ins.offset, addr, 8, sp_ar, d, false);
                    l1_miss = m1; l3_miss = m3;
                    let br_start = OoOMachine::reserve_pipe(&mut ooo.branch_pipes, d, &mut ooo.stats.stall_port_pressure);
                    let done = ld_done.max(br_start + 1);
                    ooo.reg_ready[RSP as usize] = sp_ar;
                    ooo.retire_uops(2, done);
                    // Return redirects front-end fetch via Return Address Stack (Zen 3: ~2c throughput on internal call/ret)
                    let bubble = if ret_addr == RET_SENTINEL { 1 } else { 2 };
                    ooo.end_fetch_packet(d, bubble);
                    inst_lat = done.saturating_sub(d);
                }
                if ret_addr == RET_SENTINEL {
                    return Ok(regs[RAX as usize]);
                }
                pc = ret_addr as usize;
            }
            OpKind::Prefetch { mem: m } => {
                let addr = eval_mem_addr(&regs, &m, next_pc);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let ar = mem_addr_ready(&ooo.reg_ready, &m, d);
                    let issue = OoOMachine::reserve_pipe(&mut ooo.load_pipes, ar, &mut ooo.stats.stall_port_pressure);
                    if mem.is_mapped(addr) {
                        ooo.issue_prefetch(addr >> 6, issue, true);
                    }
                    ooo.retire_uops(1, issue + 1);
                    inst_lat = (issue + 1).saturating_sub(ar);
                }
                pc = next_pc;
            }
            OpKind::Cqo { w } => {
                let sign = sign_bit(regs[RAX as usize], w);
                write_reg(&mut regs, RDX, if sign { u64::MAX } else { 0 }, w);
                if record_timing {
                    let d = ooo.dispatch_uops(1);
                    let sr = d.max(ooo.reg_ready[RAX as usize]);
                    let st = OoOMachine::reserve_pipe(&mut ooo.alu_pipes, sr, &mut ooo.stats.stall_port_pressure);
                    let done = st + ooo.prof.core.alu_lat;
                    ooo.reg_ready[RDX as usize] = done;
                    ooo.retire_uops(1, done);
                }
                pc = next_pc;
            }
        }

        if record_timing {
            ooo.prev_was_cmp_test = this_is_cmp_test;
            ooo.stats.instructions += 1;
            let e = ooo.stats.hotspots.entry(ins.offset).or_insert_with(|| PcHotspot {
                offset: ins.offset,
                mnemonic: ins.mnemonic,
                ..Default::default()
            });
            e.execs += 1;
            if l1_miss { e.l1_misses += 1; }
            if l3_miss { e.l3_misses += 1; }
            if br_miss { e.branch_misses += 1; }
            e.latency_sum += inst_lat;
        }
    }

    Err(format!("step limit ({step_limit}) exceeded executing `{}`", prog.name))
}

// ===========================================================================
// 7. Deterministic Workload Drivers (Shared with Native `--validate` Harness)

#[derive(Clone, Debug)]
enum WorkloadKind {
    Eytzinger(usize),
    Stree(usize),
    Sparse(usize),
    UnionFind(usize),
    Swiss { cap: usize, hit: bool },
    RobinHood { cap: usize, hit: bool },
    Scan(usize),
}

impl WorkloadKind {
    fn label(&self) -> String {
        match self {
            WorkloadKind::Eytzinger(n) => {
                let kb = ((*n + 1) * 8) / 1024;
                if kb >= 1024 { format!("eytzinger(N={n}, {}MiB)", kb / 1024) }
                else { format!("eytzinger(N={n}, {}KiB)", kb.max(1)) }
            }
            WorkloadKind::Stree(n) => {
                let num_nodes = (*n).max(8).div_ceil(8);
                let cap = num_nodes * 8;
                let kb = (cap * 8) / 1024;
                if kb >= 1024 { format!("stree(N={cap}, {}MiB)", kb / 1024) }
                else { format!("stree(N={cap}, {}KiB)", kb.max(1)) }
            }
            WorkloadKind::Sparse(cap) => format!("sparse(cap={cap})"),
            WorkloadKind::UnionFind(n) => format!("uf(N={n})"),
            WorkloadKind::Swiss { cap, hit } => {
                if *hit { format!("swiss(cap={cap})") } else { format!("swiss-miss(cap={cap})") }
            }
            WorkloadKind::RobinHood { cap, hit } => {
                if *hit { format!("rh(cap={cap})") } else { format!("rh-miss(cap={cap})") }
            }
            WorkloadKind::Scan(len) => format!("scan(len={len}B)"),
        }
    }
}

fn parse_workloads(spec: &str, sym_hint: &str) -> Result<Vec<WorkloadKind>, String> {
    let s = spec.trim();
    if s == "auto" {
        let low = sym_hint.to_ascii_lowercase();
        if low.contains("eytz") { return Ok(vec![WorkloadKind::Eytzinger(1023)]); }
        if low.contains("stree") { return Ok(vec![WorkloadKind::Stree(1024)]); }
        if low.contains("sparse") { return Ok(vec![WorkloadKind::Sparse(1024)]); }
        if low.contains("uf_") { return Ok(vec![WorkloadKind::UnionFind(4096)]); }
        if low.contains("swiss") { return Ok(vec![WorkloadKind::Swiss { cap: 1024, hit: true }]); }
        if low.contains("rh_") || low.contains("robin") { return Ok(vec![WorkloadKind::RobinHood { cap: 1024, hit: true }]); }
        return Ok(vec![WorkloadKind::Scan(4096)]);
    }
    if s == "eytzinger-sweep" {
        return Ok(vec![
            WorkloadKind::Eytzinger(1023),    // L1: 8 KiB
            WorkloadKind::Eytzinger(16383),   // L2: 128 KiB
            WorkloadKind::Eytzinger(524287),  // L3: 4 MiB
        ]);
    }
    if let Some(rest) = s.strip_prefix("eytzinger:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad eytzinger size `{rest}`"))?;
        return Ok(vec![WorkloadKind::Eytzinger(n.max(7))]);
    }
    if s == "eytzinger" { return Ok(vec![WorkloadKind::Eytzinger(1023)]); }
    if s == "stree-sweep" {
        return Ok(vec![
            WorkloadKind::Stree(1024),    // L1: 8 KiB
            WorkloadKind::Stree(16384),   // L2: 128 KiB
            WorkloadKind::Stree(524288),  // L3: 4 MiB
        ]);
    }
    if let Some(rest) = s.strip_prefix("stree:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad stree size `{rest}`"))?;
        return Ok(vec![WorkloadKind::Stree(n.max(8))]);
    }
    if s == "stree" { return Ok(vec![WorkloadKind::Stree(1024)]); }
    if let Some(rest) = s.strip_prefix("sparse:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad sparse cap `{rest}`"))?;
        return Ok(vec![WorkloadKind::Sparse(n.max(16))]);
    }
    if s == "sparse" { return Ok(vec![WorkloadKind::Sparse(1024)]); }
    if let Some(rest) = s.strip_prefix("uf:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad uf size `{rest}`"))?;
        return Ok(vec![WorkloadKind::UnionFind(n.max(16))]);
    }
    if s == "uf" { return Ok(vec![WorkloadKind::UnionFind(4096)]); }
    if let Some(rest) = s.strip_prefix("swiss-miss:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad swiss-miss cap `{rest}`"))?;
        return Ok(vec![WorkloadKind::Swiss { cap: n.max(16), hit: false }]);
    }
    if s == "swiss-miss" { return Ok(vec![WorkloadKind::Swiss { cap: 1024, hit: false }]); }
    if let Some(rest) = s.strip_prefix("swiss:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad swiss cap `{rest}`"))?;
        return Ok(vec![WorkloadKind::Swiss { cap: n.max(16), hit: true }]);
    }
    if s == "swiss" { return Ok(vec![WorkloadKind::Swiss { cap: 1024, hit: true }]); }
    if let Some(rest) = s.strip_prefix("rh-miss:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad rh-miss cap `{rest}`"))?;
        return Ok(vec![WorkloadKind::RobinHood { cap: n.max(16), hit: false }]);
    }
    if s == "rh-miss" { return Ok(vec![WorkloadKind::RobinHood { cap: 1024, hit: false }]); }
    if let Some(rest) = s.strip_prefix("rh:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad rh cap `{rest}`"))?;
        return Ok(vec![WorkloadKind::RobinHood { cap: n.max(16), hit: true }]);
    }
    if s == "rh" { return Ok(vec![WorkloadKind::RobinHood { cap: 1024, hit: true }]); }
    if let Some(rest) = s.strip_prefix("scan:") {
        let n = rest.parse::<usize>().map_err(|_| format!("bad scan len `{rest}`"))?;
        return Ok(vec![WorkloadKind::Scan(n.max(16))]);
    }
    if s == "scan" { return Ok(vec![WorkloadKind::Scan(4096)]); }
    Err(format!("unknown workload `{spec}` (expected eytzinger:N, eytzinger-sweep, stree:N, stree-sweep, sparse:CAP, uf:N, swiss:CAP, swiss-miss:CAP, rh:CAP, rh-miss:CAP, or scan:LEN)"))
}

fn build_eytzinger(sorted: &[u64], eytz: &mut [u64], n: usize, mut i: usize, k: usize) -> usize {
    if k <= n {
        i = build_eytzinger(sorted, eytz, n, i, 2 * k);
        eytz[k] = sorted[i];
        i += 1;
        i = build_eytzinger(sorted, eytz, n, i, 2 * k + 1);
    }
    i
}

fn build_stree(buf: &mut [u64], num_nodes: usize, node: usize, next_val: &mut u64) {
    if node >= num_nodes {
        return;
    }
    for j in 0..8 {
        build_stree(buf, num_nodes, 9 * node + j + 1, next_val);
        buf[8 * node + j] = *next_val;
        *next_val += 2;
    }
    build_stree(buf, num_nodes, 9 * node + 9, next_val);
}

fn build_robin_hood(cap_p2: usize, nkeys: usize) -> (Vec<u64>, Vec<u64>) {
    let mask = cap_p2 - 1;
    let mut meta = vec![0u64; cap_p2];
    let mut kv = vec![0u64; 2 * cap_p2];
    for i in 0..nkeys {
        let mut cur_k = ((i as u64) + 1) * 2;
        let mut cur_v = cur_k.wrapping_mul(3).wrapping_add(7);
        let hx = cur_k.wrapping_mul(0x9e3779b97f4a7c15);
        let h = hx ^ (hx >> 32);
        let mut idx = (h as usize) & mask;
        let mut cur_tag = 1u64;
        loop {
            let occ = meta[idx];
            if occ == 0 {
                meta[idx] = cur_tag;
                kv[idx * 2] = cur_k;
                kv[idx * 2 + 1] = cur_v;
                break;
            }
            if occ < cur_tag {
                meta[idx] = cur_tag;
                std::mem::swap(&mut kv[idx * 2], &mut cur_k);
                std::mem::swap(&mut kv[idx * 2 + 1], &mut cur_v);
                cur_tag = occ;
            }
            idx = (idx + 1) & mask;
            cur_tag += 1;
        }
    }
    (meta, kv)
}

#[derive(Clone, Debug)]
struct SimOutcome {
    workload: String,
    symbol: String,
    checksum: u64,
    stats: SimStats,
}

fn simulate_workload(
    prog: &DecodedProgram,
    prof: &FullProfile,
    wl: &WorkloadKind,
    queries: u64,
) -> Result<SimOutcome, String> {
    let mut mem = SimMemory::new();
    let mut ooo = OoOMachine::new(prof.clone());

    match *wl {
        WorkloadKind::Eytzinger(n) => {
            let sorted: Vec<u64> = (0..n).map(|i| (i as u64) * 2 + 1).collect();
            let mut eytz = vec![0u64; n + 2];
            build_eytzinger(&sorted, &mut eytz, n, 0, 1);
            let bytes: Vec<u8> = eytz.iter().flat_map(|w| w.to_le_bytes()).collect();
            let base = mem.alloc_aligned(bytes.len());
            mem.write_bytes(base, &bytes);
            ooo.warm_buffer(base, bytes.len());

            let mod_val = (2 * n + 2) as u64;
            let warmup = (queries / 4).clamp(64, 512);
            let mut r = 0x9e3779b97f4a7c15u64;
            let mut acc = 0u64;
            for _ in 0..warmup {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let key = (r ^ acc) % mod_val;
                acc = acc.wrapping_add(exec_call(prog, &mut mem, &mut ooo, [base, (n + 1) as u64, key, 0, 0, 0], false, 200_000)?);
            }
            // Start measured phase with warm caches & warm branch predictor!
            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            r = 0x9e3779b97f4a7c15u64 ^ 1234567u64;
            acc = 0;
            for _ in 0..queries {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let key = (r ^ acc) % mod_val;
                // Dependent key chain (`acc += ret; key = f(r ^ acc)`); caller loop overhead
                // itself is subtracted via the empty-callee baseline in `--validate`.
                let rax_ready = ooo.reg_ready[RAX as usize];
                ooo.reg_ready[RDX as usize] = ooo.fetch_cyc.max(rax_ready);
                ooo.reg_ready[RDI as usize] = ooo.fetch_cyc;
                ooo.reg_ready[RSI as usize] = ooo.fetch_cyc;
                let res = exec_call(prog, &mut mem, &mut ooo, [base, (n + 1) as u64, key, 0, 0, 0], true, 200_000)?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions; // exact retired uops tracked in ROB; also expose cleanly
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
        WorkloadKind::Stree(n) => {
            let num_nodes = n.max(8).div_ceil(8);
            let cap = num_nodes * 8;
            let mut stree = vec![0u64; cap];
            let mut next_val = 1u64;
            build_stree(&mut stree, num_nodes, 0, &mut next_val);
            let bytes: Vec<u8> = stree.iter().flat_map(|w| w.to_le_bytes()).collect();
            let base = mem.alloc_aligned(bytes.len());
            mem.write_bytes(base, &bytes);
            ooo.warm_buffer(base, bytes.len());

            let mod_val = (2 * cap + 2) as u64;
            let warmup = (queries / 4).clamp(64, 512);
            let mut r = 0x9e3779b97f4a7c15u64;
            let mut acc = 0u64;
            for _ in 0..warmup {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let key = (r ^ acc) % mod_val;
                acc = acc.wrapping_add(exec_call(prog, &mut mem, &mut ooo, [base, cap as u64, key, 0, 0, 0], false, 200_000)?);
            }
            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            r = 0x9e3779b97f4a7c15u64 ^ 1234567u64;
            acc = 0;
            for _ in 0..queries {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let key = (r ^ acc) % mod_val;
                let rax_ready = ooo.reg_ready[RAX as usize];
                ooo.reg_ready[RDX as usize] = ooo.fetch_cyc.max(rax_ready);
                ooo.reg_ready[RDI as usize] = ooo.fetch_cyc;
                ooo.reg_ready[RSI as usize] = ooo.fetch_cyc;
                let res = exec_call(prog, &mut mem, &mut ooo, [base, cap as u64, key, 0, 0, 0], true, 200_000)?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions;
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
        WorkloadKind::Sparse(cap) => {
            let cap_p2 = cap.next_power_of_two();
            let mut dense = vec![0u64; cap_p2];
            let mut sparse = vec![0u64; cap_p2];
            let mut n = 0usize;
            for x in (0..cap_p2).step_by(2) {
                dense[n] = x as u64;
                sparse[x] = n as u64;
                n += 1;
            }
            let d_bytes: Vec<u8> = dense.iter().flat_map(|w| w.to_le_bytes()).collect();
            let s_bytes: Vec<u8> = sparse.iter().flat_map(|w| w.to_le_bytes()).collect();
            let d_base = mem.alloc_aligned(d_bytes.len());
            mem.write_bytes(d_base, &d_bytes);
            ooo.warm_buffer(d_base, d_bytes.len());
            let s_base = mem.alloc_aligned(s_bytes.len());
            mem.write_bytes(s_base, &s_bytes);
            ooo.warm_buffer(s_base, s_bytes.len());

            let mask = (cap_p2 - 1) as u64;
            let warmup = (queries / 4).clamp(64, 512);
            let mut r = 0xfeedfacecafebeefu64;
            let mut acc = 0u64;
            for _ in 0..warmup {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let x = (r ^ acc) & mask;
                acc = acc.wrapping_add(exec_call(prog, &mut mem, &mut ooo, [d_base, cap_p2 as u64, s_base, cap_p2 as u64, n as u64, x], false, 200_000)?);
            }
            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            r = 0xfeedfacecafebeefu64 ^ 99991u64;
            acc = 0;
            for _ in 0..queries {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let x = (r ^ acc) & mask;
                let rax_ready = ooo.reg_ready[RAX as usize];
                ooo.reg_ready[R9 as usize] = ooo.fetch_cyc.max(rax_ready);
                for reg in [RDI, RSI, RDX, RCX, R8] { ooo.reg_ready[reg as usize] = ooo.fetch_cyc; }
                let res = exec_call(prog, &mut mem, &mut ooo, [d_base, cap_p2 as u64, s_base, cap_p2 as u64, n as u64, x], true, 200_000)?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions;
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
        WorkloadKind::UnionFind(n) => {
            // Shallow trees of depth ~4
            let mut parent = vec![0u64; n];
            for i in 0..n {
                parent[i] = if i % 8 == 0 { i as u64 } else { (i - 1) as u64 };
            }
            let bytes: Vec<u8> = parent.iter().flat_map(|w| w.to_le_bytes()).collect();
            let base = mem.alloc_aligned(bytes.len());
            mem.write_bytes(base, &bytes);
            ooo.warm_buffer(base, bytes.len());

            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            let mut r = 0x123456789abcdef1u64;
            let mut acc = 0u64;
            for _ in 0..queries {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let x = (r ^ acc) % (n as u64);
                let rax_ready = ooo.reg_ready[RAX as usize];
                ooo.reg_ready[RCX as usize] = ooo.fetch_cyc.max(rax_ready);
                let res = exec_call(prog, &mut mem, &mut ooo, [base, n as u64, n as u64, x, 0, 0], true, 200_000)?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions;
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
        WorkloadKind::Swiss { cap, hit } => {
            let cap_p2 = cap.max(16).next_power_of_two();
            let ng = cap_p2 >> 3;
            let nkeys = (cap_p2 * 3) / 4; // 75% load factor
            let mut ctrl = vec![0x8080_8080_8080_8080u64; ng];
            let mut kv = vec![0u64; 2 * cap_p2];
            for i in 0..nkeys {
                let key = ((i as u64) + 1) * 2;
                let val = key.wrapping_mul(3).wrapping_add(7);
                let hx = key.wrapping_mul(0x9e3779b97f4a7c15);
                let h = hx ^ (hx >> 32);
                let h2 = h & 0x7f;
                let mut g = ((h >> 7) as usize) & (ng - 1);
                let mut step = 0usize;
                loop {
                    let w = ctrl[g];
                    let emp = w & !(w << 1) & 0x8080_8080_8080_8080;
                    if emp != 0 {
                        let lane = (emp.trailing_zeros() as usize) >> 3;
                        let sh = lane << 3;
                        ctrl[g] = (w & !(0xffu64 << sh)) | (h2 << sh);
                        let slot = (g << 3) + lane;
                        kv[slot * 2] = key;
                        kv[slot * 2 + 1] = val;
                        break;
                    }
                    step += 1;
                    g = (g + step) & (ng - 1);
                }
            }
            let c_bytes: Vec<u8> = ctrl.iter().flat_map(|w| w.to_le_bytes()).collect();
            let kv_bytes: Vec<u8> = kv.iter().flat_map(|w| w.to_le_bytes()).collect();
            let c_base = mem.alloc_aligned(c_bytes.len());
            mem.write_bytes(c_base, &c_bytes);
            ooo.warm_buffer(c_base, c_bytes.len());
            let kv_base = mem.alloc_aligned(kv_bytes.len());
            mem.write_bytes(kv_base, &kv_bytes);
            ooo.warm_buffer(kv_base, kv_bytes.len());

            const FALLBACK: u64 = 0xdead_beef;
            let warmup = (queries / 4).clamp(64, 512);
            let mut r = 0x517cc1b727220a95u64;
            let mut acc = 0u64;
            for _ in 0..warmup {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let idx = (r ^ acc) % (nkeys as u64);
                let key = if hit { (idx + 1) * 2 } else { (idx + 1) * 2 + 1 };
                acc = acc.wrapping_add(exec_call(
                    prog, &mut mem, &mut ooo,
                    [c_base, ng as u64, kv_base, (2 * cap_p2) as u64, key, FALLBACK],
                    false, 200_000,
                )?);
            }
            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            r = 0x517cc1b727220a95u64 ^ 77773u64;
            acc = 0;
            for _ in 0..queries {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let idx = (r ^ acc) % (nkeys as u64);
                let key = if hit { (idx + 1) * 2 } else { (idx + 1) * 2 + 1 };
                let rax_ready = ooo.reg_ready[RAX as usize];
                ooo.reg_ready[R8 as usize] = ooo.fetch_cyc.max(rax_ready);
                for reg in [RDI, RSI, RDX, RCX, R9] { ooo.reg_ready[reg as usize] = ooo.fetch_cyc; }
                let res = exec_call(
                    prog, &mut mem, &mut ooo,
                    [c_base, ng as u64, kv_base, (2 * cap_p2) as u64, key, FALLBACK],
                    true, 200_000,
                )?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions;
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
        WorkloadKind::RobinHood { cap, hit } => {
            let cap_p2 = cap.max(16).next_power_of_two();
            let nkeys = (cap_p2 * 3) / 4; // 75% load factor
            let (meta, kv) = build_robin_hood(cap_p2, nkeys);
            let m_bytes: Vec<u8> = meta.iter().flat_map(|w| w.to_le_bytes()).collect();
            let kv_bytes: Vec<u8> = kv.iter().flat_map(|w| w.to_le_bytes()).collect();
            let m_base = mem.alloc_aligned(m_bytes.len());
            mem.write_bytes(m_base, &m_bytes);
            ooo.warm_buffer(m_base, m_bytes.len());
            let kv_base = mem.alloc_aligned(kv_bytes.len());
            mem.write_bytes(kv_base, &kv_bytes);
            ooo.warm_buffer(kv_base, kv_bytes.len());

            const FALLBACK: u64 = 0xdead_beef;
            let warmup = (queries / 4).clamp(64, 512);
            let mut r = 0x517cc1b727220a95u64;
            let mut acc = 0u64;
            for _ in 0..warmup {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let idx = (r ^ acc) % (nkeys as u64);
                let key = if hit { (idx + 1) * 2 } else { (idx + 1) * 2 + 1 };
                acc = acc.wrapping_add(exec_call(
                    prog, &mut mem, &mut ooo,
                    [m_base, cap_p2 as u64, kv_base, (2 * cap_p2) as u64, key, FALLBACK],
                    false, 200_000,
                )?);
            }
            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            r = 0x517cc1b727220a95u64 ^ 77773u64;
            acc = 0;
            for _ in 0..queries {
                r ^= r << 13; r ^= r >> 7; r ^= r << 17;
                let idx = (r ^ acc) % (nkeys as u64);
                let key = if hit { (idx + 1) * 2 } else { (idx + 1) * 2 + 1 };
                let rax_ready = ooo.reg_ready[RAX as usize];
                ooo.reg_ready[R8 as usize] = ooo.fetch_cyc.max(rax_ready);
                for reg in [RDI, RSI, RDX, RCX, R9] { ooo.reg_ready[reg as usize] = ooo.fetch_cyc; }
                let res = exec_call(
                    prog, &mut mem, &mut ooo,
                    [m_base, cap_p2 as u64, kv_base, (2 * cap_p2) as u64, key, FALLBACK],
                    true, 200_000,
                )?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions;
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
        WorkloadKind::Scan(len) => {
            let mut buf = vec![b'a'; len];
            for i in (0..len).step_by(37) { buf[i] = b'\n'; }
            let base = mem.alloc_aligned(len);
            mem.write_bytes(base, &buf);
            let reps = queries.clamp(4, 64);
            // 1 warmup pass
            let _ = exec_call(prog, &mut mem, &mut ooo, [base, len as u64, 0, 0, 0, 0], false, 5_000_000)?;
            let start_cyc = ooo.last_retire;
            ooo.stats = SimStats::default();
            let mut acc = 0u64;
            for _ in 0..reps {
                let res = exec_call(prog, &mut mem, &mut ooo, [base, len as u64, 0, 0, 0, 0], true, 5_000_000)?;
                acc = acc.wrapping_add(res);
            }
            ooo.stats.cycles = ooo.last_retire.saturating_sub(start_cyc);
            ooo.stats.uops = ooo.stats.instructions;
            Ok(SimOutcome { workload: wl.label(), symbol: prog.name.clone(), checksum: acc, stats: ooo.stats })
        }
    }
}

// ===========================================================================
// 8. Native Hardware Multi-Counter Validator (`--validate`) & Phase-B Fitter

#[derive(Clone, Debug, Default)]
struct HwCounters {
    // Kernel-only net counters (raw - empty-callee baseline)
    cycles_per_call: f64,
    insns_per_call: f64,
    branches_per_call: f64,
    brmiss_per_call: f64,
    l1d_miss_per_call: f64,
    llc_miss_per_call: f64,
    // Raw counters (kernel + benchmark loop harness)
    raw_cycles_per_call: f64,
    raw_insns_per_call: f64,
    raw_branches_per_call: f64,
    raw_brmiss_per_call: f64,
    // Empty-callee (`ret`) harness baseline
    base_cycles_per_call: f64,
    base_insns_per_call: f64,
    base_branches_per_call: f64,
    base_brmiss_per_call: f64,
    checksum: u64,
    counter_ok: bool,
}

fn measure_hardware(
    obj_path: &Path,
    sym: &str,
    wl: &WorkloadKind,
    queries: u64,
) -> Result<HwCounters, String> {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = PathBuf::from(format!("/tmp/heather-perf-sim-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| format!("creating temp dir: {e}"))?;
    let c_path = tmp.join("val.c");
    let bin_path = tmp.join("val");

    let (decl, body) = match *wl {
        WorkloadKind::Eytzinger(n) => (
            format!(
                "extern uint64_t {sym}(const uint64_t *a, uint64_t a_len, uint64_t x);\n\
                 extern uint64_t heather_empty_callee(const uint64_t *a, uint64_t a_len, uint64_t x);"
            ),
            format!(r#"
static size_t build_eytz(const uint64_t *sorted, uint64_t *eytz, size_t n, size_t i, size_t k) {{
    if (k <= n) {{
        i = build_eytz(sorted, eytz, n, i, 2 * k);
        eytz[k] = sorted[i++];
        i = build_eytz(sorted, eytz, n, i, 2 * k + 1);
    }}
    return i;
}}
static uint64_t *g_eytz = NULL;
static void prep_pass(void) {{
    const size_t N = {n};
    if (!g_eytz) {{
        uint64_t *sorted = malloc(N * sizeof(uint64_t));
        g_eytz = aligned_alloc(64, ((N + 2 + 7) & ~7ULL) * sizeof(uint64_t));
        for (size_t i = 0; i < N; i++) sorted[i] = i * 2 + 1;
        g_eytz[0] = 0;
        build_eytz(sorted, g_eytz, N, 0, 1);
        free(sorted);
    }}
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t N = {n}; \
    const uint64_t Q = {queries}ULL; \
    const uint64_t mod_val = (uint64_t)(2 * N + 2); \
    uint64_t r = 0x9e3779b97f4a7c15ULL ^ (burst_idx * 0xbf58476d1ce4e5b9ULL + 1234567ULL); \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < Q; i++) {{ \
        r ^= r << 13; r ^= r >> 7; r ^= r << 17; \
        uint64_t key = (r ^ acc) % mod_val; \
        acc += CALLEE(g_eytz, (uint64_t)(N + 1), key); \
    }} \
    *out_q = Q; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
        ),
        WorkloadKind::Stree(n) => {
            let num_nodes = n.max(8).div_ceil(8);
            let cap = num_nodes * 8;
            (
                format!(
                    "extern uint64_t {sym}(const uint64_t *buf, uint64_t buf_len, uint64_t x);\n\
                     extern uint64_t heather_empty_callee(const uint64_t *buf, uint64_t buf_len, uint64_t x);"
                ),
                format!(r#"
static void build_stree(uint64_t *buf, size_t num_nodes, size_t node, uint64_t *next_val) {{
    if (node >= num_nodes) return;
    for (size_t j = 0; j < 8; j++) {{
        build_stree(buf, num_nodes, 9 * node + j + 1, next_val);
        buf[8 * node + j] = *next_val;
        *next_val += 2ULL;
    }}
    build_stree(buf, num_nodes, 9 * node + 9, next_val);
}}
static uint64_t *g_stree = NULL;
static void prep_pass(void) {{
    const size_t NUM_NODES = {num_nodes};
    const size_t CAP = {cap};
    if (!g_stree) {{
        size_t sz = ((CAP * sizeof(uint64_t)) + 63) & ~63ULL;
        g_stree = aligned_alloc(64, sz);
        uint64_t nv = 1ULL;
        build_stree(g_stree, NUM_NODES, 0, &nv);
    }}
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t CAP = {cap}; \
    const uint64_t Q = {queries}ULL; \
    const uint64_t mod_val = (uint64_t)(2 * CAP + 2); \
    uint64_t r = 0x9e3779b97f4a7c15ULL ^ (burst_idx * 0xbf58476d1ce4e5b9ULL + 1234567ULL); \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < Q; i++) {{ \
        r ^= r << 13; r ^= r >> 7; r ^= r << 17; \
        uint64_t key = (r ^ acc) % mod_val; \
        acc += CALLEE(g_stree, (uint64_t)CAP, key); \
    }} \
    *out_q = Q; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
            )
        }
        WorkloadKind::Sparse(cap) => {
            let cap_p2 = cap.next_power_of_two();
            (
                format!(
                    "extern uint64_t {sym}(const uint64_t *d, uint64_t dl, const uint64_t *s, uint64_t sl, uint64_t n, uint64_t x);\n\
                     extern uint64_t heather_empty_callee(const uint64_t *d, uint64_t dl, const uint64_t *s, uint64_t sl, uint64_t n, uint64_t x);"
                ),
                format!(r#"
static uint64_t *g_dense = NULL, *g_sparse = NULL;
static size_t g_n = 0;
static void prep_pass(void) {{
    const size_t CAP = {cap_p2};
    if (!g_dense) {{
        size_t sz = ((CAP * sizeof(uint64_t)) + 63) & ~63ULL;
        g_dense = aligned_alloc(64, sz);
        g_sparse = aligned_alloc(64, sz);
        memset(g_sparse, 0, sz);
        for (size_t x = 0; x < CAP; x += 2) {{ g_dense[g_n] = x; g_sparse[x] = g_n; g_n++; }}
    }}
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t CAP = {cap_p2}; \
    const uint64_t Q = {queries}ULL; \
    uint64_t r = 0xfeedfacecafebeefULL ^ (burst_idx * 0xbf58476d1ce4e5b9ULL + 99991ULL); \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < Q; i++) {{ \
        r ^= r << 13; r ^= r >> 7; r ^= r << 17; \
        uint64_t x = (r ^ acc) & (CAP - 1); \
        acc += CALLEE(g_dense, CAP, g_sparse, CAP, g_n, x); \
    }} \
    *out_q = Q; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
            )
        }
        WorkloadKind::UnionFind(n) => (
            format!(
                "extern uint64_t {sym}(uint64_t *p, uint64_t pl, uint64_t n, uint64_t start);\n\
                 extern uint64_t heather_empty_callee(uint64_t *p, uint64_t pl, uint64_t n, uint64_t start);"
            ),
            format!(r#"
static uint64_t *g_parent = NULL;
static void prep_pass(void) {{
    const size_t N = {n};
    if (!g_parent) {{
        g_parent = aligned_alloc(64, ((N + 7) & ~7ULL) * sizeof(uint64_t));
    }}
    for (size_t i = 0; i < N; i++) g_parent[i] = (i % 8 == 0) ? i : (i - 1);
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t N = {n}; \
    const uint64_t Q = {queries}ULL; \
    uint64_t r = 0x123456789abcdef1ULL ^ (burst_idx * 0xbf58476d1ce4e5b9ULL); \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < Q; i++) {{ \
        r ^= r << 13; r ^= r >> 7; r ^= r << 17; \
        uint64_t x = (r ^ acc) % N; \
        acc += CALLEE(g_parent, N, N, x); \
    }} \
    *out_q = Q; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
        ),
        WorkloadKind::Swiss { cap, hit } => {
            let cap_p2 = cap.max(16).next_power_of_two();
            let ng = cap_p2 >> 3;
            let nkeys = (cap_p2 * 3) / 4;
            let key_expr = if hit { "((idx + 1ULL) * 2ULL)" } else { "((idx + 1ULL) * 2ULL + 1ULL)" };
            (
                format!(
                    "extern uint64_t {sym}(const uint64_t *ctrl, uint64_t ctrl_len, const uint64_t *kv, uint64_t kv_len, uint64_t key, uint64_t fallback);\n\
                     extern uint64_t heather_empty_callee(const uint64_t *ctrl, uint64_t ctrl_len, const uint64_t *kv, uint64_t kv_len, uint64_t key, uint64_t fallback);"
                ),
                format!(r#"
static uint64_t *g_ctrl = NULL, *g_kv = NULL;
static void prep_pass(void) {{
    const size_t CAP = {cap_p2};
    const size_t NG = {ng};
    const size_t NKEYS = {nkeys};
    if (!g_ctrl) {{
        size_t csz = ((NG * sizeof(uint64_t)) + 63) & ~63ULL;
        size_t ksz = ((2 * CAP * sizeof(uint64_t)) + 63) & ~63ULL;
        g_ctrl = aligned_alloc(64, csz);
        g_kv = aligned_alloc(64, ksz);
        for (size_t i = 0; i < NG; i++) g_ctrl[i] = 0x8080808080808080ULL;
        memset(g_kv, 0, ksz);
        for (size_t i = 0; i < NKEYS; i++) {{
            uint64_t key = ((uint64_t)i + 1ULL) * 2ULL;
            uint64_t val = key * 3ULL + 7ULL;
            uint64_t hx = key * 0x9e3779b97f4a7c15ULL;
            uint64_t h = hx ^ (hx >> 32);
            uint64_t h2 = h & 0x7fULL;
            uint64_t g = (h >> 7) & (NG - 1);
            uint64_t step = 0;
            for (;;) {{
                uint64_t w = g_ctrl[g];
                uint64_t emp = w & ~(w << 1) & 0x8080808080808080ULL;
                if (emp != 0) {{
                    uint64_t lane = (uint64_t)__builtin_ctzll(emp) >> 3;
                    uint64_t sh = lane << 3;
                    g_ctrl[g] = (w & ~(0xffULL << sh)) | (h2 << sh);
                    size_t slot = (size_t)((g << 3) + lane);
                    g_kv[slot * 2] = key;
                    g_kv[slot * 2 + 1] = val;
                    break;
                }}
                step++;
                g = (g + step) & (NG - 1);
            }}
        }}
    }}
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t CAP = {cap_p2}; \
    const size_t NG = {ng}; \
    const size_t NKEYS = {nkeys}; \
    const uint64_t Q = {queries}ULL; \
    uint64_t r = 0x517cc1b727220a95ULL ^ (burst_idx * 0xbf58476d1ce4e5b9ULL + 77773ULL); \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < Q; i++) {{ \
        r ^= r << 13; r ^= r >> 7; r ^= r << 17; \
        uint64_t idx = (r ^ acc) % NKEYS; \
        uint64_t key = {key_expr}; \
        acc += CALLEE(g_ctrl, NG, g_kv, 2 * CAP, key, 0xdeadbeefULL); \
    }} \
    *out_q = Q; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
            )
        }
        WorkloadKind::RobinHood { cap, hit } => {
            let cap_p2 = cap.max(16).next_power_of_two();
            let nkeys = (cap_p2 * 3) / 4;
            let key_expr = if hit { "((idx + 1ULL) * 2ULL)" } else { "((idx + 1ULL) * 2ULL + 1ULL)" };
            (
                format!(
                    "extern uint64_t {sym}(const uint64_t *meta, uint64_t meta_len, const uint64_t *kv, uint64_t kv_len, uint64_t key, uint64_t fallback);\n\
                     extern uint64_t heather_empty_callee(const uint64_t *meta, uint64_t meta_len, const uint64_t *kv, uint64_t kv_len, uint64_t key, uint64_t fallback);"
                ),
                format!(r#"
static uint64_t *g_meta = NULL, *g_rh_kv = NULL;
static void prep_pass(void) {{
    const size_t CAP = {cap_p2};
    const size_t MASK = CAP - 1;
    const size_t NKEYS = {nkeys};
    if (!g_meta) {{
        size_t msz = ((CAP * sizeof(uint64_t)) + 63) & ~63ULL;
        size_t ksz = ((2 * CAP * sizeof(uint64_t)) + 63) & ~63ULL;
        g_meta = aligned_alloc(64, msz);
        g_rh_kv = aligned_alloc(64, ksz);
        memset(g_meta, 0, msz);
        memset(g_rh_kv, 0, ksz);
        for (size_t i = 0; i < NKEYS; i++) {{
            uint64_t cur_k = ((uint64_t)i + 1ULL) * 2ULL;
            uint64_t cur_v = cur_k * 3ULL + 7ULL;
            uint64_t hx = cur_k * 0x9e3779b97f4a7c15ULL;
            uint64_t h = hx ^ (hx >> 32);
            size_t idx = (size_t)(h & MASK);
            uint64_t cur_tag = 1ULL;
            for (;;) {{
                uint64_t occ = g_meta[idx];
                if (occ == 0) {{
                    g_meta[idx] = cur_tag;
                    g_rh_kv[idx * 2] = cur_k;
                    g_rh_kv[idx * 2 + 1] = cur_v;
                    break;
                }}
                if (occ < cur_tag) {{
                    g_meta[idx] = cur_tag;
                    uint64_t tk = g_rh_kv[idx * 2]; g_rh_kv[idx * 2] = cur_k; cur_k = tk;
                    uint64_t tv = g_rh_kv[idx * 2 + 1]; g_rh_kv[idx * 2 + 1] = cur_v; cur_v = tv;
                    cur_tag = occ;
                }}
                idx = (idx + 1) & MASK;
                cur_tag++;
            }}
        }}
    }}
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t CAP = {cap_p2}; \
    const size_t NKEYS = {nkeys}; \
    const uint64_t Q = {queries}ULL; \
    uint64_t r = 0x517cc1b727220a95ULL ^ (burst_idx * 0xbf58476d1ce4e5b9ULL + 77773ULL); \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < Q; i++) {{ \
        r ^= r << 13; r ^= r >> 7; r ^= r << 17; \
        uint64_t idx = (r ^ acc) % NKEYS; \
        uint64_t key = {key_expr}; \
        acc += CALLEE(g_meta, CAP, g_rh_kv, 2 * CAP, key, 0xdeadbeefULL); \
    }} \
    *out_q = Q; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
            )
        }
        WorkloadKind::Scan(len) => {
            let reps = queries.clamp(4, 64);
            (
                format!(
                    "extern uint64_t {sym}(const uint8_t *p, uint64_t len);\n\
                     extern uint64_t heather_empty_callee(const uint8_t *p, uint64_t len);"
                ),
                format!(r#"
static uint8_t *g_buf = NULL;
static void prep_pass(void) {{
    const size_t LEN = {len};
    if (!g_buf) {{
        g_buf = aligned_alloc(64, (LEN + 63) & ~63ULL);
        memset(g_buf, 'a', LEN);
        for (size_t i = 0; i < LEN; i += 37) g_buf[i] = '\n';
    }}
}}
#define DEFINE_PASS(FN_NAME, CALLEE) \
static __attribute__((noinline)) uint64_t FN_NAME(uint64_t *out_q, uint64_t burst_idx) {{ \
    const size_t LEN = {len}; \
    const uint64_t REPS = {reps}ULL; \
    (void)burst_idx; \
    uint64_t acc = 0; \
    for (uint64_t i = 0; i < REPS; i++) acc += CALLEE(g_buf, LEN); \
    *out_q = REPS; \
    return acc; \
}}
DEFINE_PASS(run_one_pass, {sym})
DEFINE_PASS(run_baseline_pass, heather_empty_callee)
"#),
            )
        }
    };

    let c_src = format!(r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <linux/perf_event.h>

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl heather_empty_callee\n"
    ".type heather_empty_callee, @function\n"
    "heather_empty_callee:\n"
    "  ret\n"
    ".size heather_empty_callee, .-heather_empty_callee\n"
);

{decl}
{body}

typedef uint64_t (*pass_fn_t)(uint64_t *, uint64_t);

static int perf_open(uint32_t type, uint64_t config) {{
    struct perf_event_attr pe;
    memset(&pe, 0, sizeof(pe));
    pe.type = type; pe.size = sizeof(pe); pe.config = config;
    pe.disabled = 1; pe.exclude_kernel = 1; pe.exclude_hv = 1;
    long fd = syscall(SYS_perf_event_open, &pe, 0, -1, -1, 0);
    return fd < 0 ? -1 : (int)fd;
}}

static int cmp_d(const void *a, const void *b) {{
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}}

static double measure_one(pass_fn_t pass_fn, uint32_t type, uint64_t config, uint64_t *ck_out) {{
    int fd = perf_open(type, config);
    if (fd < 0) return -1.0;
    uint64_t q = 1;
    /* Warmup */
    prep_pass();
    volatile uint64_t sink = pass_fn(&q, 999999ULL);
    double s[16];
    uint64_t ck = 0;
    for (int b = 0; b < 16; b++) {{
        prep_pass();
        ioctl(fd, PERF_EVENT_IOC_RESET, 0);
        ioctl(fd, PERF_EVENT_IOC_ENABLE, 0);
        uint64_t rck = pass_fn(&q, (uint64_t)b);
        ioctl(fd, PERF_EVENT_IOC_DISABLE, 0);
        if (b == 0) ck = rck;
        uint64_t val = 0;
        if (read(fd, &val, sizeof(val)) != sizeof(val)) val = 0;
        sink ^= rck;
        s[b] = (double)val / (double)q;
    }}
    close(fd);
    qsort(s, 16, sizeof(double), cmp_d);
    if (ck_out) *ck_out = ck;
    (void)sink;
    return s[1]; /* ~p6 physical floor */
}}

int main(void) {{
    uint64_t ck = 0;
    uint64_t l1d_cfg = (PERF_COUNT_HW_CACHE_L1D) | (PERF_COUNT_HW_CACHE_OP_READ << 8) | (PERF_COUNT_HW_CACHE_RESULT_MISS << 16);
    uint64_t llc_cfg = (PERF_COUNT_HW_CACHE_LL)  | (PERF_COUNT_HW_CACHE_OP_READ << 8) | (PERF_COUNT_HW_CACHE_RESULT_MISS << 16);

    double r_cyc = measure_one(run_one_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES, &ck);
    double r_ins = measure_one(run_one_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, NULL);
    double r_br  = measure_one(run_one_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_BRANCH_INSTRUCTIONS, NULL);
    double r_brm = measure_one(run_one_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_BRANCH_MISSES, NULL);
    double r_l1m = measure_one(run_one_pass, PERF_TYPE_HW_CACHE, l1d_cfg, NULL);
    double r_llm = measure_one(run_one_pass, PERF_TYPE_HW_CACHE, llc_cfg, NULL);

    double b_cyc = measure_one(run_baseline_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES, NULL);
    double b_ins = measure_one(run_baseline_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, NULL);
    double b_br  = measure_one(run_baseline_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_BRANCH_INSTRUCTIONS, NULL);
    double b_brm = measure_one(run_baseline_pass, PERF_TYPE_HARDWARE, PERF_COUNT_HW_BRANCH_MISSES, NULL);
    double b_l1m = measure_one(run_baseline_pass, PERF_TYPE_HW_CACHE, l1d_cfg, NULL);
    double b_llm = measure_one(run_baseline_pass, PERF_TYPE_HW_CACHE, llc_cfg, NULL);

    printf("HW_RAW %.4f %.4f %.4f %.4f %.4f %.4f %llu\n", r_cyc, r_ins, r_br, r_brm, r_l1m, r_llm, (unsigned long long)ck);
    printf("HW_BASE %.4f %.4f %.4f %.4f %.4f %.4f\n", b_cyc, b_ins, b_br, b_brm, b_l1m, b_llm);
    return 0;
}}
"#);

    std::fs::write(&c_path, c_src).map_err(|e| format!("writing validator C source: {e}"))?;
    let cc = Command::new("gcc")
        .args(["-O3", "-march=native", c_path.to_str().unwrap(), obj_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
        .output()
        .map_err(|e| format!("invoking `gcc`: {e}"))?;
    if !cc.status.success() {
        let _ = std::fs::remove_dir_all(&tmp);
        return Err(format!("compiling hardware validator failed:\n{}", String::from_utf8_lossy(&cc.stderr)));
    }
    let out = Command::new(&bin_path).output().map_err(|e| format!("running validator: {e}"))?;
    let _ = std::fs::remove_dir_all(&tmp);
    if !out.status.success() {
        return Err(format!("validator exited with {}: {}", out.status, String::from_utf8_lossy(&out.stderr)));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut raw: Option<[f64; 6]> = None;
    let mut ck = 0u64;
    let mut base: Option<[f64; 6]> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("HW_RAW ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p.len() == 7 {
                raw = Some([
                    p[0].parse::<f64>().unwrap_or(-1.0),
                    p[1].parse::<f64>().unwrap_or(-1.0),
                    p[2].parse::<f64>().unwrap_or(-1.0),
                    p[3].parse::<f64>().unwrap_or(-1.0),
                    p[4].parse::<f64>().unwrap_or(-1.0),
                    p[5].parse::<f64>().unwrap_or(-1.0),
                ]);
                ck = p[6].parse::<u64>().unwrap_or(0);
            }
        } else if let Some(rest) = line.strip_prefix("HW_BASE ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p.len() == 6 {
                base = Some([
                    p[0].parse::<f64>().unwrap_or(-1.0),
                    p[1].parse::<f64>().unwrap_or(-1.0),
                    p[2].parse::<f64>().unwrap_or(-1.0),
                    p[3].parse::<f64>().unwrap_or(-1.0),
                    p[4].parse::<f64>().unwrap_or(-1.0),
                    p[5].parse::<f64>().unwrap_or(-1.0),
                ]);
            }
        }
    }
    if let (Some(r), Some(b)) = (raw, base) {
        let sub = |rv: f64, bv: f64| -> f64 {
            if rv < 0.0 { -1.0 } else if bv < 0.0 { rv } else { (rv - bv).max(0.0) }
        };
        return Ok(HwCounters {
            cycles_per_call: sub(r[0], b[0]),
            insns_per_call: sub(r[1], b[1]),
            branches_per_call: sub(r[2], b[2]),
            brmiss_per_call: sub(r[3], b[3]),
            l1d_miss_per_call: sub(r[4], b[4]),
            llc_miss_per_call: sub(r[5], b[5]),
            raw_cycles_per_call: r[0],
            raw_insns_per_call: r[1],
            raw_branches_per_call: r[2],
            raw_brmiss_per_call: r[3],
            base_cycles_per_call: b[0],
            base_insns_per_call: b[1],
            base_branches_per_call: b[2],
            base_brmiss_per_call: b[3],
            checksum: ck,
            counter_ok: r[0] >= 0.0,
        });
    }
    Err(format!("unexpected validator output: {text}"))
}

/// Phase-B multi-counter coordinate-descent residual fitter over dynamic `M_full(θ)`
/// parameters minimizing joint relative error across cycles, L1D misses, and branch misses.
fn fit_profile_residuals(
    base: &FullProfile,
    cases: &[(&DecodedProgram, &WorkloadKind, &HwCounters)],
    queries: u64,
) -> Result<(FullProfile, f64, f64), String> {
    let eval_loss = |p: &FullProfile| -> Result<f64, String> {
        let mut sum_err = 0.0f64;
        let mut n = 0.0f64;
        for (prog, wl, hw) in cases {
            if !hw.counter_ok || hw.cycles_per_call <= 0.0 { continue; }
            let sim = simulate_workload(prog, p, wl, queries)?;
            let calls = sim.stats.calls.max(1) as f64;
            let pred_cyc = sim.stats.cycles as f64 / calls;
            let cyc_err = ((pred_cyc - hw.cycles_per_call) / hw.cycles_per_call).abs();
            // Multi-counter regularization: also penalize L1D miss and branch-miss discrepancies
            let mut extra = 0.0;
            if hw.brmiss_per_call > 0.25 {
                let pred_bm = sim.stats.branch_misses as f64 / calls;
                extra += 0.25 * ((pred_bm - hw.brmiss_per_call) / hw.brmiss_per_call).abs();
            }
            if hw.l1d_miss_per_call > 0.5 {
                let pred_l1 = sim.stats.l1d_total_fills as f64 / calls;
                extra += 0.25 * ((pred_l1 - hw.l1d_miss_per_call) / hw.l1d_miss_per_call).abs();
            }
            sum_err += cyc_err + extra;
            n += 1.0;
        }
        Ok(if n > 0.0 { sum_err / n } else { 0.0 })
    };

    let mut best = base.clone();
    let initial_loss = eval_loss(&best)?;
    let mut best_loss = initial_loss;

    // Coordinate descent passes over identifiable dynamic parameters
    for _pass in 0..2 {
        // 1. branch_mispredict_cost
        let cur = best.core.branch_mispredict_cost;
        for delta in [-4i64, -2, -1, 1, 2, 4] {
            let cand_v = (cur as i64 + delta).clamp(8, 28) as u64;
            let mut cand = best.clone();
            cand.core.branch_mispredict_cost = cand_v;
            let loss = eval_loss(&cand)?;
            if loss + 1e-4 < best_loss { best = cand; best_loss = loss; }
        }
        // 2. load_l2_lat
        let cur = best.core.load_l2_lat;
        for delta in [-3i64, -2, -1, 1, 2, 3] {
            let cand_v = (cur as i64 + delta).clamp(8, 24) as u64;
            let mut cand = best.clone();
            cand.core.load_l2_lat = cand_v;
            let loss = eval_loss(&cand)?;
            if loss + 1e-4 < best_loss { best = cand; best_loss = loss; }
        }
        // 3. load_l3_lat
        let cur = best.core.load_l3_lat;
        for delta in [-8i64, -4, -2, 2, 4, 8] {
            let cand_v = (cur as i64 + delta).clamp(24, 90) as u64;
            let mut cand = best.clone();
            cand.core.load_l3_lat = cand_v;
            let loss = eval_loss(&cand)?;
            if loss + 1e-4 < best_loss { best = cand; best_loss = loss; }
        }
        // 4. l1_mshrs
        for cand_v in [8usize, 12, 16, 22, 32] {
            let mut cand = best.clone();
            cand.l1_mshrs = cand_v;
            let loss = eval_loss(&cand)?;
            if loss + 1e-4 < best_loss { best = cand; best_loss = loss; }
        }
        // 5. prefetch_depth
        for cand_v in [0usize, 1, 2, 4, 8] {
            let mut cand = best.clone();
            cand.prefetch_depth = cand_v;
            let loss = eval_loss(&cand)?;
            if loss + 1e-4 < best_loss { best = cand; best_loss = loss; }
        }
    }

    best.core.name = format!("{}-fitted", base.core.name);
    Ok((best, initial_loss, best_loss))
}

// ===========================================================================
// 9. Reporting & CLI Entry Point

fn render_sim_report(
    out_sim: &SimOutcome,
    hw: Option<&HwCounters>,
    prof: &FullProfile,
    show_hotspots: bool,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let s = &out_sim.stats;
    let q = s.calls.max(1) as f64;
    let cyc = s.cycles as f64 / q;
    let ins = s.instructions as f64 / q;
    let ipc = if s.cycles > 0 { s.instructions as f64 / s.cycles as f64 } else { 0.0 };
    let brm = s.branch_misses as f64 / q;
    let l1_dem = s.l1d_demand_misses as f64 / q;
    let l1_pf = s.l1d_prefetch_fills as f64 / q;
    let l1_tot = s.l1d_total_fills as f64 / q;
    let l2m = s.l2_misses as f64 / q;
    let l3m = s.l3_misses as f64 / q;
    let dtlbm = s.dtlb_misses as f64 / q;
    let sep = color::vsep(use_color);

    let _ = writeln!(
        out,
        "{}  {}",
        color::bold(&format!("perf-sim: {}", out_sim.symbol), use_color),
        color::dim(
            &format!("[workload={}, cpu={}, calls={}]", out_sim.workload, prof.core.name, s.calls),
            use_color,
        ),
    );
    let _ = writeln!(
        out,
        "  {}{}  {sep}  {ins:.1} insns/call  {sep}  IPC={}  {sep}  avg_MLP={:.2}",
        color::dim("predicted:    ", use_color),
        color::bold_cyan(&format!("{cyc:.2} cyc/call"), use_color),
        color::bold(&format!("{ipc:.2}"), use_color),
        s.avg_mlp(),
    );
    let fmt_miss = |label: &str, v: f64| -> String {
        let raw = format!("{label}={v:.2}");
        if v >= 0.5 {
            color::yellow(&raw, use_color)
        } else if v <= 0.005 {
            color::dim(&raw, use_color)
        } else {
            raw
        }
    };
    let _ = writeln!(
        out,
        "  {}L1_acc={:.1}  {}  {}  {}  {}  {}  {}  splits={}  pref={}/{} useful",
        color::dim("cache/mem:    ", use_color),
        s.l1_accesses as f64 / q,
        fmt_miss("L1_dem", l1_dem),
        fmt_miss("L1_swpf", l1_pf),
        fmt_miss("L1_fill", l1_tot),
        fmt_miss("L2_miss", l2m),
        fmt_miss("L3_miss", l3m),
        fmt_miss("dTLB_miss", dtlbm),
        s.line_splits,
        s.prefetches_useful,
        s.prefetches_issued,
    );
    let brm_raw = format!("br_miss={brm:.2}/call");
    let brm_s = if brm >= 1.0 {
        color::bold_red(&brm_raw, use_color)
    } else if brm > 0.05 {
        color::yellow(&brm_raw, use_color)
    } else {
        color::dim(&brm_raw, use_color)
    };
    let _ = writeln!(
        out,
        "  {}PSF_hits={}  SQ_STLF={}  4K_alias={}  cond_br={:.1}  {brm_s}",
        color::dim("stlf/branch:  ", use_color),
        s.stlf_psf_hits,
        s.stlf_sq_hits,
        s.stlf_4k_aliases,
        s.cond_branches as f64 / q,
    );
    let fmt_stall = |label: &str, v: f64| -> String {
        let raw = format!("{label}={v:.1} cyc");
        if v >= 10.0 {
            color::bold_red(&raw, use_color)
        } else if v > 0.05 {
            color::yellow(&raw, use_color)
        } else {
            color::dim(&raw, use_color)
        }
    };
    let _ = writeln!(
        out,
        "  {}{}  {}  {}  {}",
        color::dim("stalls/call:  ", use_color),
        fmt_stall("br_misp", s.stall_branch_misp as f64 / q),
        fmt_stall("port", s.stall_port_pressure as f64 / q),
        fmt_stall("ROB", s.stall_rob_full as f64 / q),
        fmt_stall("MSHR", s.stall_mshr_full as f64 / q),
    );

    if let Some(hw) = hw && hw.counter_ok {
        let match_ok = if hw.checksum == out_sim.checksum {
            color::bold_green("OK", use_color)
        } else {
            color::bold_red("MISMATCH", use_color)
        };
        let has_base = hw.base_cycles_per_call > 0.0 || hw.base_insns_per_call > 0.0;
        let raw_cyc = if has_base { hw.raw_cycles_per_call } else { hw.cycles_per_call };
        let raw_ins = if has_base { hw.raw_insns_per_call } else { hw.insns_per_call };
        let raw_brm = if has_base { hw.raw_brmiss_per_call } else { hw.brmiss_per_call };
        let _ = writeln!(out);
        let _ = writeln!(out, "  {} (checksum {match_ok}):", color::bold("hw-validate", use_color));
        let _ = writeln!(
            out,
            "    {}",
            color::bold(&format!("{:<16} {:>10} {:>10} {:>10} {:>9}", "counter", "M_full", "hw_net", "hw_raw", "err"), use_color),
        );
        let _ = writeln!(out, "    {}", color::rule(59, use_color));
        let _ = writeln!(
            out,
            "    {} {:>10.2} {:>10.2} {} {}",
            color::cyan(&format!("{:<16}", "cycles/call"), use_color),
            cyc,
            hw.cycles_per_call,
            color::dim(&format!("{:>10.2}", raw_cyc), use_color),
            color::pct_err_cell(cyc, hw.cycles_per_call, 9, use_color),
        );
        if hw.insns_per_call >= 0.0 {
            let _ = writeln!(
                out,
                "    {} {:>10.1} {:>10.1} {} {}",
                color::cyan(&format!("{:<16}", "insns/call"), use_color),
                ins,
                hw.insns_per_call,
                color::dim(&format!("{:>10.1}", raw_ins), use_color),
                color::pct_err_cell(ins, hw.insns_per_call, 9, use_color),
            );
        }
        if hw.brmiss_per_call >= 0.0 {
            let _ = writeln!(
                out,
                "    {} {:>10.2} {:>10.2} {} {}",
                color::cyan(&format!("{:<16}", "br_miss/call"), use_color),
                brm,
                hw.brmiss_per_call,
                color::dim(&format!("{:>10.2}", raw_brm), use_color),
                color::pct_err_cell(brm, hw.brmiss_per_call, 9, use_color),
            );
        }
        if hw.l1d_miss_per_call >= 0.0 {
            let _ = writeln!(
                out,
                "    {} {:>10.2} {:>10.2} {} {}",
                color::cyan(&format!("{:<16}", "L1D_fill/call"), use_color),
                l1_tot,
                hw.l1d_miss_per_call,
                color::dim(&format!("{:>10}", "-"), use_color),
                color::pct_err_cell(l1_tot, hw.l1d_miss_per_call, 9, use_color),
            );
            let _ = writeln!(
                out,
                "      {}",
                color::dim(
                    &format!("(demand={l1_dem:.2}/call, sw_prefetch={l1_pf:.2}/call)"),
                    use_color,
                ),
            );
        }
        if hw.llc_miss_per_call >= 0.0 {
            let _ = writeln!(
                out,
                "    {} {:>10.2} {:>10.2} {} {}",
                color::cyan(&format!("{:<16}", "LLC_miss/call"), use_color),
                l3m,
                hw.llc_miss_per_call,
                color::dim(&format!("{:>10}", "-"), use_color),
                color::pct_err_cell(l3m, hw.llc_miss_per_call, 9, use_color),
            );
        }
        if has_base {
            let _ = writeln!(
                out,
                "    {} empty-callee (`ret`) baseline subtracted: {:.2} cyc, {:.1} insns, {:.1} br, {:.2} br_miss",
                color::bold_blue("= note:", use_color),
                hw.base_cycles_per_call,
                hw.base_insns_per_call,
                hw.base_branches_per_call.max(0.0),
                hw.base_brmiss_per_call.max(0.0),
            );
        }
    }

    if show_hotspots {
        let mut hs: Vec<&PcHotspot> = s.hotspots.values().collect();
        hs.sort_by(|a, b| b.latency_sum.cmp(&a.latency_sum));
        let _ = writeln!(out);
        let _ = writeln!(out, "  {}", color::bold("top dynamic PC hotspots:", use_color));
        let _ = writeln!(
            out,
            "    {}",
            color::bold(&format!("{:>6} {:<8} {:>9} {:>10} {:>8} {:>8}", "pc", "op", "execs", "lat_sum", "L1_miss", "br_miss"), use_color),
        );
        let _ = writeln!(out, "    {}", color::rule(54, use_color));
        for (rank, h) in hs.into_iter().take(10).enumerate() {
            let pc_s = color::dim(&format!("0x{:04x}", h.offset), use_color);
            let op_raw = format!("{:<8}", h.mnemonic);
            let op_s = if h.branch_misses > 0 {
                color::bold_red(&op_raw, use_color)
            } else if h.l1_misses > 0 {
                color::cyan(&op_raw, use_color)
            } else {
                op_raw
            };
            let execs_s = color::dim(&format!("{:>9}", h.execs), use_color);
            let lat_raw = format!("{:>10}", h.latency_sum);
            let lat_s = if rank < 3 { color::bold(&lat_raw, use_color) } else { lat_raw };
            let l1_raw = format!("{:>8}", h.l1_misses);
            let l1_s = if h.l1_misses > 0 {
                color::yellow(&l1_raw, use_color)
            } else {
                color::dim(&l1_raw, use_color)
            };
            let br_raw = format!("{:>8}", h.branch_misses);
            let br_s = if h.branch_misses > 0 {
                color::bold_red(&br_raw, use_color)
            } else {
                color::dim(&br_raw, use_color)
            };
            let _ = writeln!(out, "    {pc_s} {op_s} {execs_s} {lat_s} {l1_s} {br_s}");
        }
    }
    out
}

fn print_sim_report(out: &SimOutcome, hw: Option<&HwCounters>, prof: &FullProfile, show_hotspots: bool, use_color: bool) {
    print!("{}", render_sim_report(out, hw, prof, show_hotspots, use_color));
}

fn render_compare_table(
    rows: &[(SimOutcome, Option<HwCounters>, SimOutcome, Option<HwCounters>)],
    prof: &FullProfile,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold("perf-sim compare", use_color),
        color::dim(&format!("[cpu={}]", prof.core.name), use_color),
    );
    let _ = writeln!(
        out,
        "  {}",
        color::bold(
            &format!(
                "{:<26} {:>10} {:>10} {:>8} {:>10} {:>10} {:>8}",
                "workload", "A_sim_cyc", "B_sim_cyc", "A/B_sim", "A_hw_cyc", "B_hw_cyc", "A/B_hw"
            ),
            use_color,
        ),
    );
    let _ = writeln!(out, "  {}", color::rule(88, use_color));
    for (a, ahw, b, bhw) in rows {
        let ac = a.stats.cycles as f64 / a.stats.calls.max(1) as f64;
        let bc = b.stats.cycles as f64 / b.stats.calls.max(1) as f64;
        let srat = color::ratio_cell(ac, bc, 8, use_color);
        let (ah_s, bh_s, hrat) = match (ahw, bhw) {
            (Some(x), Some(y)) if x.counter_ok && y.counter_ok => (
                format!("{:>10.1}", x.cycles_per_call),
                format!("{:>10.1}", y.cycles_per_call),
                color::ratio_cell(x.cycles_per_call, y.cycles_per_call, 8, use_color),
            ),
            _ => (
                color::dim(&format!("{:>10}", "-"), use_color),
                color::dim(&format!("{:>10}", "-"), use_color),
                color::dim(&format!("{:>8}", "-"), use_color),
            ),
        };
        let _ = writeln!(
            out,
            "  {} {:>10.1} {:>10.1} {srat} {ah_s} {bh_s} {hrat}",
            color::cyan(&format!("{:<26}", a.workload), use_color),
            ac,
            bc,
        );
    }
    out
}

fn print_compare_table(
    rows: &[(SimOutcome, Option<HwCounters>, SimOutcome, Option<HwCounters>)],
    prof: &FullProfile,
    use_color: bool,
) {
    print!("{}", render_compare_table(rows, prof, use_color));
}

fn print_json(
    prof: &FullProfile,
    rows: &[(SimOutcome, Option<HwCounters>)],
) {
    let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    println!("{{");
    println!("  \"schema\": \"heather.perf.sim.v1\",");
    println!("  \"profile\": \"{}\",", esc(&prof.core.name));
    println!("  \"runs\": [");
    for (idx, (out, hw)) in rows.iter().enumerate() {
        let s = &out.stats;
        let q = s.calls.max(1) as f64;
        let comma = if idx + 1 < rows.len() { "," } else { "" };
        println!("    {{");
        println!("      \"symbol\": \"{}\",", esc(&out.symbol));
        println!("      \"workload\": \"{}\",", esc(&out.workload));
        println!("      \"calls\": {},", s.calls);
        println!("      \"checksum\": {},", out.checksum);
        println!("      \"sim\": {{");
        println!("        \"cycles_per_call\": {:.3},", s.cycles as f64 / q);
        println!("        \"insns_per_call\": {:.3},", s.instructions as f64 / q);
        println!("        \"l1_misses_per_call\": {:.3},", s.l1d_demand_misses as f64 / q);
        println!("        \"l1d_demand_misses\": {},", s.l1d_demand_misses);
        println!("        \"l1d_prefetch_fills\": {},", s.l1d_prefetch_fills);
        println!("        \"l1d_total_fills\": {},", s.l1d_total_fills);
        println!("        \"l1d_demand_misses_per_call\": {:.3},", s.l1d_demand_misses as f64 / q);
        println!("        \"l1d_prefetch_fills_per_call\": {:.3},", s.l1d_prefetch_fills as f64 / q);
        println!("        \"l1d_total_fills_per_call\": {:.3},", s.l1d_total_fills as f64 / q);
        println!("        \"line_splits\": {},", s.line_splits);
        println!("        \"line_splits_per_call\": {:.3},", s.line_splits as f64 / q);
        println!("        \"l2_misses_per_call\": {:.3},", s.l2_misses as f64 / q);
        println!("        \"l3_misses_per_call\": {:.3},", s.l3_misses as f64 / q);
        println!("        \"dtlb_misses_per_call\": {:.3},", s.dtlb_misses as f64 / q);
        println!("        \"branch_misses_per_call\": {:.3},", s.branch_misses as f64 / q);
        println!("        \"avg_mlp\": {:.3},", s.avg_mlp());
        println!("        \"stall_branch_misp_per_call\": {:.3},", s.stall_branch_misp as f64 / q);
        println!("        \"stall_rob_per_call\": {:.3},", s.stall_rob_full as f64 / q);
        println!("        \"stall_mshr_per_call\": {:.3},", s.stall_mshr_full as f64 / q);
        println!("        \"stall_port_per_call\": {:.3}", s.stall_port_pressure as f64 / q);
        if let Some(h) = hw && h.counter_ok {
            println!("      }},");
            println!("      \"hardware\": {{");
            println!("        \"cycles_per_call\": {:.3},", h.cycles_per_call);
            println!("        \"insns_per_call\": {:.3},", h.insns_per_call);
            println!("        \"branches_per_call\": {:.3},", h.branches_per_call);
            println!("        \"branch_misses_per_call\": {:.3},", h.brmiss_per_call);
            println!("        \"l1d_misses_per_call\": {:.3},", h.l1d_miss_per_call);
            println!("        \"llc_misses_per_call\": {:.3}", h.llc_miss_per_call);
            println!("      }},");
            println!("      \"hardware_raw\": {{");
            println!("        \"cycles_per_call\": {:.3},", h.raw_cycles_per_call);
            println!("        \"insns_per_call\": {:.3},", h.raw_insns_per_call);
            println!("        \"branches_per_call\": {:.3},", h.raw_branches_per_call);
            println!("        \"branch_misses_per_call\": {:.3}", h.raw_brmiss_per_call);
            println!("      }},");
            println!("      \"hardware_baseline\": {{");
            println!("        \"cycles_per_call\": {:.3},", h.base_cycles_per_call);
            println!("        \"insns_per_call\": {:.3},", h.base_insns_per_call);
            println!("        \"branches_per_call\": {:.3},", h.base_branches_per_call);
            println!("        \"branch_misses_per_call\": {:.3}", h.base_brmiss_per_call);
            println!("      }}");
        } else {
            println!("      }}");
        }
        println!("    }}{comma}");
    }
    println!("  ]");
    println!("}}");
}

pub fn run(args: &[String]) -> ExitCode {
    let fail = |msg: String| {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        ExitCode::from(1)
    };

    let mut pos: Vec<String> = Vec::new();
    let mut workload_spec = "auto".to_string();
    let mut queries: u64 = 1024;
    let mut cpu_name = "zen3".to_string();
    let mut profile_file: Option<String> = None;
    let mut compare_path: Option<String> = None;
    let mut compare_sym: Option<String> = None;
    let mut validate = false;
    let mut fit_out: Option<String> = None;
    let mut show_hotspots = false;
    let mut as_json = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--workload" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                workload_spec = v.clone();
            }
            "--queries" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                match v.parse::<u64>() {
                    Ok(n) if (1..=100_000).contains(&n) => queries = n,
                    _ => return fail(format!("invalid --queries `{v}` (expected 1..=100000)")),
                }
            }
            "--cpu" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                cpu_name = v.clone();
            }
            "--profile-file" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                profile_file = Some(v.clone());
            }
            "--compare" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                compare_path = Some(v.clone());
            }
            "--compare-symbol" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                compare_sym = Some(v.clone());
            }
            "--validate" => validate = true,
            "--fit-out" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                fit_out = Some(v.clone());
                validate = true;
            }
            "--hotspots" => show_hotspots = true,
            "--json" => as_json = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            other if other.starts_with('-') => {
                eprintln!("{}: unknown option `{other}`", color::error_label(color::stderr_enabled()));
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
            other => pos.push(other.to_string()),
        }
        i += 1;
    }

    let Some(obj_str) = pos.first() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let obj_path = PathBuf::from(obj_str);
    let wanted_sym = pos.get(1).map(String::as_str);

    let core = match CoreProfile::by_name(&cpu_name) {
        Ok(p) => p,
        Err(e) => return fail(e),
    };
    let prof = if let Some(ref pf) = profile_file {
        let text = match std::fs::read_to_string(pf) {
            Ok(t) => t,
            Err(e) => return fail(format!("reading profile `{pf}`: {e}")),
        };
        let core2 = match CoreProfile::from_json_overrides(core, &text) {
            Ok(p) => p,
            Err(e) => return fail(format!("parsing profile `{pf}`: {e}")),
        };
        FullProfile::from_core(core2).apply_extra_json(&text)
    } else {
        FullProfile::from_core(core)
    };

    let func_a = match load_elf_func(&obj_path, wanted_sym) {
        Ok(f) => f,
        Err(e) => return fail(e),
    };
    let prog_a = match decode_function(&func_a) {
        Ok(p) => p,
        Err(e) => return fail(e),
    };
    let workloads = match parse_workloads(&workload_spec, &prog_a.name) {
        Ok(w) => w,
        Err(e) => return fail(e),
    };

    let cmp = if let Some(ref cp) = compare_path {
        let p = PathBuf::from(cp);
        let f = match load_elf_func(&p, compare_sym.as_deref()) {
            Ok(f) => f,
            Err(e) => return fail(e),
        };
        let d = match decode_function(&f) {
            Ok(d) => d,
            Err(e) => return fail(e),
        };
        Some((p, d))
    } else {
        None
    };

    // Measure hardware counters once if `--validate` or `--fit-out` was requested.
    let mut hw_a_list: Vec<Option<HwCounters>> = Vec::new();
    let mut hw_b_list: Vec<Option<HwCounters>> = Vec::new();
    for wl in &workloads {
        let ha = if validate {
            match measure_hardware(&obj_path, &prog_a.name, wl, queries) {
                Ok(h) => Some(h),
                Err(e) => return fail(e),
            }
        } else { None };
        hw_a_list.push(ha);
        if let Some((ref bp, ref pb)) = cmp {
            let hb = if validate {
                match measure_hardware(bp, &pb.name, wl, queries) {
                    Ok(h) => Some(h),
                    Err(e) => return fail(e),
                }
            } else { None };
            hw_b_list.push(hb);
        }
    }

    // Optional Phase-B coordinate-descent residual fitting against measured hardware counters.
    let active_prof = if let Some(ref dest) = fit_out {
        let mut cases: Vec<(&DecodedProgram, &WorkloadKind, &HwCounters)> = Vec::new();
        for (idx, wl) in workloads.iter().enumerate() {
            if let Some(ref h) = hw_a_list[idx] { cases.push((&prog_a, wl, h)); }
            if let Some((_, ref pb)) = cmp
                && let Some(ref h) = hw_b_list[idx]
            {
                cases.push((pb, wl, h));
            }
        }
        let fit_q = queries.min(512);
        let (fitted, before_err, after_err) = match fit_profile_residuals(&prof, &cases, fit_q) {
            Ok(r) => r,
            Err(e) => return fail(e),
        };
        if let Some(parent) = Path::new(dest).parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = std::fs::create_dir_all(parent)
        {
            return fail(format!("creating output dir {}: {e}", parent.display()));
        }
        if let Err(e) = std::fs::write(dest, fitted.to_json()) {
            return fail(format!("writing fitted profile `{dest}`: {e}"));
        }
        if !as_json {
            let use_color = color::stdout_enabled();
            let after_s = if after_err < before_err {
                color::bold_green(&format!("{:.1}%", after_err * 100.0), use_color)
            } else {
                color::yellow(&format!("{:.1}%", after_err * 100.0), use_color)
            };
            println!(
                "{} residual loss {} {} {}  {}  {} {}",
                color::bold("perf-sim fit:", use_color),
                color::yellow(&format!("{:.1}%", before_err * 100.0), use_color),
                color::dim("->", use_color),
                after_s,
                color::dim(
                    &format!(
                        "(misp={}, L2={}, L3={}, MSHRs={}, prefetch={})",
                        fitted.core.branch_mispredict_cost,
                        fitted.core.load_l2_lat,
                        fitted.core.load_l3_lat,
                        fitted.l1_mshrs,
                        fitted.prefetch_depth,
                    ),
                    use_color,
                ),
                color::dim("->", use_color),
                dest,
            );
        }
        fitted
    } else {
        prof
    };

    let use_color = color::stdout_enabled();
    // Run final M_full(θ) simulations across all workloads.
    if let Some((_, ref pb)) = cmp {
        let mut pairs = Vec::new();
        let mut flat = Vec::new();
        for (idx, wl) in workloads.iter().enumerate() {
            let sa = match simulate_workload(&prog_a, &active_prof, wl, queries) {
                Ok(r) => r,
                Err(e) => return fail(e),
            };
            let sb = match simulate_workload(pb, &active_prof, wl, queries) {
                Ok(r) => r,
                Err(e) => return fail(e),
            };
            if sa.checksum != sb.checksum {
                eprintln!("warning: checksum mismatch on {} ({}={} vs {}={})",
                    wl.label(), prog_a.name, sa.checksum, pb.name, sb.checksum);
            }
            if as_json {
                flat.push((sa, hw_a_list[idx].clone()));
                flat.push((sb, hw_b_list[idx].clone()));
            } else {
                if idx > 0 { println!(); }
                print_sim_report(&sa, hw_a_list[idx].as_ref(), &active_prof, show_hotspots, use_color);
                println!();
                print_sim_report(&sb, hw_b_list[idx].as_ref(), &active_prof, show_hotspots, use_color);
                pairs.push((sa, hw_a_list[idx].clone(), sb, hw_b_list[idx].clone()));
            }
        }
        if as_json {
            print_json(&active_prof, &flat);
        } else {
            println!();
            print_compare_table(&pairs, &active_prof, use_color);
        }
    } else {
        let mut flat = Vec::new();
        for (idx, wl) in workloads.iter().enumerate() {
            let sa = match simulate_workload(&prog_a, &active_prof, wl, queries) {
                Ok(r) => r,
                Err(e) => return fail(e),
            };
            if as_json {
                flat.push((sa, hw_a_list[idx].clone()));
            } else {
                if idx > 0 { println!(); }
                print_sim_report(&sa, hw_a_list[idx].as_ref(), &active_prof, show_hotspots, use_color);
            }
        }
        if as_json {
            print_json(&active_prof, &flat);
        }
    }

    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::{
        render_compare_table, render_sim_report, FullProfile, HwCounters, PcHotspot, SimOutcome,
        SimStats,
    };
    use crate::color;
    use crate::perf_obj::CoreProfile;
    use std::collections::BTreeMap;

    #[test]
    fn perf_sim_plain_and_ansi_layouts_match() {
        let prof = FullProfile::from_core(CoreProfile::zen3());
        let mut hotspots = BTreeMap::new();
        hotspots.insert(
            0x65,
            PcHotspot {
                offset: 0x65,
                mnemonic: "jcc",
                execs: 1280,
                latency_sum: 12114,
                l1_misses: 0,
                l3_misses: 0,
                branch_misses: 627,
            },
        );
        let mut stats = SimStats::default();
        stats.calls = 128;
        stats.cycles = 16730;
        stats.instructions = 23155;
        stats.l1_accesses = 2304;
        stats.cond_branches = 4352;
        stats.branch_misses = 755;
        stats.stall_branch_misp = 13926;
        stats.stall_port_pressure = 704;
        stats.hotspots = hotspots;
        let sim = SimOutcome {
            symbol: "eytzinger_lower_bound".into(),
            workload: "eytzinger(N=1023, 8KiB)".into(),
            checksum: 42,
            stats,
        };
        let hw = HwCounters {
            cycles_per_call: 128.0,
            insns_per_call: 180.9,
            branches_per_call: 34.0,
            brmiss_per_call: 5.80,
            l1d_miss_per_call: 0.0,
            llc_miss_per_call: 0.0,
            raw_cycles_per_call: 134.5,
            raw_insns_per_call: 200.0,
            raw_branches_per_call: 37.0,
            raw_brmiss_per_call: 5.80,
            base_cycles_per_call: 6.5,
            base_insns_per_call: 19.1,
            base_branches_per_call: 3.0,
            base_brmiss_per_call: 0.0,
            checksum: 42,
            counter_ok: true,
        };

        let plain = render_sim_report(&sim, Some(&hw), &prof, true, false);
        let ansi = render_sim_report(&sim, Some(&hw), &prof, true, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert!(plain.contains("perf-sim: eytzinger_lower_bound"), "{plain}");
        assert!(plain.contains("top dynamic PC hotspots:"), "{plain}");
        assert!(plain.contains("0x0065 jcc"), "{plain}");
        assert!(plain.contains("hw-validate (checksum OK):"), "{plain}");
        assert_eq!(color::strip_ansi(&ansi), plain);

        let rows = vec![(sim.clone(), Some(hw.clone()), sim, Some(hw))];
        let cmp_plain = render_compare_table(&rows, &prof, false);
        let cmp_ansi = render_compare_table(&rows, &prof, true);
        assert!(!cmp_plain.contains('\x1b'));
        assert_eq!(color::strip_ansi(&cmp_ansi), cmp_plain);
    }

    #[test]
    fn stree_and_rh_workloads_parse_and_build() {
        let w_stree = super::parse_workloads("auto", "stree_lower_bound").unwrap();
        assert_eq!(w_stree.len(), 1);
        assert!(w_stree[0].label().starts_with("stree(N=1024"));

        let w_sweep = super::parse_workloads("stree-sweep", "x").unwrap();
        assert_eq!(w_sweep.len(), 3);

        let mut buf = vec![0u64; 80]; // 10 nodes = root + 9 children
        let mut nv = 1u64;
        super::build_stree(&mut buf, 10, 0, &mut nv);
        assert_eq!(nv, 161);
        for j in 0..7 {
            assert!(buf[j] < buf[j + 1]);
        }
        for j in 0..8 {
            assert!(buf[8 * (j + 1) + 7] < buf[j]);
            assert!(buf[j] < buf[8 * (j + 2)]);
        }

        let w_rh = super::parse_workloads("auto", "rh_get_or").unwrap();
        assert_eq!(w_rh.len(), 1);
        assert_eq!(w_rh[0].label(), "rh(cap=1024)");

        let w_rh_miss = super::parse_workloads("rh-miss:256", "x").unwrap();
        assert_eq!(w_rh_miss[0].label(), "rh-miss(cap=256)");

        let (meta, kv) = super::build_robin_hood(64, 48);
        assert_eq!(meta.iter().filter(|&&t| t > 0).count(), 48);
        for i in 0..48usize {
            let key = ((i as u64) + 1) * 2;
            let want = key.wrapping_mul(3).wrapping_add(7);
            let hx = key.wrapping_mul(0x9e3779b97f4a7c15);
            let mut idx = ((hx ^ (hx >> 32)) as usize) & 63;
            let mut tag = 1u64;
            let mut got = None;
            for _ in 0..64 {
                let occ = meta[idx];
                if occ < tag { break; }
                if occ == tag && kv[idx * 2] == key {
                    got = Some(kv[idx * 2 + 1]);
                    break;
                }
                idx = (idx + 1) & 63;
                tag += 1;
            }
            assert_eq!(got, Some(want), "key {key} lookup mismatch");
        }
    }

    #[test]
    fn prefetch_vs_demand_l1d_accounting_and_validate_report() {
        let prof = FullProfile::from_core(CoreProfile::zen3());
        let mut ooo = super::OoOMachine::new(prof.clone());
        let line_a: u64 = 0x1000;
        let line_b: u64 = 0x1002;
        // Put both lines in L2 (not L1) so fills come from L2.
        ooo.l2.insert(line_a, 0, false);
        ooo.l2.insert(line_b, 0, false);

        // Software prefetch fills line_a without counting as a demand L1D miss.
        ooo.issue_prefetch(line_a, 0, true);
        assert_eq!(ooo.stats.l1d_demand_misses, 0);
        assert_eq!(ooo.stats.l1d_prefetch_fills, 1);
        assert_eq!(ooo.stats.l1d_total_fills, 1);

        // Hardware stride prefetch does NOT increment software-prefetch L1D fill count.
        let line_hw: u64 = 0x1004;
        ooo.l2.insert(line_hw, 0, false);
        ooo.issue_prefetch(line_hw, 0, false);
        assert_eq!(ooo.stats.l1d_prefetch_fills, 1);
        assert_eq!(ooo.stats.prefetches_issued, 2);

        // Subsequent demand load to line_a hits the software-prefetched line.
        let (_done_a, miss_a, _) = ooo.step_load(0x10, line_a << 6, 8, 20, 20, false);
        assert!(!miss_a);
        assert_eq!(ooo.stats.l1d_demand_misses, 0);
        assert_eq!(ooo.stats.prefetches_useful, 1);

        // Demand load to unprefetched line_b incurs 1 demand miss -> total fills = 2.
        let (_done_b, miss_b, _) = ooo.step_load(0x20, line_b << 6, 8, 30, 30, false);
        assert!(miss_b);
        assert_eq!(ooo.stats.l1d_demand_misses, 1);
        assert_eq!(ooo.stats.l1d_prefetch_fills, 1);
        assert_eq!(ooo.stats.l1d_total_fills, 2);

        // Verify human report surfaces demand, sw_prefetch, and total fills in hw-validate.
        ooo.stats.calls = 1;
        ooo.stats.cycles = 50;
        ooo.stats.instructions = 20;
        let sim = SimOutcome {
            symbol: "pref_probe".into(),
            workload: "test".into(),
            checksum: 1,
            stats: ooo.stats,
        };
        let hw = HwCounters {
            cycles_per_call: 50.0,
            insns_per_call: 20.0,
            branches_per_call: 0.0,
            brmiss_per_call: 0.0,
            l1d_miss_per_call: 2.0,
            llc_miss_per_call: 0.0,
            checksum: 1,
            counter_ok: true,
            ..Default::default()
        };
        let rep = render_sim_report(&sim, Some(&hw), &prof, false, false);
        assert!(rep.contains("L1_dem=1.00"), "{rep}");
        assert!(rep.contains("L1_swpf=1.00"), "{rep}");
        assert!(rep.contains("L1_fill=2.00"), "{rep}");
        assert!(rep.contains("L1D_fill/call"), "{rep}");
        assert!(rep.contains("(demand=1.00/call, sw_prefetch=1.00/call)"), "{rep}");
    }

    #[test]
    fn split_load_and_store_64b_boundary_modeling() {
        let base_prof = FullProfile::from_core(CoreProfile::zen3());
        assert_eq!(base_prof.split_access_lat, 3);
        let custom_prof = base_prof.clone().apply_extra_json(r#"{"split_access_lat": 7}"#);
        assert_eq!(custom_prof.split_access_lat, 7);
        assert!(custom_prof.to_json().contains("\"split_access_lat\": 7"));

        // 1. Aligned vs split L1-resident loads (Zen 3 split_access_lat = 3).
        let mut ooo = super::OoOMachine::new(base_prof.clone());
        let addr_base: u64 = 0x10_0000;
        ooo.warm_buffer(addr_base, 128);
        // Offset 56 + width 8 = 64 -> still inside line 0 (NOT split).
        let (done_aligned, m_al, _) = ooo.step_load(0x10, addr_base + 56, 8, 10, 10, false);
        assert!(!m_al);
        assert_eq!(ooo.stats.line_splits, 0);
        assert_eq!(done_aligned, 10 + base_prof.core.load_l1_lat);

        // Offset 60 + width 8 = 68 > 64 -> crosses into line 1 (SPLIT).
        let (done_split, m_sp, _) = ooo.step_load(0x20, addr_base + 60, 8, 30, 30, false);
        assert!(!m_sp);
        assert_eq!(ooo.stats.line_splits, 1);
        assert_eq!(ooo.stats.l1d_demand_misses, 0);
        assert_eq!(done_split, 30 + base_prof.core.load_l1_lat + base_prof.split_access_lat);

        // 2. Split load where line 0 hits L1 but line 1 misses L1 -> L2:
        //    must charge 1 demand L1D miss and full L2 + split_access_lat latency!
        let mut ooo2 = super::OoOMachine::new(base_prof.clone());
        let a2: u64 = 0x20_0000;
        let line0 = a2 >> 6;
        let line1 = line0 + 1;
        ooo2.tlb_l1.access(a2 >> 12);
        ooo2.l1.insert(line0, 0, false);
        ooo2.l2.insert(line1, 0, false);
        let (done_miss2, m_sp2, _) = ooo2.step_load(0x30, a2 + 60, 8, 10, 10, false);
        assert!(m_sp2);
        assert_eq!(ooo2.stats.line_splits, 1);
        assert_eq!(ooo2.stats.l1d_demand_misses, 1);
        assert_eq!(ooo2.stats.l1d_total_fills, 1);
        assert_eq!(done_miss2, 10 + base_prof.core.load_l2_lat + base_prof.split_access_lat);
        assert!(ooo2.l1.contains(line1), "second cache line should be filled into L1");

        // 3. Split store charges split_access_lat, increments line_splits, and allocates both lines.
        let mut ooo3 = super::OoOMachine::new(base_prof.clone());
        let a3: u64 = 0x30_0000;
        let st_done = ooo3.step_store(0x40, a3 + 60, 8, 10, 10, 10);
        assert_eq!(ooo3.stats.line_splits, 1);
        assert_eq!(st_done, 10 + base_prof.core.store_lat + base_prof.split_access_lat);
        assert!(ooo3.l1.contains(a3 >> 6));
        assert!(ooo3.l1.contains((a3 >> 6) + 1));
    }
}
