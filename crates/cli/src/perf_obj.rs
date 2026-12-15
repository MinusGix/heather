//! `heather perf-obj <file.o> [symbol]` (`heather obj perf ...`):
//! Mechanistic x86-64 core performance predictor over ELF64 object files
//! (docs/native/performance-models-design.md §3, §6.6, §7).
//!
//! Mirrors the parametric `CoreProfile` (`θ`: `zen3`, `golden-cove`, `unit`, or
//! a custom calibrated JSON profile) and discrete-event dependency DAG +
//! port-pressure model of `lib/native/perf/x86_64_cost.hthr`.
//!
//! Runs identically on Heather-compiled `.o` files (from `compile-owned --asm`
//! or `crates/linked/generated/*.s`) and GCC/Clang `-O3` `.o` files, splitting
//! code into basic blocks, detecting natural loops, flagging inner-loop
//! conditional branches, and supporting side-by-side `--compare` diffs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::process::ExitCode;

use crate::color;
use crate::lift_obj::{self, Symbol};
use crate::perf_heatmap;

const USAGE: &str = "usage: heather obj perf <file.o> [symbol] [--cpu <zen2|zen3|zen4|skylake|icelake|alderlake|golden-cove|sapphire-rapids|unit>] [--profile-file <path.json>] [--misp-rate <pct>] [--compare <other.o>] [--compare-symbol <symbol>] [--blocks] [--json] [--heatmap] [--heatmap-json] [--heatmap-html <file.html>]";

// ---------------------------------------------------------------------------
// Parametric microarchitecture profile (`CoreProfile` = `θ`, matching x86_64_cost.hthr)

#[derive(Clone, Debug)]
pub(crate) struct CoreProfile {
    pub(crate) name: String,
    pub(crate) issue_width: u64,
    pub(crate) alu_pipes: u64,
    pub(crate) agu_load_pipes: u64,
    pub(crate) store_pipes: u64,
    pub(crate) branch_pipes: u64,
    pub(crate) mul_pipes: u64,
    pub(crate) rob_size: u64,
    pub(crate) fetch_window_bytes: u64,
    pub(crate) alu_lat: u64,
    pub(crate) mul_lat: u64,
    pub(crate) div_lat: u64,
    pub(crate) shift_lat: u64,
    pub(crate) shift_cl_lat: u64,
    pub(crate) popcnt_lat: u64,
    pub(crate) tzcnt_lat: u64,
    pub(crate) lzcnt_lat: u64,
    pub(crate) bswap_lat: u64,
    pub(crate) bswap_uops: u64,
    pub(crate) lea_simple_lat: u64,
    pub(crate) lea_complex_lat: u64,
    pub(crate) cmov_lat: u64,
    pub(crate) cmov_uops: u64,
    pub(crate) setcc_lat: u64,
    pub(crate) setcc_uops: u64,
    pub(crate) mov_elim: bool,
    pub(crate) load_l1_lat: u64,
    pub(crate) load_l2_lat: u64,
    pub(crate) load_l3_lat: u64,
    pub(crate) dram_lat: u64,
    pub(crate) store_lat: u64,
    pub(crate) stlf_fast_lat: u64,
    pub(crate) branch_mispredict_cost: u64,
}

impl CoreProfile {
    pub(crate) fn zen3() -> Self {
        Self {
            name: "zen3".into(),
            issue_width: 6,
            alu_pipes: 4,
            agu_load_pipes: 3,
            store_pipes: 2,
            branch_pipes: 2,
            mul_pipes: 1,
            rob_size: 256,
            fetch_window_bytes: 32,
            alu_lat: 1,
            mul_lat: 3,
            div_lat: 17,
            shift_lat: 1,
            shift_cl_lat: 1,
            popcnt_lat: 1,
            tzcnt_lat: 2,
            lzcnt_lat: 1,
            bswap_lat: 1,
            bswap_uops: 1,
            lea_simple_lat: 1,
            lea_complex_lat: 2,
            cmov_lat: 1,
            cmov_uops: 1,
            setcc_lat: 1,
            setcc_uops: 1,
            mov_elim: true,
            load_l1_lat: 4,
            load_l2_lat: 12,
            load_l3_lat: 46,
            dram_lat: 200,
            store_lat: 1,
            stlf_fast_lat: 5,
            branch_mispredict_cost: 13,
        }
    }

    pub(crate) fn golden_cove() -> Self {
        Self {
            name: "golden-cove".into(),
            issue_width: 6,
            alu_pipes: 5,
            agu_load_pipes: 3,
            store_pipes: 2,
            branch_pipes: 2,
            mul_pipes: 1,
            rob_size: 512,
            fetch_window_bytes: 32,
            alu_lat: 1,
            mul_lat: 3,
            div_lat: 18,
            shift_lat: 1,
            shift_cl_lat: 2,
            popcnt_lat: 3,
            tzcnt_lat: 3,
            lzcnt_lat: 3,
            bswap_lat: 2,
            bswap_uops: 2,
            lea_simple_lat: 1,
            lea_complex_lat: 3,
            cmov_lat: 1,
            cmov_uops: 1,
            setcc_lat: 2,
            setcc_uops: 2,
            mov_elim: true,
            load_l1_lat: 5,
            load_l2_lat: 15,
            load_l3_lat: 50,
            dram_lat: 200,
            store_lat: 1,
            stlf_fast_lat: 5,
            branch_mispredict_cost: 14,
        }
    }

    pub(crate) fn unit() -> Self {
        Self {
            name: "unit".into(),
            issue_width: 4,
            alu_pipes: 4,
            agu_load_pipes: 2,
            store_pipes: 1,
            branch_pipes: 1,
            mul_pipes: 1,
            rob_size: 128,
            fetch_window_bytes: 16,
            alu_lat: 1,
            mul_lat: 1,
            div_lat: 1,
            shift_lat: 1,
            shift_cl_lat: 1,
            popcnt_lat: 1,
            tzcnt_lat: 1,
            lzcnt_lat: 1,
            bswap_lat: 1,
            bswap_uops: 1,
            lea_simple_lat: 1,
            lea_complex_lat: 1,
            cmov_lat: 1,
            cmov_uops: 1,
            setcc_lat: 1,
            setcc_uops: 1,
            mov_elim: false,
            load_l1_lat: 1,
            load_l2_lat: 1,
            load_l3_lat: 1,
            dram_lat: 1,
            store_lat: 1,
            stlf_fast_lat: 1,
            branch_mispredict_cost: 10,
        }
    }

    fn find_llvm_profile(slug: &str) -> Option<std::path::PathBuf> {
        let rel = format!("profiles/llvm/{slug}.json");
        let p = std::path::PathBuf::from(&rel);
        if p.is_file() {
            return Some(p);
        }
        if let Ok(exe) = std::env::current_exe() {
            let mut cur = exe.parent();
            while let Some(dir) = cur {
                let cand = dir.join(&rel);
                if cand.is_file() {
                    return Some(cand);
                }
                cur = dir.parent();
            }
        }
        None
    }

    pub(crate) fn by_name(name: &str) -> Result<Self, String> {
        if name == "unit" {
            return Ok(Self::unit());
        }
        let llvm_slug = match name {
            "zen2" => Some(("zen2", Self::zen3())),
            "zen3" => Some(("zen3", Self::zen3())),
            "zen4" => Some(("zen4", Self::zen3())),
            "skylake" => Some(("skylake", Self::golden_cove())),
            "icelake" => Some(("icelake", Self::golden_cove())),
            "alderlake" | "golden-cove" | "golden_cove" => Some(("alderlake", Self::golden_cove())),
            "sapphire-rapids" | "sapphire_rapids" => Some(("sapphire_rapids", Self::golden_cove())),
            _ => None,
        };
        if let Some((slug, fallback)) = llvm_slug {
            if let Some(path) = Self::find_llvm_profile(slug) {
                if let Ok(text) = std::fs::read_to_string(&path) {
                    let mut p = Self::from_json_overrides(fallback, &text)?;
                    if name == "golden-cove" || name == "golden_cove" {
                        p.name = name.to_string();
                    }
                    return Ok(p);
                }
            }
            return match name {
                "zen3" => Ok(Self::zen3()),
                "golden-cove" | "golden_cove" | "alderlake" => Ok(Self::golden_cove()),
                _ => Err(format!(
                    "profile `{name}` requires `profiles/llvm/{slug}.json` (not found relative to cwd/binary); pass `--profile-file <path.json>`"
                )),
            };
        }
        Err(format!(
            "unknown profile `{name}` (expected `zen2`, `zen3`, `zen4`, `skylake`, `icelake`, `alderlake`, `golden-cove`, `sapphire-rapids`, or `unit`)"
        ))
    }

    /// Split top-level comma-separated `"key": value` pairs of a JSON object,
    /// respecting quoted strings and skipping nested `{...}` / `[...]` values.
    fn split_json_top_fields(text: &str) -> Result<Vec<(String, String)>, String> {
        let s = text.trim();
        let Some(inner) = s.strip_prefix('{').and_then(|x| x.strip_suffix('}')) else {
            return Err("JSON profile must be a `{ ... }` object".into());
        };
        let mut out = Vec::new();
        let bytes = inner.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            while i < bytes.len() && (bytes[i].is_ascii_whitespace() || bytes[i] == b',') {
                i += 1;
            }
            if i >= bytes.len() {
                break;
            }
            if bytes[i] != b'"' {
                return Err(format!("expected JSON key string near `{}`", &inner[i..inner.len().min(i + 24)]));
            }
            let kstart = i + 1;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    break;
                }
                i += 1;
            }
            if i >= bytes.len() {
                return Err("unterminated JSON key string".into());
            }
            let key = inner[kstart..i].to_string();
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= bytes.len() || bytes[i] != b':' {
                return Err(format!("expected `:` after JSON key `{key}`"));
            }
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            let vstart = i;
            let mut depth = 0i32;
            let mut in_str = false;
            while i < bytes.len() {
                let c = bytes[i];
                if in_str {
                    if c == b'\\' {
                        i += 2;
                        continue;
                    }
                    if c == b'"' {
                        in_str = false;
                    }
                } else {
                    match c {
                        b'"' => in_str = true,
                        b'{' | b'[' => depth += 1,
                        b'}' | b']' => depth -= 1,
                        b',' if depth == 0 => break,
                        _ => {}
                    }
                }
                i += 1;
            }
            let val = inner[vstart..i].trim().to_string();
            out.push((key, val));
        }
        Ok(out)
    }

    /// Flat/top-level JSON override reader (`{ "name": "...", "alu_lat": 1, ... }`)
    /// so both LLVM-derived profiles (`profiles/llvm/*.json`) and empirically fitted
    /// profiles load cleanly without extra crate dependencies.
    pub(crate) fn from_json_overrides(base: Self, text: &str) -> Result<Self, String> {
        let mut p = base;
        for (k, v) in Self::split_json_top_fields(text)? {
            let parse_u64 = || -> Result<u64, String> {
                if let Ok(n) = v.parse::<u64>() {
                    return Ok(n);
                }
                if let Ok(f) = v.parse::<f64>() && f >= 0.0 {
                    return Ok(f.round() as u64);
                }
                Err(format!("invalid number `{v}` for `{k}`"))
            };
            match k.as_str() {
                "name" => p.name = v.trim_matches('"').to_string(),
                "issue_width" => p.issue_width = parse_u64()?,
                "alu_pipes" => p.alu_pipes = parse_u64()?,
                "agu_load_pipes" => p.agu_load_pipes = parse_u64()?,
                "store_pipes" => p.store_pipes = parse_u64()?,
                "branch_pipes" => p.branch_pipes = parse_u64()?,
                "mul_pipes" => p.mul_pipes = parse_u64()?,
                "rob_size" => p.rob_size = parse_u64()?,
                "fetch_window_bytes" => p.fetch_window_bytes = parse_u64()?,
                "alu_lat" => p.alu_lat = parse_u64()?,
                "mul_lat" => p.mul_lat = parse_u64()?,
                "div_lat" => p.div_lat = parse_u64()?,
                "shift_lat" => p.shift_lat = parse_u64()?,
                "shift_cl_lat" => p.shift_cl_lat = parse_u64()?,
                "bitcount_lat" => {
                    let lat = parse_u64()?;
                    p.popcnt_lat = lat;
                    p.tzcnt_lat = lat;
                    p.lzcnt_lat = lat;
                }
                "popcnt_lat" => p.popcnt_lat = parse_u64()?,
                "tzcnt_lat" => p.tzcnt_lat = parse_u64()?,
                "lzcnt_lat" => p.lzcnt_lat = parse_u64()?,
                "bswap_lat" => p.bswap_lat = parse_u64()?,
                "bswap_uops" => p.bswap_uops = parse_u64()?,
                "lea_lat" | "lea_simple_lat" => p.lea_simple_lat = parse_u64()?,
                "lea_complex_lat" => p.lea_complex_lat = parse_u64()?,
                "cmov_lat" => p.cmov_lat = parse_u64()?,
                "cmov_uops" => p.cmov_uops = parse_u64()?,
                "setcc_lat" => p.setcc_lat = parse_u64()?,
                "setcc_uops" => p.setcc_uops = parse_u64()?,
                "mov_elim" => p.mov_elim = match v.as_str() {
                    "true" => true,
                    "false" => false,
                    _ => return Err(format!("invalid boolean `{v}` for `mov_elim`")),
                },
                "load_l1_lat" => p.load_l1_lat = parse_u64()?,
                "load_l2_lat" => p.load_l2_lat = parse_u64()?,
                "load_l3_lat" => p.load_l3_lat = parse_u64()?,
                "dram_lat" => p.dram_lat = parse_u64()?,
                "store_lat" => p.store_lat = parse_u64()?,
                "stlf_fast_lat" | "store_fwd_lat" => p.stlf_fast_lat = parse_u64()?,
                "branch_mispredict_cost" => p.branch_mispredict_cost = parse_u64()?,
                _ => {}
            }
        }
        Ok(p)
    }
}

// ---------------------------------------------------------------------------
// Decoded x86-64 operation & µop descriptor

const RSP: u8 = 4;
const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ControlFlow {
    Fallthrough,
    Jcc(usize),
    Jmp(usize),
    Call(usize),
    Ret,
}

#[derive(Clone, Debug)]
pub(crate) struct DecodedOp {
    pub(crate) offset: usize,
    pub(crate) len: usize,
    pub(crate) mnemonic: &'static str,
    pub(crate) disasm: String,
    pub(crate) flow: ControlFlow,
    pub(crate) latency: u64,
    pub(crate) uops: u64,
    pub(crate) alu_work: u64,
    pub(crate) load_work: u64,
    pub(crate) store_work: u64,
    pub(crate) branch_work: u64,
    pub(crate) mul_work: u64,
    pub(crate) div_work: u64,
    pub(crate) reads: Vec<u8>,
    pub(crate) writes: Vec<u8>,
    pub(crate) reads_flags: bool,
    pub(crate) writes_flags: bool,
    pub(crate) is_spill: bool,
    pub(crate) is_branch: bool,
    pub(crate) is_load: bool,
    pub(crate) is_store: bool,
}

#[derive(Clone, Debug)]
struct MemOpInfo {
    modrm_len: usize, // bytes consumed starting at ModRM (ModRM + optional SIB + optional disp)
    base: Option<u8>,
    index: Option<u8>,
    scale: u8,
    has_disp: bool,
    disp: i32,
    rip_rel: bool,
    is_reg: bool,
    rm_reg: u8,
    reg_field: u8,
}

const REG64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
];
const REG32: [&str; 16] = [
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi",
    "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
];
const REG16: [&str; 16] = [
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di",
    "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
];
const REG8_REX: [&str; 16] = [
    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil",
    "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
];
const REG8_NOREX: [&str; 8] = ["al", "cl", "dl", "bl", "ah", "ch", "dh", "bh"];

fn reg64(r: u8) -> &'static str { REG64[(r & 15) as usize] }
fn reg32(r: u8) -> &'static str { REG32[(r & 15) as usize] }
fn reg16(r: u8) -> &'static str { REG16[(r & 15) as usize] }
fn reg8(r: u8, has_rex: bool) -> &'static str {
    if has_rex || r >= 8 { REG8_REX[(r & 15) as usize] } else { REG8_NOREX[(r & 7) as usize] }
}
fn reg_sized(r: u8, rex_w: bool, has_66: bool, byte_op: bool, has_rex: bool) -> &'static str {
    if byte_op {
        reg8(r, has_rex)
    } else if rex_w {
        reg64(r)
    } else if has_66 {
        reg16(r)
    } else {
        reg32(r)
    }
}
fn size_ptr(rex_w: bool, has_66: bool, byte_op: bool) -> &'static str {
    if byte_op { "byte ptr" } else if rex_w { "qword ptr" } else if has_66 { "word ptr" } else { "dword ptr" }
}
fn cond_code(low4: u8) -> &'static str {
    match low4 & 0xf {
        0x0 => "o", 0x1 => "no", 0x2 => "b", 0x3 => "ae",
        0x4 => "e", 0x5 => "ne", 0x6 => "be", 0x7 => "a",
        0x8 => "s", 0x9 => "ns", 0xa => "p", 0xb => "np",
        0xc => "l", 0xd => "ge", 0xe => "le", _ => "g",
    }
}
fn fmt_rel(rel: isize) -> String {
    if rel >= 0 {
        if rel <= 0xff { format!("+0x{rel:02x}") } else { format!("+0x{rel:x}") }
    } else {
        let mag = rel.unsigned_abs();
        if mag <= 0xff { format!("-0x{mag:02x}") } else { format!("-0x{mag:x}") }
    }
}
fn fmt_imm_u64(v: u64) -> String {
    if v <= 9 { format!("{v}") } else { format!("{v:#x}") }
}
fn fmt_imm_i64(v: i64) -> String {
    if (-9..=9).contains(&v) {
        format!("{v}")
    } else if v < 0 {
        format!("-{:#x}", v.unsigned_abs())
    } else {
        format!("{v:#x}")
    }
}
fn read_imm_u64(b: &[u8], len: usize) -> Option<u64> {
    if b.len() < len { return None; }
    Some(match len {
        1 => b[0] as u64,
        2 => u16::from_le_bytes([b[0], b[1]]) as u64,
        4 => u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as u64,
        8 => u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
        _ => return None,
    })
}
fn read_imm_i64(b: &[u8], len: usize) -> Option<i64> {
    if b.len() < len { return None; }
    Some(match len {
        1 => b[0] as i8 as i64,
        2 => i16::from_le_bytes([b[0], b[1]]) as i64,
        4 => i32::from_le_bytes([b[0], b[1], b[2], b[3]]) as i64,
        8 => i64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
        _ => return None,
    })
}
fn fmt_mem(info: &MemOpInfo, prefix: Option<&str>) -> String {
    let mut inner = String::new();
    if info.rip_rel {
        inner.push_str("rip");
    } else if let Some(base) = info.base {
        inner.push_str(reg64(base));
    }
    if let Some(idx) = info.index {
        if !inner.is_empty() {
            inner.push_str(" + ");
        }
        inner.push_str(reg64(idx));
        let sc = 1u8 << info.scale;
        if sc > 1 {
            inner.push('*');
            inner.push_str(&sc.to_string());
        }
    }
    if info.has_disp && (info.disp != 0 || inner.is_empty()) {
        if inner.is_empty() {
            inner.push_str(&fmt_imm_i64(info.disp as i64));
        } else if info.disp > 0 {
            inner.push_str(&format!(" + {:#x}", info.disp));
        } else {
            inner.push_str(&format!(" - {:#x}", info.disp.unsigned_abs()));
        }
    }
    match prefix {
        Some(p) => format!("{p} [{inner}]"),
        None => format!("[{inner}]"),
    }
}

fn parse_modrm(b: &[u8], rex_r: u8, rex_x: u8, rex_b: u8) -> Option<MemOpInfo> {
    let m = *b.first()?;
    let md = m >> 6;
    let reg_field = ((m >> 3) & 7) | (rex_r << 3);
    let rm = m & 7;
    if md == 3 {
        return Some(MemOpInfo {
            modrm_len: 1,
            base: None,
            index: None,
            scale: 0,
            has_disp: false,
            disp: 0,
            rip_rel: false,
            is_reg: true,
            rm_reg: rm | (rex_b << 3),
            reg_field,
        });
    }
    let mut len = 1usize;
    let mut base = None;
    let mut index = None;
    let mut scale = 0u8;
    let mut has_disp = false;
    let mut disp = 0i32;
    let mut rip_rel = false;
    if rm == 4 {
        let sib = *b.get(1)?;
        len += 1;
        scale = sib >> 6;
        let idx_raw = ((sib >> 3) & 7) | (rex_x << 3);
        if idx_raw != 4 {
            index = Some(idx_raw);
        }
        let base_low = sib & 7;
        if md == 0 && base_low == 5 {
            if b.len() < len + 4 { return None; }
            disp = i32::from_le_bytes([b[len], b[len + 1], b[len + 2], b[len + 3]]);
            len += 4; // disp32, no base
            has_disp = true;
        } else {
            base = Some(base_low | (rex_b << 3));
        }
    } else if md == 0 && rm == 5 {
        if b.len() < len + 4 { return None; }
        disp = i32::from_le_bytes([b[len], b[len + 1], b[len + 2], b[len + 3]]);
        len += 4; // RIP-relative disp32
        has_disp = true;
        rip_rel = true;
    } else {
        base = Some(rm | (rex_b << 3));
    }
    if md == 1 {
        disp = *b.get(len)? as i8 as i32;
        len += 1;
        has_disp = true;
    } else if md == 2 {
        if b.len() < len + 4 { return None; }
        disp = i32::from_le_bytes([b[len], b[len + 1], b[len + 2], b[len + 3]]);
        len += 4;
        has_disp = true;
    }
    if b.len() < len {
        return None;
    }
    Some(MemOpInfo {
        modrm_len: len,
        base,
        index,
        scale,
        has_disp,
        disp,
        rip_rel,
        is_reg: false,
        rm_reg: 0,
        reg_field,
    })
}

fn mem_addr_reads(m: &MemOpInfo) -> Vec<u8> {
    let mut r = Vec::new();
    if let Some(b) = m.base { r.push(b); }
    if let Some(i) = m.index { r.push(i); }
    r
}

fn is_rsp_slot(m: &MemOpInfo) -> bool {
    !m.is_reg && m.base == Some(RSP) && m.index.is_none()
}

fn sign_ext_i32(b: &[u8]) -> Option<isize> {
    if b.len() < 4 { return None; }
    Some(i32::from_le_bytes([b[0], b[1], b[2], b[3]]) as isize)
}

fn sign_ext_i8(b: u8) -> isize { b as i8 as isize }

fn rel_target(offset: usize, ins_len: usize, rel: isize) -> usize {
    (offset as isize + ins_len as isize + rel).max(0) as usize
}

fn make_alu(offset: usize, len: usize, mnemonic: &'static str, disasm: String, lat: u64, reads: Vec<u8>, writes: Vec<u8>, rf: bool, wf: bool) -> DecodedOp {
    DecodedOp {
        offset, len, mnemonic, disasm, flow: ControlFlow::Fallthrough,
        latency: lat, uops: 1, alu_work: 1, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
        reads, writes, reads_flags: rf, writes_flags: wf,
        is_spill: false, is_branch: false, is_load: false, is_store: false,
    }
}

fn make_nop(offset: usize, len: usize, mnemonic: &'static str) -> DecodedOp {
    DecodedOp {
        offset, len, mnemonic, disasm: mnemonic.to_string(), flow: ControlFlow::Fallthrough,
        latency: 0, uops: 0, alu_work: 0, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
        reads: vec![], writes: vec![], reads_flags: false, writes_flags: false,
        is_spill: false, is_branch: false, is_load: false, is_store: false,
    }
}

/// Decode one x86-64 instruction at `offset` into a `DecodedOp` scored under `p`.
/// Covers both Heather's emitted forms (including indexed loads, `tzcnt`/`popcnt`,
/// `not`, `logic imm`, `rep stos`, System V `push`/`pop`) and GCC `-O2`/`-O3` forms.
pub(crate) fn decode_op(bytes: &[u8], offset: usize, p: &CoreProfile) -> Option<DecodedOp> {
    let b = &bytes[offset..];
    if b.is_empty() { return None; }

    // ENDBR64: F3 0F 1E FA
    if b.starts_with(&[0xf3, 0x0f, 0x1e, 0xfa]) {
        return Some(make_nop(offset, 4, "endbr64"));
    }

    // REP STOSD (F3 AB) / REP STOSQ (F3 48 AB)
    if b.starts_with(&[0xf3, 0xab]) {
        return Some(DecodedOp {
            offset, len: 2, mnemonic: "rep stosd", disasm: "rep stosd".into(), flow: ControlFlow::Fallthrough,
            latency: p.store_lat * 2, uops: 4, alu_work: 1, load_work: 0, store_work: 2, branch_work: 0, mul_work: 0, div_work: 0,
            reads: vec![RAX, RCX, 7], writes: vec![RCX, 7], reads_flags: false, writes_flags: false,
            is_spill: false, is_branch: false, is_load: false, is_store: true,
        });
    }
    if b.starts_with(&[0xf3, 0x48, 0xab]) {
        return Some(DecodedOp {
            offset, len: 3, mnemonic: "rep stosq", disasm: "rep stosq".into(), flow: ControlFlow::Fallthrough,
            latency: p.store_lat * 2, uops: 4, alu_work: 1, load_work: 0, store_work: 2, branch_work: 0, mul_work: 0, div_work: 0,
            reads: vec![RAX, RCX, 7], writes: vec![RCX, 7], reads_flags: false, writes_flags: false,
            is_spill: false, is_branch: false, is_load: false, is_store: true,
        });
    }

    // TZCNT / LZCNT / POPCNT: F3 [REX] 0F (BC|BD|B8) /r
    if b[0] == 0xf3 {
        let mut idx = 1usize;
        let (mut rw, mut rr, mut rx, mut rb) = (false, 0u8, 0u8, 0u8);
        if let Some(&x) = b.get(idx) {
            if x & 0xf0 == 0x40 {
                rw = (x >> 3) & 1 != 0;
                rr = (x >> 2) & 1;
                rx = (x >> 1) & 1;
                rb = x & 1;
                idx += 1;
            }
        }
        if b.get(idx) == Some(&0x0f) {
            if let Some(&op2) = b.get(idx + 1) {
                let mnem = match op2 {
                    0xbc => Some(("tzcnt", p.tzcnt_lat)),
                    0xbd => Some(("lzcnt", p.lzcnt_lat)),
                    0xb8 => Some(("popcnt", p.popcnt_lat)),
                    _ => None,
                };
                if let Some((mname, blat)) = mnem {
                    let info = parse_modrm(&b[idx + 2..], rr, rx, rb)?;
                    let len = idx + 2 + info.modrm_len;
                    let dst = reg_sized(info.reg_field, rw, false, false, rw || rr != 0);
                    if info.is_reg {
                        let src = reg_sized(info.rm_reg, rw, false, false, rw || rb != 0);
                        let disasm = format!("{mname} {dst}, {src}");
                        return Some(make_alu(offset, len, mname, disasm, blat, vec![info.rm_reg], vec![info.reg_field], false, true));
                    } else {
                        let disasm = format!("{mname} {dst}, {}", fmt_mem(&info, None));
                        return Some(DecodedOp {
                            offset, len, mnemonic: mname, disasm, flow: ControlFlow::Fallthrough,
                            latency: p.load_l1_lat + blat, uops: 2, alu_work: 1, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                            reads: mem_addr_reads(&info), writes: vec![info.reg_field], reads_flags: false, writes_flags: true,
                            is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: false,
                        });
                    }
                }
            }
        }
    }

    // Legacy operand-size/segment prefixes used in multi-byte NOPs (66 90, 66 2E 0F 1F ...)
    let mut pos = 0usize;
    let mut has_66 = false;
    while pos < b.len() && (b[pos] == 0x66 || b[pos] == 0x2e) {
        if b[pos] == 0x66 { has_66 = true; }
        pos += 1;
    }

    // Optional REX prefix
    let mut rex = 0u8;
    let mut has_rex = false;
    if pos < b.len() && (b[pos] & 0xf0 == 0x40) {
        rex = b[pos];
        has_rex = true;
        pos += 1;
    }
    let rex_w = (rex >> 3) & 1 != 0;
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;

    let op = *b.get(pos)?;
    let rest = &b[pos + 1..];

    // Single-byte NOP (90) / 66 90
    if op == 0x90 {
        return Some(make_nop(offset, pos + 1, "nop"));
    }

    // RET (C3)
    if op == 0xc3 && pos == 0 {
        return Some(DecodedOp {
            offset, len: 1, mnemonic: "ret", disasm: "ret".into(), flow: ControlFlow::Ret,
            latency: 2, uops: 2, alu_work: 0, load_work: 1, store_work: 0, branch_work: 1, mul_work: 0, div_work: 0,
            reads: vec![RSP], writes: vec![RSP], reads_flags: false, writes_flags: false,
            is_spill: false, is_branch: false, is_load: true, is_store: false,
        });
    }

    // PUSH r64 (50..57) / POP r64 (58..5F)
    if (0x50..=0x57).contains(&op) && !has_66 {
        let r = (op - 0x50) | (rex_b << 3);
        return Some(DecodedOp {
            offset, len: pos + 1, mnemonic: "push", disasm: format!("push {}", reg64(r)), flow: ControlFlow::Fallthrough,
            latency: p.store_lat, uops: 1, alu_work: 0, load_work: 0, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
            reads: vec![RSP, r], writes: vec![RSP], reads_flags: false, writes_flags: false,
            is_spill: true, is_branch: false, is_load: false, is_store: true,
        });
    }
    if (0x58..=0x5f).contains(&op) && !has_66 {
        let r = (op - 0x58) | (rex_b << 3);
        return Some(DecodedOp {
            offset, len: pos + 1, mnemonic: "pop", disasm: format!("pop {}", reg64(r)), flow: ControlFlow::Fallthrough,
            latency: p.load_l1_lat, uops: 1, alu_work: 0, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
            reads: vec![RSP], writes: vec![RSP, r], reads_flags: false, writes_flags: false,
            is_spill: true, is_branch: false, is_load: true, is_store: false,
        });
    }

    // CDQ / CQO (99)
    if op == 0x99 {
        let mnem = if rex_w { "cqo" } else { "cdq" };
        return Some(make_alu(offset, pos + 1, mnem, mnem.into(), p.alu_lat, vec![RAX], vec![RDX], false, false));
    }

    // Short Jcc (70..7F ib), Short JMP (EB ib), Near JMP (E9 id), Near CALL (E8 id)
    if (0x70..=0x7f).contains(&op) && pos == 0 {
        let disp = *rest.first()?;
        let rel = sign_ext_i8(disp);
        let len = 2;
        let cc = cond_code(op & 0xf);
        return Some(DecodedOp {
            offset, len, mnemonic: "jcc", disasm: format!("j{cc} {}", fmt_rel(rel)),
            flow: ControlFlow::Jcc(rel_target(offset, len, rel)),
            latency: 1, uops: 1, alu_work: 0, load_work: 0, store_work: 0, branch_work: 1, mul_work: 0, div_work: 0,
            reads: vec![], writes: vec![], reads_flags: true, writes_flags: false,
            is_spill: false, is_branch: true, is_load: false, is_store: false,
        });
    }
    if op == 0xeb && pos == 0 {
        let disp = *rest.first()?;
        let rel = sign_ext_i8(disp);
        let len = 2;
        return Some(DecodedOp {
            offset, len, mnemonic: "jmp", disasm: format!("jmp {}", fmt_rel(rel)),
            flow: ControlFlow::Jmp(rel_target(offset, len, rel)),
            latency: 0, uops: 1, alu_work: 0, load_work: 0, store_work: 0, branch_work: 1, mul_work: 0, div_work: 0,
            reads: vec![], writes: vec![], reads_flags: false, writes_flags: false,
            is_spill: false, is_branch: false, is_load: false, is_store: false,
        });
    }
    if op == 0xe9 && pos == 0 {
        let disp = sign_ext_i32(rest)?;
        let len = 5;
        return Some(DecodedOp {
            offset, len, mnemonic: "jmp", disasm: format!("jmp {}", fmt_rel(disp)),
            flow: ControlFlow::Jmp(rel_target(offset, len, disp)),
            latency: 0, uops: 1, alu_work: 0, load_work: 0, store_work: 0, branch_work: 1, mul_work: 0, div_work: 0,
            reads: vec![], writes: vec![], reads_flags: false, writes_flags: false,
            is_spill: false, is_branch: false, is_load: false, is_store: false,
        });
    }
    if op == 0xe8 && pos == 0 {
        let disp = sign_ext_i32(rest)?;
        let len = 5;
        let target = rel_target(offset, len, disp);
        return Some(DecodedOp {
            offset, len, mnemonic: "call", disasm: format!("call {target:#x}"),
            flow: ControlFlow::Call(target),
            latency: 2, uops: 2, alu_work: 0, load_work: 0, store_work: 1, branch_work: 1, mul_work: 0, div_work: 0,
            reads: vec![RSP], writes: vec![RSP], reads_flags: false, writes_flags: false,
            is_spill: false, is_branch: false, is_load: false, is_store: true,
        });
    }

    // MOV r64, imm64 (REX.W B8..BF io) or MOV r32, imm32 ([REX] B8..BF id)
    if (0xb8..=0xbf).contains(&op) {
        let dst = (op - 0xb8) | (rex_b << 3);
        let imm_len = if rex_w { 8 } else if has_66 { 2 } else { 4 };
        let imm = read_imm_u64(rest, imm_len)?;
        let mnem = if rex_w { "movabs" } else { "mov" };
        let rname = reg_sized(dst, rex_w, has_66, false, has_rex);
        let disasm = format!("{mnem} {rname}, {}", fmt_imm_u64(imm));
        return Some(make_alu(offset, pos + 1 + imm_len, mnem, disasm, p.alu_lat, vec![], vec![dst], false, false));
    }

    // MOV r/m, imm (C6 /0 ib, C7 /0 id)
    if matches!(op, 0xc6 | 0xc7) {
        let info = parse_modrm(rest, 0, rex_x, rex_b)?;
        if (info.reg_field & 7) == 0 {
            let byte_op = op == 0xc6;
            let imm_len = if byte_op { 1 } else if has_66 { 2 } else { 4 };
            let len = pos + 1 + info.modrm_len + imm_len;
            if b.len() < len { return None; }
            let imm = if rex_w {
                fmt_imm_i64(read_imm_i64(&rest[info.modrm_len..], imm_len)?)
            } else {
                fmt_imm_u64(read_imm_u64(&rest[info.modrm_len..], imm_len)?)
            };
            if info.is_reg {
                let dst = reg_sized(info.rm_reg, rex_w, has_66, byte_op, has_rex);
                let disasm = format!("mov {dst}, {imm}");
                return Some(make_alu(offset, len, "mov", disasm, p.alu_lat, vec![], vec![info.rm_reg], false, false));
            }
            let spill = is_rsp_slot(&info);
            let disasm = format!("mov {}, {imm}", fmt_mem(&info, Some(size_ptr(rex_w, has_66, byte_op))));
            return Some(DecodedOp {
                offset, len, mnemonic: if spill { "spill" } else { "store" }, disasm, flow: ControlFlow::Fallthrough,
                latency: p.store_lat, uops: 1, alu_work: 0, load_work: 0, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                reads: mem_addr_reads(&info), writes: vec![], reads_flags: false, writes_flags: false,
                is_spill: spill, is_branch: false, is_load: false, is_store: true,
            });
        }
    }

    // LEA r, [m] (8D /r)
    if op == 0x8d {
        let info = parse_modrm(rest, rex_r, rex_x, rex_b)?;
        if info.is_reg { return None; }
        let len = pos + 1 + info.modrm_len;
        let complex = info.scale > 0 || (info.index.is_some() && info.has_disp);
        let lat = if complex { p.lea_complex_lat } else { p.lea_simple_lat };
        let dst = reg_sized(info.reg_field, rex_w, has_66, false, has_rex);
        let disasm = format!("lea {dst}, {}", fmt_mem(&info, None));
        return Some(make_alu(offset, len, "lea", disasm, lat, mem_addr_reads(&info), vec![info.reg_field], false, false));
    }

    // MOV r/m, r (89 /r, 88 /r) and MOV r, r/m (8B /r, 8A /r)
    if matches!(op, 0x88 | 0x89 | 0x8a | 0x8b) {
        let info = parse_modrm(rest, rex_r, rex_x, rex_b)?;
        let len = pos + 1 + info.modrm_len;
        let byte_op = matches!(op, 0x88 | 0x8a);
        let dst_is_reg = matches!(op, 0x8a | 0x8b);
        if info.is_reg {
            let (dst, src) = if dst_is_reg { (info.reg_field, info.rm_reg) } else { (info.rm_reg, info.reg_field) };
            let disasm = format!("mov {}, {}",
                reg_sized(dst, rex_w, has_66, byte_op, has_rex),
                reg_sized(src, rex_w, has_66, byte_op, has_rex));
            let self32 = dst == src && !rex_w && matches!(op, 0x89 | 0x8b);
            if p.mov_elim && !self32 && matches!(op, 0x89 | 0x8b) {
                return Some(DecodedOp {
                    offset, len, mnemonic: "mov", disasm, flow: ControlFlow::Fallthrough,
                    latency: 0, uops: 1, alu_work: 0, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                    reads: vec![src], writes: vec![dst], reads_flags: false, writes_flags: false,
                    is_spill: false, is_branch: false, is_load: false, is_store: false,
                });
            }
            return Some(make_alu(offset, len, "mov", disasm, p.alu_lat, vec![src], vec![dst], false, false));
        } else if dst_is_reg {
            let spill = is_rsp_slot(&info);
            let dst = reg_sized(info.reg_field, rex_w, has_66, byte_op, has_rex);
            let disasm = format!("mov {dst}, {}", fmt_mem(&info, None));
            return Some(DecodedOp {
                offset, len, mnemonic: if spill { "reload" } else { "load" }, disasm, flow: ControlFlow::Fallthrough,
                latency: if spill { p.stlf_fast_lat } else { p.load_l1_lat },
                uops: 1, alu_work: 0, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads: mem_addr_reads(&info), writes: vec![info.reg_field], reads_flags: false, writes_flags: false,
                is_spill: spill, is_branch: false, is_load: true, is_store: false,
            });
        } else {
            let spill = is_rsp_slot(&info);
            let mut reads = mem_addr_reads(&info);
            reads.push(info.reg_field);
            let src = reg_sized(info.reg_field, rex_w, has_66, byte_op, has_rex);
            let disasm = format!("mov {}, {src}", fmt_mem(&info, None));
            return Some(DecodedOp {
                offset, len, mnemonic: if spill { "spill" } else { "store" }, disasm, flow: ControlFlow::Fallthrough,
                latency: p.store_lat, uops: 1, alu_work: 0, load_work: 0, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                reads, writes: vec![], reads_flags: false, writes_flags: false,
                is_spill: spill, is_branch: false, is_load: false, is_store: true,
            });
        }
    }

    // MOVSXD r64, r/m32 (63 /r)
    if op == 0x63 {
        let info = parse_modrm(rest, rex_r, rex_x, rex_b)?;
        let len = pos + 1 + info.modrm_len;
        let dst = reg_sized(info.reg_field, rex_w, has_66, false, has_rex);
        if info.is_reg {
            let disasm = format!("movsxd {dst}, {}", reg32(info.rm_reg));
            return Some(make_alu(offset, len, "movsxd", disasm, p.alu_lat, vec![info.rm_reg], vec![info.reg_field], false, false));
        }
        let disasm = format!("movsxd {dst}, {}", fmt_mem(&info, Some("dword ptr")));
        return Some(DecodedOp {
            offset, len, mnemonic: "movsxd", disasm, flow: ControlFlow::Fallthrough,
            latency: p.load_l1_lat, uops: 1, alu_work: 0, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
            reads: mem_addr_reads(&info), writes: vec![info.reg_field], reads_flags: false, writes_flags: false,
            is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: false,
        });
    }

    // ALU reg/mem ops: ADD(00..03), OR(08..0B), ADC(10..13), SBB(18..1B), AND(20..23), SUB(28..2B), XOR(30..33), CMP(38..3B), TEST(84..85)
    let alu_class = match op {
        0x00 | 0x01 | 0x02 | 0x03 => Some(("add", false, false, false, (op & 2) != 0, (op & 1) == 0)),
        0x08 | 0x09 | 0x0a | 0x0b => Some(("or", false, false, false, (op & 2) != 0, (op & 1) == 0)),
        0x10 | 0x11 | 0x12 | 0x13 => Some(("adc", false, false, true, (op & 2) != 0, (op & 1) == 0)),
        0x18 | 0x19 | 0x1a | 0x1b => Some(("sbb", false, false, true, (op & 2) != 0, (op & 1) == 0)),
        0x20 | 0x21 | 0x22 | 0x23 => Some(("and", false, false, false, (op & 2) != 0, (op & 1) == 0)),
        0x28 | 0x29 | 0x2a | 0x2b => Some(("sub", false, true, false, (op & 2) != 0, (op & 1) == 0)),
        0x30 | 0x31 | 0x32 | 0x33 => Some(("xor", false, true, false, (op & 2) != 0, (op & 1) == 0)),
        0x38 | 0x39 | 0x3a | 0x3b => Some(("cmp", true, false, false, (op & 2) != 0, (op & 1) == 0)),
        0x84 | 0x85 => Some(("test", true, false, false, false, (op & 1) == 0)),
        _ => None,
    };
    if let Some((mnem, flags_only, zero_capable, reads_flags, dst_is_reg, byte_op)) = alu_class {
        let info = parse_modrm(rest, rex_r, rex_x, rex_b)?;
        let len = pos + 1 + info.modrm_len;
        if info.is_reg {
            let (dst, src) = if dst_is_reg { (info.reg_field, info.rm_reg) } else { (info.rm_reg, info.reg_field) };
            let disasm = format!("{mnem} {}, {}",
                reg_sized(dst, rex_w, has_66, byte_op, has_rex),
                reg_sized(src, rex_w, has_66, byte_op, has_rex));
            if zero_capable && dst == src {
                return Some(DecodedOp {
                    offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                    latency: 0, uops: 1, alu_work: 0, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                    reads: vec![], writes: vec![dst], reads_flags: false, writes_flags: true,
                    is_spill: false, is_branch: false, is_load: false, is_store: false,
                });
            }
            let writes = if flags_only { vec![] } else { vec![dst] };
            return Some(make_alu(offset, len, mnem, disasm, p.alu_lat, vec![dst, src], writes, reads_flags, true));
        } else if dst_is_reg || flags_only {
            let mut reads = mem_addr_reads(&info);
            reads.push(info.reg_field);
            let writes = if flags_only { vec![] } else { vec![info.reg_field] };
            let rname = reg_sized(info.reg_field, rex_w, has_66, byte_op, has_rex);
            let mem = fmt_mem(&info, None);
            let disasm = if dst_is_reg {
                format!("{mnem} {rname}, {mem}")
            } else {
                format!("{mnem} {mem}, {rname}")
            };
            return Some(DecodedOp {
                offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                latency: p.load_l1_lat + p.alu_lat, uops: 2, alu_work: 1, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads, writes, reads_flags, writes_flags: true,
                is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: false,
            });
        } else {
            let mut reads = mem_addr_reads(&info);
            reads.push(info.reg_field);
            let rname = reg_sized(info.reg_field, rex_w, has_66, byte_op, has_rex);
            let disasm = format!("{mnem} {}, {rname}", fmt_mem(&info, None));
            return Some(DecodedOp {
                offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                latency: p.load_l1_lat + p.alu_lat + p.store_lat, uops: 3, alu_work: 1, load_work: 1, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                reads, writes: vec![], reads_flags, writes_flags: true,
                is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: true,
            });
        }
    }

    // Immediate ALU accumulator forms: 05/0D/15/1D/25/2D/35/3D/A9 id, 14/1C/3C/A8 ib
    if matches!(op, 0x05 | 0x0d | 0x14 | 0x15 | 0x1c | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 | 0x3c | 0xa8) {
        let byte_op = matches!(op, 0x14 | 0x1c | 0x3c | 0xa8);
        let imm_len = if byte_op { 1 } else if has_66 { 2 } else { 4 };
        let imm = if byte_op {
            fmt_imm_u64(read_imm_u64(rest, imm_len)?)
        } else if rex_w {
            fmt_imm_i64(read_imm_i64(rest, imm_len)?)
        } else {
            fmt_imm_u64(read_imm_u64(rest, imm_len)?)
        };
        let (mnem, flags_only, reads_flags) = match op {
            0x05 => ("add", false, false), 0x0d => ("or", false, false),
            0x14 | 0x15 => ("adc", false, true), 0x1c | 0x1d => ("sbb", false, true),
            0x25 => ("and", false, false), 0x2d => ("sub", false, false), 0x35 => ("xor", false, false),
            0x3d | 0x3c => ("cmp", true, false), _ => ("test", true, false),
        };
        let rname = reg_sized(RAX, rex_w, has_66, byte_op, has_rex);
        let disasm = format!("{mnem} {rname}, {imm}");
        let writes = if flags_only { vec![] } else { vec![RAX] };
        return Some(make_alu(offset, pos + 1 + imm_len, mnem, disasm, p.alu_lat, vec![RAX], writes, reads_flags, true));
    }

    // Immediate ALU ModRM forms: 80 /d ib, 81 /d id, 83 /d ib
    if matches!(op, 0x80 | 0x81 | 0x83) {
        let info = parse_modrm(rest, 0, rex_x, rex_b)?;
        let byte_op = op == 0x80;
        let imm_len = if op == 0x81 { if has_66 { 2 } else { 4 } } else { 1 };
        let len = pos + 1 + info.modrm_len + imm_len;
        if b.len() < len { return None; }
        let digit = info.reg_field & 7;
        let (mnem, flags_only, reads_flags) = match digit {
            0 => ("add", false, false), 1 => ("or", false, false),
            2 => ("adc", false, true), 3 => ("sbb", false, true),
            4 => ("and", false, false), 5 => ("sub", false, false),
            6 => ("xor", false, false), 7 => ("cmp", true, false),
            _ => ("alu", false, false),
        };
        let imm_slice = &rest[info.modrm_len..];
        let imm = if op == 0x83 || (op == 0x81 && rex_w) {
            fmt_imm_i64(read_imm_i64(imm_slice, imm_len)?)
        } else {
            fmt_imm_u64(read_imm_u64(imm_slice, imm_len)?)
        };
        if info.is_reg {
            let writes = if flags_only { vec![] } else { vec![info.rm_reg] };
            let rname = reg_sized(info.rm_reg, rex_w, has_66, byte_op, has_rex);
            let disasm = format!("{mnem} {rname}, {imm}");
            return Some(make_alu(offset, len, mnem, disasm, p.alu_lat, vec![info.rm_reg], writes, reads_flags, true));
        } else if flags_only {
            let disasm = format!("{mnem} {}, {imm}", fmt_mem(&info, Some(size_ptr(rex_w, has_66, byte_op))));
            return Some(DecodedOp {
                offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                latency: p.load_l1_lat + p.alu_lat, uops: 2, alu_work: 1, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads: mem_addr_reads(&info), writes: vec![], reads_flags, writes_flags: true,
                is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: false,
            });
        } else {
            let disasm = format!("{mnem} {}, {imm}", fmt_mem(&info, Some(size_ptr(rex_w, has_66, byte_op))));
            return Some(DecodedOp {
                offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                latency: p.load_l1_lat + p.alu_lat + p.store_lat, uops: 3, alu_work: 1, load_work: 1, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                reads: mem_addr_reads(&info), writes: vec![], reads_flags, writes_flags: true,
                is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: true,
            });
        }
    }

    // Shifts & rotates: C1 /d ib, D1 /d, D3 /d
    if matches!(op, 0xc1 | 0xd1 | 0xd3) {
        let info = parse_modrm(rest, 0, rex_x, rex_b)?;
        let imm_len = if op == 0xc1 { 1 } else { 0 };
        let len = pos + 1 + info.modrm_len + imm_len;
        if b.len() < len { return None; }
        let by_cl = op == 0xd3;
        let lat = if by_cl { p.shift_cl_lat } else { p.shift_lat };
        let mnem = match info.reg_field & 7 {
            0 => "rol", 1 => "ror", 4 => "shl", 5 => "shr", 7 => "sar", _ => "shift",
        };
        if info.is_reg {
            let mut reads = vec![info.rm_reg];
            if by_cl { reads.push(RCX); }
            let rname = reg_sized(info.rm_reg, rex_w, has_66, false, has_rex);
            let amt = if op == 0xc1 {
                fmt_imm_u64(rest[info.modrm_len] as u64)
            } else if op == 0xd1 {
                "1".to_string()
            } else {
                "cl".to_string()
            };
            let disasm = format!("{mnem} {rname}, {amt}");
            return Some(make_alu(offset, len, mnem, disasm, lat, reads, vec![info.rm_reg], false, true));
        }
        return None;
    }

    // IMUL r, r/m, imm8 (6B) / imm32 (69)
    if matches!(op, 0x69 | 0x6b) {
        let info = parse_modrm(rest, rex_r, rex_x, rex_b)?;
        let imm_len = if op == 0x6b { 1 } else if has_66 { 2 } else { 4 };
        let len = pos + 1 + info.modrm_len + imm_len;
        if b.len() < len { return None; }
        let imm = fmt_imm_i64(read_imm_i64(&rest[info.modrm_len..], imm_len)?);
        let dst = reg_sized(info.reg_field, rex_w, has_66, false, has_rex);
        let src = if info.is_reg {
            reg_sized(info.rm_reg, rex_w, has_66, false, has_rex).to_string()
        } else {
            fmt_mem(&info, None)
        };
        let disasm = format!("imul {dst}, {src}, {imm}");
        let reads = if info.is_reg { vec![info.rm_reg] } else { mem_addr_reads(&info) };
        let is_ld = !info.is_reg;
        return Some(DecodedOp {
            offset, len, mnemonic: "imul", disasm, flow: ControlFlow::Fallthrough,
            latency: p.mul_lat + if is_ld { p.load_l1_lat } else { 0 },
            uops: if is_ld { 2 } else { 1 }, alu_work: 0, load_work: u64::from(is_ld), store_work: 0, branch_work: 0, mul_work: 1, div_work: 0,
            reads, writes: vec![info.reg_field], reads_flags: false, writes_flags: true,
            is_spill: is_ld && is_rsp_slot(&info), is_branch: false, is_load: is_ld, is_store: false,
        });
    }

    // Unary / mul / div / test imm group: F6 /d (8-bit), F7 /d (32/64-bit)
    if matches!(op, 0xf6 | 0xf7) {
        let info = parse_modrm(rest, 0, rex_x, rex_b)?;
        let byte_op = op == 0xf6;
        let digit = info.reg_field & 7;
        let imm_len = if digit == 0 || digit == 1 {
            if byte_op { 1 } else if has_66 { 2 } else { 4 }
        } else {
            0
        };
        let len = pos + 1 + info.modrm_len + imm_len;
        if b.len() < len { return None; }
        if !info.is_reg { return None; }
        let r = info.rm_reg;
        let rname = reg_sized(r, rex_w, has_66, byte_op, has_rex);
        return Some(match digit {
            0 | 1 => {
                let imm = fmt_imm_u64(read_imm_u64(&rest[info.modrm_len..], imm_len)?);
                make_alu(offset, len, "test", format!("test {rname}, {imm}"), p.alu_lat, vec![r], vec![], false, true)
            }
            2 => make_alu(offset, len, "not", format!("not {rname}"), p.alu_lat, vec![r], vec![r], false, false),
            3 => make_alu(offset, len, "neg", format!("neg {rname}"), p.alu_lat, vec![r], vec![r], false, true),
            4 | 5 => {
                let mnem = if digit == 4 { "mul" } else { "imul" };
                DecodedOp {
                    offset, len, mnemonic: mnem, disasm: format!("{mnem} {rname}"), flow: ControlFlow::Fallthrough,
                    latency: p.mul_lat, uops: 2, alu_work: 0, load_work: 0, store_work: 0, branch_work: 0, mul_work: 1, div_work: 0,
                    reads: vec![RAX, r], writes: vec![RAX, RDX], reads_flags: false, writes_flags: true,
                    is_spill: false, is_branch: false, is_load: false, is_store: false,
                }
            }
            6 | 7 => {
                let mnem = if digit == 6 { "div" } else { "idiv" };
                DecodedOp {
                    offset, len, mnemonic: mnem, disasm: format!("{mnem} {rname}"), flow: ControlFlow::Fallthrough,
                    latency: p.div_lat, uops: 2, alu_work: 0, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: p.div_lat,
                    reads: vec![RAX, RDX, r], writes: vec![RAX, RDX], reads_flags: false, writes_flags: true,
                    is_spill: false, is_branch: false, is_load: false, is_store: false,
                }
            }
            _ => return None,
        });
    }

    // Group 4/5: INC/DEC r/m (FE /0..1, FF /0..1) and PUSH r/m64 (FF /6)
    if matches!(op, 0xfe | 0xff) {
        let info = parse_modrm(rest, 0, rex_x, rex_b)?;
        let len = pos + 1 + info.modrm_len;
        if b.len() < len { return None; }
        let byte_op = op == 0xfe;
        let digit = info.reg_field & 7;
        match digit {
            0 | 1 => {
                let mnem = if digit == 0 { "inc" } else { "dec" };
                if info.is_reg {
                    let r = info.rm_reg;
                    let rname = reg_sized(r, rex_w, has_66, byte_op, has_rex);
                    return Some(make_alu(offset, len, mnem, format!("{mnem} {rname}"), p.alu_lat, vec![r], vec![r], false, true));
                }
                let disasm = format!("{mnem} {}", fmt_mem(&info, Some(size_ptr(rex_w, has_66, byte_op))));
                return Some(DecodedOp {
                    offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                    latency: p.load_l1_lat + p.alu_lat + p.store_lat, uops: 3, alu_work: 1, load_work: 1, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                    reads: mem_addr_reads(&info), writes: vec![], reads_flags: false, writes_flags: true,
                    is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: true,
                });
            }
            6 if op == 0xff => {
                if info.is_reg {
                    let r = info.rm_reg;
                    return Some(DecodedOp {
                        offset, len, mnemonic: "push", disasm: format!("push {}", reg64(r)), flow: ControlFlow::Fallthrough,
                        latency: p.store_lat, uops: 1, alu_work: 0, load_work: 0, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                        reads: vec![RSP, r], writes: vec![RSP], reads_flags: false, writes_flags: false,
                        is_spill: true, is_branch: false, is_load: false, is_store: true,
                    });
                }
                let ptr_sz = if has_66 { "word ptr" } else { "qword ptr" };
                let disasm = format!("push {}", fmt_mem(&info, Some(ptr_sz)));
                let mut reads = mem_addr_reads(&info);
                if !reads.contains(&RSP) {
                    reads.push(RSP);
                }
                return Some(DecodedOp {
                    offset, len, mnemonic: "push", disasm, flow: ControlFlow::Fallthrough,
                    latency: p.load_l1_lat + p.store_lat, uops: 2, alu_work: 0, load_work: 1, store_work: 1, branch_work: 0, mul_work: 0, div_work: 0,
                    reads, writes: vec![RSP], reads_flags: false, writes_flags: false,
                    is_spill: true, is_branch: false, is_load: true, is_store: true,
                });
            }
            _ => return None,
        }
    }

    // Two-byte opcode space: 0F ...
    if op == 0x0f {
        let op2 = *rest.first()?;
        let rest2 = &rest[1..];
        // SYSCALL (0F 05)
        if op2 == 0x05 {
            return Some(DecodedOp {
                offset, len: pos + 2, mnemonic: "syscall", disasm: "syscall".into(), flow: ControlFlow::Fallthrough,
                latency: 20, uops: 4, alu_work: 0, load_work: 0, store_work: 0, branch_work: 1, mul_work: 0, div_work: 0,
                reads: vec![0, 7, 6, 2, 10, 8, 9], writes: vec![0, 1, 11], reads_flags: false, writes_flags: true,
                is_spill: false, is_branch: false, is_load: false, is_store: false,
            });
        }
        // Software prefetch (0F 18 /0..3) and hint NOP (0F 18 /4..7 or mod=3)
        if op2 == 0x18 {
            let info = parse_modrm(rest2, 0, rex_x, rex_b)?;
            let len = pos + 2 + info.modrm_len;
            let digit = info.reg_field & 7;
            if info.is_reg || digit > 3 {
                return Some(make_nop(offset, len, "nop"));
            }
            let mnem = match digit {
                0 => "prefetchnta",
                1 => "prefetcht0",
                2 => "prefetcht1",
                _ => "prefetcht2",
            };
            let disasm = format!("{mnem} {}", fmt_mem(&info, None));
            return Some(DecodedOp {
                offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                latency: 1, uops: 1, alu_work: 0, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads: mem_addr_reads(&info), writes: vec![], reads_flags: false, writes_flags: false,
                is_spill: false, is_branch: false, is_load: false, is_store: false,
            });
        }
        // Multi-byte NOP (0F 1F /0)
        if op2 == 0x1f {
            let info = parse_modrm(rest2, rex_r, rex_x, rex_b)?;
            return Some(make_nop(offset, pos + 2 + info.modrm_len, "nop"));
        }
        // Near Jcc (0F 80..8F id)
        if (0x80..=0x8f).contains(&op2) && !has_rex {
            let disp = sign_ext_i32(rest2)?;
            let len = pos + 2 + 4;
            let cc = cond_code(op2 & 0xf);
            return Some(DecodedOp {
                offset, len, mnemonic: "jcc", disasm: format!("j{cc} {}", fmt_rel(disp)),
                flow: ControlFlow::Jcc(rel_target(offset, len, disp)),
                latency: 1, uops: 1, alu_work: 0, load_work: 0, store_work: 0, branch_work: 1, mul_work: 0, div_work: 0,
                reads: vec![], writes: vec![], reads_flags: true, writes_flags: false,
                is_spill: false, is_branch: true, is_load: false, is_store: false,
            });
        }
        // CMOVcc (0F 40..4F /r)
        if (0x40..=0x4f).contains(&op2) {
            let info = parse_modrm(rest2, rex_r, rex_x, rex_b)?;
            let len = pos + 2 + info.modrm_len;
            let cc = cond_code(op2 & 0xf);
            let dst = reg_sized(info.reg_field, rex_w, has_66, false, has_rex);
            if info.is_reg {
                let src = reg_sized(info.rm_reg, rex_w, has_66, false, has_rex);
                return Some(DecodedOp {
                    offset, len, mnemonic: "cmov", disasm: format!("cmov{cc} {dst}, {src}"), flow: ControlFlow::Fallthrough,
                    latency: p.cmov_lat, uops: p.cmov_uops, alu_work: p.cmov_uops, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                    reads: vec![info.reg_field, info.rm_reg], writes: vec![info.reg_field], reads_flags: true, writes_flags: false,
                    is_spill: false, is_branch: false, is_load: false, is_store: false,
                });
            }
            let mut reads = mem_addr_reads(&info);
            reads.push(info.reg_field);
            return Some(DecodedOp {
                offset, len, mnemonic: "cmov", disasm: format!("cmov{cc} {dst}, {}", fmt_mem(&info, None)), flow: ControlFlow::Fallthrough,
                latency: p.load_l1_lat + p.cmov_lat, uops: p.cmov_uops + 1, alu_work: p.cmov_uops, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads, writes: vec![info.reg_field], reads_flags: true, writes_flags: false,
                is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: false,
            });
        }
        // SETcc (0F 90..9F /0)
        if (0x90..=0x9f).contains(&op2) {
            let info = parse_modrm(rest2, 0, rex_x, rex_b)?;
            let len = pos + 2 + info.modrm_len;
            let cc = cond_code(op2 & 0xf);
            if info.is_reg {
                let dst = reg8(info.rm_reg, has_rex);
                return Some(DecodedOp {
                    offset, len, mnemonic: "setcc", disasm: format!("set{cc} {dst}"), flow: ControlFlow::Fallthrough,
                    latency: p.setcc_lat, uops: p.setcc_uops, alu_work: p.setcc_uops, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                    reads: vec![info.rm_reg], writes: vec![info.rm_reg], reads_flags: true, writes_flags: false,
                    is_spill: false, is_branch: false, is_load: false, is_store: false,
                });
            }
            return None;
        }
        // IMUL r, r/m (0F AF /r)
        if op2 == 0xaf {
            let info = parse_modrm(rest2, rex_r, rex_x, rex_b)?;
            let len = pos + 2 + info.modrm_len;
            let mut reads = if info.is_reg { vec![info.rm_reg] } else { mem_addr_reads(&info) };
            reads.push(info.reg_field);
            let is_ld = !info.is_reg;
            let dst = reg_sized(info.reg_field, rex_w, has_66, false, has_rex);
            let src = if info.is_reg {
                reg_sized(info.rm_reg, rex_w, has_66, false, has_rex).to_string()
            } else {
                fmt_mem(&info, None)
            };
            return Some(DecodedOp {
                offset, len, mnemonic: "imul", disasm: format!("imul {dst}, {src}"), flow: ControlFlow::Fallthrough,
                latency: p.mul_lat + if is_ld { p.load_l1_lat } else { 0 },
                uops: if is_ld { 2 } else { 1 }, alu_work: 0, load_work: u64::from(is_ld), store_work: 0, branch_work: 0, mul_work: 1, div_work: 0,
                reads, writes: vec![info.reg_field], reads_flags: false, writes_flags: true,
                is_spill: is_ld && is_rsp_slot(&info), is_branch: false, is_load: is_ld, is_store: false,
            });
        }
        // MOVZX / MOVSX (0F B6, B7, BE, BF /r)
        if matches!(op2, 0xb6 | 0xb7 | 0xbe | 0xbf) {
            let info = parse_modrm(rest2, rex_r, rex_x, rex_b)?;
            let len = pos + 2 + info.modrm_len;
            let mnem = if matches!(op2, 0xb6 | 0xb7) { "movzx" } else { "movsx" };
            let src_byte = matches!(op2, 0xb6 | 0xbe);
            let dst = reg_sized(info.reg_field, rex_w, has_66, false, has_rex);
            if info.is_reg {
                let src = if src_byte { reg8(info.rm_reg, has_rex) } else { reg16(info.rm_reg) };
                return Some(make_alu(offset, len, mnem, format!("{mnem} {dst}, {src}"), p.alu_lat, vec![info.rm_reg], vec![info.reg_field], false, false));
            }
            let src_ptr = if src_byte { "byte ptr" } else { "word ptr" };
            let disasm = format!("{mnem} {dst}, {}", fmt_mem(&info, Some(src_ptr)));
            return Some(DecodedOp {
                offset, len, mnemonic: mnem, disasm, flow: ControlFlow::Fallthrough,
                latency: p.load_l1_lat, uops: 1, alu_work: 0, load_work: 1, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads: mem_addr_reads(&info), writes: vec![info.reg_field], reads_flags: false, writes_flags: false,
                is_spill: is_rsp_slot(&info), is_branch: false, is_load: true, is_store: false,
            });
        }
        // BSWAP (0F C8..CF)
        if (0xc8..=0xcf).contains(&op2) {
            let dst = (op2 - 0xc8) | (rex_b << 3);
            let rname = reg_sized(dst, rex_w, false, false, has_rex);
            return Some(DecodedOp {
                offset, len: pos + 2, mnemonic: "bswap", disasm: format!("bswap {rname}"), flow: ControlFlow::Fallthrough,
                latency: p.bswap_lat, uops: p.bswap_uops, alu_work: p.bswap_uops, load_work: 0, store_work: 0, branch_work: 0, mul_work: 0, div_work: 0,
                reads: vec![dst], writes: vec![dst], reads_flags: false, writes_flags: false,
                is_spill: false, is_branch: false, is_load: false, is_store: false,
            });
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Core simulation (exact mirror of `x86_64_cost.hthr`)

#[derive(Clone, Debug, Default)]
pub(crate) struct CoreStats {
    pub(crate) instr_count: u64,
    pub(crate) uop_count: u64,
    pub(crate) code_bytes: u64,
    pub(crate) alu_work: u64,
    pub(crate) load_work: u64,
    pub(crate) store_work: u64,
    pub(crate) branch_work: u64,
    pub(crate) mul_work: u64,
    pub(crate) div_work: u64,
    pub(crate) spills: u64,
    pub(crate) branches: u64,
    pub(crate) mem_loads: u64,
    pub(crate) mem_stores: u64,
    pub(crate) critical_path: u64,
    pub(crate) throughput_x100: u64,
    pub(crate) predicted_x100: u64,
    pub(crate) expected_x100: u64,
    pub(crate) bottleneck: &'static str,
}

pub(crate) fn ceil_div(a: u64, b: u64) -> u64 {
    if b == 0 { 0 } else { (a + b - 1) / b }
}

fn eval_ops(p: &CoreProfile, ops: &[&DecodedOp], misp_rate_pct: u64) -> CoreStats {
    let mut ready = [0u64; 16];
    let mut flags_ready = 0u64;
    let mut st = CoreStats::default();

    for op in ops {
        let mut in_ready = 0u64;
        for &r in &op.reads {
            if (r as usize) < 16 {
                in_ready = in_ready.max(ready[r as usize]);
            }
        }
        if op.reads_flags {
            in_ready = in_ready.max(flags_ready);
        }
        let out_ready = in_ready + op.latency;
        for &w in &op.writes {
            if (w as usize) < 16 {
                ready[w as usize] = out_ready;
            }
        }
        if op.writes_flags {
            flags_ready = out_ready;
        }
        st.instr_count += 1;
        st.uop_count += op.uops;
        st.code_bytes += op.len as u64;
        st.alu_work += op.alu_work;
        st.load_work += op.load_work;
        st.store_work += op.store_work;
        st.branch_work += op.branch_work;
        st.mul_work += op.mul_work;
        st.div_work += op.div_work;
        if op.is_spill { st.spills += 1; }
        if op.is_branch { st.branches += 1; }
        if op.is_load { st.mem_loads += 1; }
        if op.is_store { st.mem_stores += 1; }
        st.critical_path = st.critical_path.max(out_ready);
    }

    let t_issue = ceil_div(st.uop_count * 100, p.issue_width);
    let t_alu = ceil_div(st.alu_work * 100, p.alu_pipes);
    let t_load = ceil_div(st.load_work * 100, p.agu_load_pipes);
    let t_store = ceil_div(st.store_work * 100, p.store_pipes);
    let t_branch = ceil_div(st.branch_work * 100, p.branch_pipes);
    let t_mul = ceil_div(st.mul_work * 100, p.mul_pipes);
    let t_div = st.div_work * 100;

    st.throughput_x100 = t_issue
        .max(t_alu)
        .max(t_load)
        .max(t_store)
        .max(t_branch)
        .max(t_mul)
        .max(t_div);
    let lat_x100 = st.critical_path * 100;
    st.predicted_x100 = lat_x100.max(st.throughput_x100);
    st.expected_x100 = st.predicted_x100 + st.branches * misp_rate_pct * p.branch_mispredict_cost;

    st.bottleneck = if st.throughput_x100 <= lat_x100 {
        "latency"
    } else if st.throughput_x100 <= t_div {
        "div"
    } else if st.throughput_x100 <= t_mul {
        "mul-port"
    } else if st.throughput_x100 <= t_load {
        "load-port"
    } else if st.throughput_x100 <= t_store {
        "store-port"
    } else if st.throughput_x100 <= t_branch {
        "branch-port"
    } else if st.throughput_x100 <= t_alu {
        "alu-port"
    } else {
        "issue-width"
    };
    st
}

// ---------------------------------------------------------------------------
// Basic-block splitting & natural-loop detection

#[derive(Clone, Debug)]
pub(crate) struct BasicBlock {
    pub(crate) id: usize,
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) op_indices: Vec<usize>,
    pub(crate) stats: CoreStats,
}

#[derive(Clone, Debug)]
pub(crate) struct LoopReport {
    pub(crate) header_offset: usize,
    pub(crate) latch_offset: usize,
    pub(crate) block_ids: Vec<usize>,
    pub(crate) stats: CoreStats,
    pub(crate) inner_cond_branches: u64,
    pub(crate) exp_0_x100: u64,
    pub(crate) exp_25_x100: u64,
    pub(crate) exp_50_x100: u64,
}

#[derive(Clone, Debug)]
pub(crate) struct SymbolReport {
    pub(crate) object: String,
    pub(crate) symbol: String,
    pub(crate) total_bytes: usize,
    pub(crate) decoded_bytes: usize,
    pub(crate) gray_offset: Option<usize>,
    pub(crate) gray_hint: Option<&'static str>,
    pub(crate) total: CoreStats,
    pub(crate) blocks: Vec<BasicBlock>,
    pub(crate) loops: Vec<LoopReport>,
    pub(crate) ops: Vec<DecodedOp>,
    pub(crate) raw_bytes: Vec<u8>,
}

pub(crate) fn analyze_bytes(object: &str, symbol: &str, bytes: &[u8], p: &CoreProfile, misp_rate_pct: u64) -> SymbolReport {
    let mut ops = Vec::new();
    let mut at = 0usize;
    let mut gray_offset = None;
    let mut gray_hint = None;
    while at < bytes.len() {
        match decode_op(bytes, at, p) {
            Some(op) => {
                at += op.len;
                ops.push(op);
            }
            None => {
                gray_offset = Some(at);
                gray_hint = lift_obj::guess_mnemonic(&bytes[at..]);
                break;
            }
        }
    }

    // Identify basic-block leader offsets.
    let mut leaders = BTreeSet::new();
    if let Some(first) = ops.first() {
        leaders.insert(first.offset);
    }
    let op_offsets: BTreeSet<usize> = ops.iter().map(|o| o.offset).collect();
    for (i, op) in ops.iter().enumerate() {
        match op.flow {
            ControlFlow::Jcc(t) | ControlFlow::Jmp(t) => {
                if op_offsets.contains(&t) {
                    leaders.insert(t);
                }
                if let Some(next) = ops.get(i + 1) {
                    leaders.insert(next.offset);
                }
            }
            ControlFlow::Call(t) => {
                if op_offsets.contains(&t) {
                    leaders.insert(t);
                }
            }
            ControlFlow::Ret => {
                if let Some(next) = ops.get(i + 1) {
                    leaders.insert(next.offset);
                }
            }
            ControlFlow::Fallthrough => {}
        }
    }

    // Group ops into basic blocks.
    let mut blocks = Vec::new();
    let mut cur_indices: Vec<usize> = Vec::new();
    let mut cur_start = 0usize;
    for (i, op) in ops.iter().enumerate() {
        if !cur_indices.is_empty() && leaders.contains(&op.offset) {
            let refs: Vec<&DecodedOp> = cur_indices.iter().map(|&idx| &ops[idx]).collect();
            let end = ops[*cur_indices.last().unwrap()].offset + ops[*cur_indices.last().unwrap()].len;
            let stats = eval_ops(p, &refs, misp_rate_pct);
            blocks.push(BasicBlock { id: blocks.len(), start: cur_start, end, op_indices: cur_indices, stats });
            cur_indices = Vec::new();
        }
        if cur_indices.is_empty() {
            cur_start = op.offset;
        }
        cur_indices.push(i);
    }
    if !cur_indices.is_empty() {
        let refs: Vec<&DecodedOp> = cur_indices.iter().map(|&idx| &ops[idx]).collect();
        let end = ops[*cur_indices.last().unwrap()].offset + ops[*cur_indices.last().unwrap()].len;
        let stats = eval_ops(p, &refs, misp_rate_pct);
        blocks.push(BasicBlock { id: blocks.len(), start: cur_start, end, op_indices: cur_indices, stats });
    }

    // Detect natural back-edges (target <= op.offset) and summarize each loop body.
    let mut loop_spans: BTreeMap<(usize, usize), ()> = BTreeMap::new();
    for op in &ops {
        match op.flow {
            ControlFlow::Jcc(t) | ControlFlow::Jmp(t) if t <= op.offset && op_offsets.contains(&t) => {
                loop_spans.insert((t, op.offset), ());
            }
            _ => {}
        }
    }
    let mut loops = Vec::new();
    for ((header, latch), ()) in loop_spans {
        let mut loop_ops: Vec<&DecodedOp> = Vec::new();
        let mut block_ids = Vec::new();
        for bb in &blocks {
            if bb.start >= header && bb.start <= latch {
                block_ids.push(bb.id);
                for &idx in &bb.op_indices {
                    loop_ops.push(&ops[idx]);
                }
            }
        }
        let stats = eval_ops(p, &loop_ops, misp_rate_pct);
        // Inner conditional branches = conditional branches strictly before the loop latch
        // (or total conditional branches minus 1 if the latch itself is a Jcc).
        let latch_is_jcc = loop_ops.last().is_some_and(|o| matches!(o.flow, ControlFlow::Jcc(_)));
        let inner_cond_branches = if latch_is_jcc {
            stats.branches.saturating_sub(1)
        } else {
            stats.branches
        };
        let exp_0_x100 = stats.predicted_x100;
        let exp_25_x100 = stats.predicted_x100 + inner_cond_branches * 25 * p.branch_mispredict_cost;
        let exp_50_x100 = stats.predicted_x100 + inner_cond_branches * 50 * p.branch_mispredict_cost;
        loops.push(LoopReport {
            header_offset: header,
            latch_offset: latch,
            block_ids,
            stats,
            inner_cond_branches,
            exp_0_x100,
            exp_25_x100,
            exp_50_x100,
        });
    }

    let all_refs: Vec<&DecodedOp> = ops.iter().collect();
    let total = eval_ops(p, &all_refs, misp_rate_pct);

    SymbolReport {
        object: object.to_string(),
        symbol: symbol.to_string(),
        total_bytes: bytes.len(),
        decoded_bytes: at,
        gray_offset,
        gray_hint,
        total,
        blocks,
        loops,
        ops,
        raw_bytes: bytes.to_vec(),
    }
}

pub(crate) fn analyze_symbol(object: &str, symbol: &str, sym: &Symbol, p: &CoreProfile, misp_rate_pct: u64) -> SymbolReport {
    analyze_bytes(object, symbol, &sym.bytes, p, misp_rate_pct)
}

// ---------------------------------------------------------------------------
// Output rendering (human table, comparison diff, JSON)

fn fmt_x100(v: u64) -> String {
    format!("{}.{:02}", v / 100, v % 100)
}

fn render_human_report(r: &SymbolReport, p: &CoreProfile, misp_rate: u64, show_blocks: bool, use_color: bool) -> String {
    let mut out = String::new();
    let coverage = if r.gray_offset.is_none() {
        color::bold_green(&format!("full ({} B)", r.total_bytes), use_color)
    } else {
        color::bold_yellow(
            &format!(
                "partial ({}/{} B; first unmodelled at {:#x}{})",
                r.decoded_bytes,
                r.total_bytes,
                r.gray_offset.unwrap(),
                r.gray_hint.map(|h| format!(": {h}")).unwrap_or_default()
            ),
            use_color,
        )
    };
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold(&format!("perf-obj: {}::{}", r.object, r.symbol), use_color),
        color::dim(&format!("[profile={}, misp={}%]", p.name, misp_rate), use_color),
    );
    let _ = writeln!(out, "  {}{coverage}", color::dim("coverage:     ", use_color));
    let spills_s = if r.total.spills > 0 {
        color::yellow(&format!("{} spills", r.total.spills), use_color)
    } else {
        format!("{} spills", r.total.spills)
    };
    let jcc_s = if r.total.branches > 0 {
        color::yellow(&format!("{} jcc", r.total.branches), use_color)
    } else {
        format!("{} jcc", r.total.branches)
    };
    let _ = writeln!(
        out,
        "  {}{} insns, {} uops, {} B ({} fetch windows), {} loads, {} stores, {spills_s}, {jcc_s}",
        color::dim("static total: ", use_color),
        r.total.instr_count,
        r.total.uop_count,
        r.total.code_bytes,
        ceil_div(r.total.code_bytes, p.fetch_window_bytes),
        r.total.mem_loads,
        r.total.mem_stores,
    );
    let exp_s = if r.total.expected_x100 > r.total.predicted_x100 {
        color::bold_yellow(&format!("{} cyc", fmt_x100(r.total.expected_x100)), use_color)
    } else {
        color::bold(&format!("{} cyc", fmt_x100(r.total.expected_x100)), use_color)
    };
    let _ = writeln!(
        out,
        "  {}critical_path={} cyc, throughput={} cyc, predicted={} cyc ({}), expected@{}%misp={exp_s}",
        color::dim("straight-line core: ", use_color),
        color::bold(&r.total.critical_path.to_string(), use_color),
        fmt_x100(r.total.throughput_x100),
        color::bold(&fmt_x100(r.total.predicted_x100), use_color),
        color::cyan(r.total.bottleneck, use_color),
        misp_rate,
    );

    if !r.loops.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "  {}", color::bold(&format!("detected loops ({}):", r.loops.len()), use_color));
        for (i, lp) in r.loops.iter().enumerate() {
            let inner_s = if lp.inner_cond_branches > 0 {
                color::bold_red(&format!("({} inner)", lp.inner_cond_branches), use_color)
            } else {
                color::dim("(0 inner)", use_color)
            };
            let _ = writeln!(
                out,
                "    {} {}: {} insns, {} uops, {} B, {} loads, {} stores, {} spills, {} jcc {inner_s}",
                color::bold_cyan(&format!("loop #{i}"), use_color),
                color::dim(&format!("[{:#x}..={:#x}] (BBs {:?})", lp.header_offset, lp.latch_offset, lp.block_ids), use_color),
                lp.stats.instr_count,
                lp.stats.uop_count,
                lp.stats.code_bytes,
                lp.stats.mem_loads,
                lp.stats.mem_stores,
                lp.stats.spills,
                lp.stats.branches,
            );
            let exp0 = fmt_x100(lp.exp_0_x100);
            let exp25 = if lp.inner_cond_branches > 0 {
                color::yellow(&fmt_x100(lp.exp_25_x100), use_color)
            } else {
                fmt_x100(lp.exp_25_x100)
            };
            let exp50 = if lp.inner_cond_branches > 0 {
                color::bold_red(&fmt_x100(lp.exp_50_x100), use_color)
            } else {
                fmt_x100(lp.exp_50_x100)
            };
            let _ = writeln!(
                out,
                "      {}crit={} cyc, thr={} cyc, base={} cyc ({}), inner-misp 0%/25%/50% = {} / {} / {} cyc",
                color::dim("per-iter: ", use_color),
                lp.stats.critical_path,
                fmt_x100(lp.stats.throughput_x100),
                color::bold(&fmt_x100(lp.stats.predicted_x100), use_color),
                color::cyan(lp.stats.bottleneck, use_color),
                exp0,
                exp25,
                exp50,
            );
            if lp.inner_cond_branches > 0 {
                let _ = writeln!(
                    out,
                    "      {} {} inner-loop conditional branch(es); unpredictable keys add +{} cyc/iter @50% misp under {}",
                    color::bold_blue("= note:", use_color),
                    lp.inner_cond_branches,
                    fmt_x100(lp.inner_cond_branches * 50 * p.branch_mispredict_cost),
                    p.name,
                );
            }
        }
    }

    if show_blocks {
        let mut loop_bbs = BTreeSet::new();
        for lp in &r.loops {
            for &id in &lp.block_ids {
                loop_bbs.insert(id);
            }
        }
        let _ = writeln!(out);
        let _ = writeln!(out, "  {}", color::bold(&format!("basic blocks ({}):", r.blocks.len()), use_color));
        let _ = writeln!(
            out,
            "    {}",
            color::bold(
                &format!(
                    "{:<6} {:<15} {:>5}  {:>4}  {:>5}  {:>4}  {:>6}  {:>7}  {:<11}  {}",
                    "block", "range", "insns", "uops", "bytes", "crit", "thr", "pred", "bound", "ops"
                ),
                use_color,
            ),
        );
        let _ = writeln!(out, "    {}", color::rule(90, use_color));
        for bb in &r.blocks {
            let mnems: Vec<&str> = bb.op_indices.iter().map(|&idx| r.ops[idx].mnemonic).collect();
            let bb_raw = format!("{:<6}", format!("BB{}", bb.id));
            let bb_s = if loop_bbs.contains(&bb.id) {
                color::bold_yellow(&bb_raw, use_color)
            } else {
                color::cyan(&bb_raw, use_color)
            };
            let range_s = color::dim(&format!("{:<15}", format!("[{:#x}..{:#x})", bb.start, bb.end)), use_color);
            let pred_s = color::bold(&format!("{:>7}", fmt_x100(bb.stats.predicted_x100)), use_color);
            let bound_s = color::cyan(&format!("{:<11}", bb.stats.bottleneck), use_color);
            let _ = writeln!(
                out,
                "    {} {} {:>5}  {:>4}  {:>5}  {:>4}  {:>6}  {}  {}  {}",
                bb_s,
                range_s,
                bb.stats.instr_count,
                bb.stats.uop_count,
                bb.stats.code_bytes,
                bb.stats.critical_path,
                fmt_x100(bb.stats.throughput_x100),
                pred_s,
                bound_s,
                color::dim(&mnems.join(", "), use_color),
            );
        }
    }
    out
}

fn print_human_report(r: &SymbolReport, p: &CoreProfile, misp_rate: u64, show_blocks: bool, use_color: bool) {
    print!("{}", render_human_report(r, p, misp_rate, show_blocks, use_color));
}

fn render_compare(a: &SymbolReport, b: &SymbolReport, p: &CoreProfile, misp_rate: u64, use_color: bool) -> String {
    let mut out = String::new();
    let delta_i64 = |x: u64, y: u64| color::signed_i64_cell(x as i64 - y as i64, 12, true, use_color);
    let delta_x100 = |x: u64, y: u64| color::signed_x100_cell(x as i64 - y as i64, 12, true, use_color);
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold("perf-obj compare", use_color),
        color::dim(&format!("[profile={}, misp={}%]", p.name, misp_rate), use_color),
    );
    let _ = writeln!(out, "  {} {} {}::{}", color::bold_cyan("A", use_color), color::dim("=", use_color), a.object, a.symbol);
    let _ = writeln!(out, "  {} {} {}::{}", color::bold_cyan("B", use_color), color::dim("=", use_color), b.object, b.symbol);
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "  {}",
        color::bold(&format!("{:<22} {:>12} {:>12} {:>12}", "metric", "A", "B", "A - B"), use_color),
    );
    let _ = writeln!(out, "  {}", color::rule(61, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "code_bytes", a.total.code_bytes, b.total.code_bytes, delta_i64(a.total.code_bytes, b.total.code_bytes));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "instructions", a.total.instr_count, b.total.instr_count, delta_i64(a.total.instr_count, b.total.instr_count));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "uops", a.total.uop_count, b.total.uop_count, delta_i64(a.total.uop_count, b.total.uop_count));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "spills", a.total.spills, b.total.spills, delta_i64(a.total.spills, b.total.spills));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "cond_branches", a.total.branches, b.total.branches, delta_i64(a.total.branches, b.total.branches));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "critical_path_cyc", a.total.critical_path, b.total.critical_path, delta_i64(a.total.critical_path, b.total.critical_path));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "throughput_cyc", fmt_x100(a.total.throughput_x100), fmt_x100(b.total.throughput_x100), delta_x100(a.total.throughput_x100, b.total.throughput_x100));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "predicted_cyc", fmt_x100(a.total.predicted_x100), fmt_x100(b.total.predicted_x100), delta_x100(a.total.predicted_x100, b.total.predicted_x100));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "expected_misp_cyc", fmt_x100(a.total.expected_x100), fmt_x100(b.total.expected_x100), delta_x100(a.total.expected_x100, b.total.expected_x100));
    if let (Some(la), Some(lb)) = (a.loops.first(), b.loops.first()) {
        let _ = writeln!(out);
        let _ = writeln!(out, "  {}", color::bold_cyan("hot loop #0:", use_color));
        let _ = writeln!(out, "  {}", color::rule(61, use_color));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_uops", la.stats.uop_count, lb.stats.uop_count, delta_i64(la.stats.uop_count, lb.stats.uop_count));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_inner_jcc", la.inner_cond_branches, lb.inner_cond_branches, delta_i64(la.inner_cond_branches, lb.inner_cond_branches));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_base_cyc", fmt_x100(la.stats.predicted_x100), fmt_x100(lb.stats.predicted_x100), delta_x100(la.stats.predicted_x100, lb.stats.predicted_x100));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_exp50_cyc", fmt_x100(la.exp_50_x100), fmt_x100(lb.exp_50_x100), delta_x100(la.exp_50_x100, lb.exp_50_x100));
    }
    out
}

fn print_compare(a: &SymbolReport, b: &SymbolReport, p: &CoreProfile, misp_rate: u64, use_color: bool) {
    print!("{}", render_compare(a, b, p, misp_rate, use_color));
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn print_json(reports: &[SymbolReport], p: &CoreProfile, misp_rate: u64) {
    println!("{{");
    println!("  \"profile\": \"{}\",", json_escape(&p.name));
    println!("  \"misp_rate_pct\": {misp_rate},");
    println!("  \"symbols\": [");
    for (idx, r) in reports.iter().enumerate() {
        let comma = if idx + 1 < reports.len() { "," } else { "" };
        println!("    {{");
        println!("      \"object\": \"{}\",", json_escape(&r.object));
        println!("      \"symbol\": \"{}\",", json_escape(&r.symbol));
        println!("      \"total_bytes\": {},", r.total_bytes);
        println!("      \"decoded_bytes\": {},", r.decoded_bytes);
        println!("      \"instructions\": {},", r.total.instr_count);
        println!("      \"uops\": {},", r.total.uop_count);
        println!("      \"spills\": {},", r.total.spills);
        println!("      \"branches\": {},", r.total.branches);
        println!("      \"mem_loads\": {},", r.total.mem_loads);
        println!("      \"mem_stores\": {},", r.total.mem_stores);
        println!("      \"critical_path_cyc\": {},", r.total.critical_path);
        println!("      \"throughput_x100\": {},", r.total.throughput_x100);
        println!("      \"predicted_x100\": {},", r.total.predicted_x100);
        println!("      \"expected_x100\": {},", r.total.expected_x100);
        println!("      \"bottleneck\": \"{}\",", r.total.bottleneck);
        print!("      \"loops\": [");
        for (li, lp) in r.loops.iter().enumerate() {
            if li > 0 { print!(", "); }
            print!("{{\"header\": {}, \"latch\": {}, \"uops\": {}, \"inner_jcc\": {}, \"base_x100\": {}, \"exp50_x100\": {}, \"bottleneck\": \"{}\"}}",
                lp.header_offset, lp.latch_offset, lp.stats.uop_count, lp.inner_cond_branches,
                lp.stats.predicted_x100, lp.exp_50_x100, lp.stats.bottleneck);
        }
        println!("]");
        println!("    }}{comma}");
    }
    println!("  ]");
    println!("}}");
}

// ---------------------------------------------------------------------------
// Entry point

pub fn run(args: &[String]) -> ExitCode {
    let fail = |msg: String| {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        ExitCode::from(1)
    };
    let mut positional = Vec::new();
    let mut profile_name = "zen3".to_string();
    let mut profile_file: Option<String> = None;
    let mut misp_rate: u64 = 50;
    let mut compare_path: Option<String> = None;
    let mut compare_sym: Option<String> = None;
    let mut show_blocks = false;
    let mut as_json = false;
    let mut show_heatmap = false;
    let mut as_heatmap_json = false;
    let mut heatmap_html: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--cpu" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                profile_name = v.clone();
            }
            "--profile-file" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                profile_file = Some(v.clone());
            }
            "--misp-rate" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                match v.parse::<u64>() {
                    Ok(n) if n <= 100 => misp_rate = n,
                    _ => return fail(format!("--misp-rate must be an integer 0..=100, got `{v}`")),
                }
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
            "--blocks" => show_blocks = true,
            "--json" => as_json = true,
            "--heatmap" => show_heatmap = true,
            "--heatmap-json" => as_heatmap_json = true,
            "--heatmap-html" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                heatmap_html = Some(v.clone());
            }
            s if s.starts_with('-') => {
                eprintln!("{}: unknown flag `{s}`\n{USAGE}", color::error_label(color::stderr_enabled()));
                return ExitCode::from(2);
            }
            s => positional.push(s.to_string()),
        }
        i += 1;
    }

    if positional.is_empty() || positional.len() > 2 {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }

    let mut profile = match CoreProfile::by_name(&profile_name) {
        Ok(p) => p,
        Err(e) => return fail(e),
    };
    if let Some(pf) = profile_file {
        let text = match std::fs::read_to_string(&pf) {
            Ok(t) => t,
            Err(e) => return fail(format!("{pf}: {e}")),
        };
        profile = match CoreProfile::from_json_overrides(profile, &text) {
            Ok(p) => p,
            Err(e) => return fail(format!("{pf}: {e}")),
        };
    }

    let path = &positional[0];
    let file = match std::fs::read(path) {
        Ok(f) => f,
        Err(e) => return fail(format!("{path}: {e}")),
    };
    let obj_name = std::path::Path::new(path).file_name().map_or_else(|| path.clone(), |n| n.to_string_lossy().into_owned());

    let symbols: Vec<String> = match positional.get(1) {
        Some(sym) => vec![sym.clone()],
        None => match lift_obj::functions(&file) {
            Ok(fs) if !fs.is_empty() => fs,
            Ok(_) => return fail(format!("{path}: no defined function symbols found")),
            Err(e) => return fail(format!("{path}: {e}")),
        },
    };
    if positional.len() == 2 && !show_blocks {
        show_blocks = true;
    }

    let mut reports = Vec::new();
    for sym_name in &symbols {
        let found = match lift_obj::read_symbol(&file, sym_name) {
            Ok(s) => s,
            Err(e) => return fail(format!("{path}: {e}")),
        };
        reports.push(analyze_symbol(&obj_name, sym_name, &found, &profile, misp_rate));
    }

    let use_color = color::stdout_enabled();
    let write_html = |path_out: &str, title: &str, hms: &[perf_heatmap::SymbolHeatmap], cmp: bool, quiet_stdout: bool| -> Result<(), String> {
        let html = perf_heatmap::render_html(title, hms, &profile, misp_rate, None, cmp);
        std::fs::write(path_out, html).map_err(|e| format!("{path_out}: {e}"))?;
        if quiet_stdout {
            eprintln!("{} heatmap HTML: {path_out}", color::bold_green("wrote", color::stderr_enabled()));
        } else {
            println!("{} heatmap HTML: {path_out}", color::bold_green("wrote", use_color));
        }
        Ok(())
    };

    if let Some(other_path) = compare_path {
        let other_file = match std::fs::read(&other_path) {
            Ok(f) => f,
            Err(e) => return fail(format!("{other_path}: {e}")),
        };
        let other_obj = std::path::Path::new(&other_path).file_name().map_or_else(|| other_path.clone(), |n| n.to_string_lossy().into_owned());
        let other_sym_name = match compare_sym {
            Some(s) => s,
            None => symbols[0].clone(),
        };
        let other_found = match lift_obj::read_symbol(&other_file, &other_sym_name) {
            Ok(s) => s,
            Err(e) => return fail(format!("{other_path}: {e}")),
        };
        let other_report = analyze_symbol(&other_obj, &other_sym_name, &other_found, &profile, misp_rate);
        if show_heatmap || as_heatmap_json || heatmap_html.is_some() {
            let mut hm_a = perf_heatmap::build_heatmap(reports[0].clone(), &profile, misp_rate);
            let mut hm_b = perf_heatmap::build_heatmap(other_report.clone(), &profile, misp_rate);
            perf_heatmap::normalize_pair(&mut hm_a, &mut hm_b);
            let pair_hm = vec![hm_a, hm_b];
            if let Some(html_path) = &heatmap_html {
                let title = format!("{} vs {}", pair_hm[0].report.symbol, pair_hm[1].report.symbol);
                if let Err(e) = write_html(html_path, &title, &pair_hm, true, as_json || as_heatmap_json) {
                    return fail(e);
                }
            }
            if as_heatmap_json {
                print!("{}", perf_heatmap::render_json(&pair_hm, &profile, misp_rate, None, true));
            } else if as_json {
                let pair = vec![reports[0].clone(), other_report];
                print_json(&pair, &profile, misp_rate);
            } else if show_heatmap {
                print!("{}", perf_heatmap::render_terminal_compare(&pair_hm[0], &pair_hm[1], &profile, misp_rate, use_color));
            } else {
                print_compare(&reports[0], &other_report, &profile, misp_rate, use_color);
            }
        } else if as_json {
            let pair = vec![reports[0].clone(), other_report];
            print_json(&pair, &profile, misp_rate);
        } else {
            print_compare(&reports[0], &other_report, &profile, misp_rate, use_color);
        }
        return ExitCode::SUCCESS;
    }

    if show_heatmap || as_heatmap_json || heatmap_html.is_some() {
        let hms: Vec<perf_heatmap::SymbolHeatmap> = reports
            .iter()
            .cloned()
            .map(|r| perf_heatmap::build_heatmap(r, &profile, misp_rate))
            .collect();
        if let Some(html_path) = &heatmap_html {
            let title = if hms.len() == 1 {
                hms[0].report.symbol.clone()
            } else {
                obj_name.clone()
            };
            if let Err(e) = write_html(html_path, &title, &hms, false, as_json || as_heatmap_json) {
                return fail(e);
            }
        }
        if as_heatmap_json {
            print!("{}", perf_heatmap::render_json(&hms, &profile, misp_rate, None, false));
        } else if as_json {
            print_json(&reports, &profile, misp_rate);
        } else if show_heatmap {
            for (idx, hm) in hms.iter().enumerate() {
                if idx > 0 { println!(); }
                print!("{}", perf_heatmap::render_terminal(hm, &profile, misp_rate, use_color));
            }
        } else {
            for (idx, r) in reports.iter().enumerate() {
                if idx > 0 { println!(); }
                print_human_report(r, &profile, misp_rate, show_blocks, use_color);
            }
        }
        return ExitCode::SUCCESS;
    }

    if as_json {
        print_json(&reports, &profile, misp_rate);
    } else {
        for (idx, r) in reports.iter().enumerate() {
            if idx > 0 { println!(); }
            print_human_report(r, &profile, misp_rate, show_blocks, use_color);
        }
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::{analyze_bytes, render_compare, render_human_report, CoreProfile};
    use crate::color;

    #[test]
    fn perf_obj_plain_and_ansi_layouts_match() {
        let code: [u8; 14] = [
            0x4e, 0x8b, 0x14, 0xc7,
            0x49, 0x39, 0xd2,
            0x48, 0x8d, 0x40, 0x01,
            0x73, 0x02,
            0xc3,
        ];
        let p = CoreProfile::zen3();
        let rep = analyze_bytes("probe.o", "f", &code, &p, 50);
        let plain = render_human_report(&rep, &p, 50, true, false);
        let ansi = render_human_report(&rep, &p, 50, true, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert!(plain.contains("coverage:     full"), "{plain}");
        assert!(plain.contains("basic blocks ("), "{plain}");
        assert_eq!(color::strip_ansi(&ansi), plain);

        let cmp_plain = render_compare(&rep, &rep, &p, 50, false);
        let cmp_ansi = render_compare(&rep, &rep, &p, 50, true);
        assert!(!cmp_plain.contains('\x1b'));
        assert_eq!(color::strip_ansi(&cmp_ansi), cmp_plain);
    }

    #[test]
    fn perf_obj_decodes_push_mem_and_prefetcht0() {
        let code: [u8; 20] = [
            0xff, 0x74, 0x24, 0x08,                         // push qword ptr [rsp + 0x8]
            0xff, 0xb4, 0x24, 0x00, 0x01, 0x00, 0x00,       // push qword ptr [rsp + 0x100]
            0x0f, 0x18, 0x0f,                               // prefetcht0 [rdi]
            0x42, 0x0f, 0x18, 0x0c, 0xc7,                   // prefetcht0 [rdi + r8*8]
            0xc3,                                           // ret
        ];
        let p = CoreProfile::zen3();
        let rep = analyze_bytes("probe.o", "f", &code, &p, 50);
        assert!(rep.gray_offset.is_none(), "expected full decode, gray={:?}", rep.gray_offset);
        assert_eq!(rep.decoded_bytes, code.len());
        assert_eq!(rep.ops.len(), 5);
        assert_eq!(rep.ops[0].mnemonic, "push");
        assert_eq!(rep.ops[0].disasm, "push qword ptr [rsp + 0x8]");
        assert_eq!(rep.ops[1].mnemonic, "push");
        assert_eq!(rep.ops[1].disasm, "push qword ptr [rsp + 0x100]");
        assert_eq!(rep.ops[2].mnemonic, "prefetcht0");
        assert_eq!(rep.ops[2].disasm, "prefetcht0 [rdi]");
        assert_eq!(rep.ops[3].mnemonic, "prefetcht0");
        assert_eq!(rep.ops[3].disasm, "prefetcht0 [rdi + r8*8]");
        assert_eq!(rep.ops[3].reads, vec![7, 8]);
        assert!(rep.ops[3].writes.is_empty());
    }

    #[test]
    fn perf_obj_decodes_adc_and_sbb_with_flags_dep() {
        let code: [u8; 15] = [
            0x4a, 0x39, 0x14, 0xc7,                         // cmp [rdi + r8*8], rdx
            0x4d, 0x11, 0xc0,                               // adc r8, r8
            0x48, 0x19, 0xc0,                               // sbb rax, rax
            0x48, 0x83, 0xd0, 0x01,                         // adc rax, 1
            0xc3,                                           // ret
        ];
        let p = CoreProfile::zen3();
        let rep = analyze_bytes("probe.o", "f", &code, &p, 50);
        assert!(rep.gray_offset.is_none(), "expected full decode, gray={:?}", rep.gray_offset);
        assert_eq!(rep.decoded_bytes, code.len());
        assert_eq!(rep.ops[0].disasm, "cmp [rdi + r8*8], rdx");
        assert!(rep.ops[0].writes_flags);
        assert_eq!(rep.ops[1].mnemonic, "adc");
        assert_eq!(rep.ops[1].disasm, "adc r8, r8");
        assert!(rep.ops[1].reads_flags && rep.ops[1].writes_flags);
        assert_eq!(rep.ops[2].mnemonic, "sbb");
        assert_eq!(rep.ops[2].disasm, "sbb rax, rax");
        assert!(rep.ops[2].reads_flags && rep.ops[2].writes_flags);
        assert_eq!(rep.ops[2].latency, p.alu_lat, "sbb r,r depends on CF and is not zero-latency");
        assert_eq!(rep.ops[3].mnemonic, "adc");
        assert_eq!(rep.ops[3].disasm, "adc rax, 1");
        assert!(rep.ops[3].reads_flags && rep.ops[3].writes_flags);
    }
}
