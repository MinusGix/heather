//! Automated zero-axiom x86-64 foreign `.o` function auditor for `heather inspect --audit`.
//!
//! Architecture (zero trusted x86-64 decoder in Rust):
//! 1. Decodes each function's machine bytes via `lib/x86`'s own formal Intel+AMD decoder
//!    (`Foreign::Summary::summarize_stream`) inside `k1-arena`.
//! 2. Classifies the control-flow graph and statically verifies safety/ABI/write-frame
//!    invariants across:
//!    - Acyclic leaf, branchy, stack-frame, callee-saved spill, and red-zone functions
//!    - Pure-register loops (single or multi-cutpoint, terminating or non-terminating)
//!    - Bounded pointer-walk buffer loops (read-only and mutating, stride 1 and 2x-unrolled)
//! 3. Synthesizes a compact, human-readable Heather proof module (`namespace ForeignAudit`)
//!    using `Foreign::decode_code`, `Code::decoded_with`, `Program::run`,
//!    `Progress::program_run`, `Safe::induct`, `Eventually::loop`, `Theorem::one_thread`,
//!    and `Safe::one_thread`.
//! 4. Checks every generated proof in Heather's kernel with **0 axioms** before reporting
//!    `VERIFIED`. Any failure (either static refusal or kernel rejection) reports `REFUSED`.

use crate::{Workspace, library};
use heather_k1_modules::files::{self, Roots};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::PathBuf,
    time::Instant,
};

use super::{
    elf::{EM_X86_64, ET_REL, ElfReport, FuncSymbol},
    proof::unpack_answer_bytes,
};

const SUMMARY_STEPS: u64 = 500_000_000;
const DECODE_QUERY_MOD: &str = "the_foreign_decode_query";
const MAX_ACYCLIC_PATHS: usize = 256;
const MAX_PATH_DEPTH: usize = 512;

const GPR_NAMES: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
];

const RSP: u8 = 4;
const RBP: u8 = 5;
const CALLEE_SAVED: [u8; 6] = [3, 5, 12, 13, 14, 15]; // rbx, rbp, r12, r13, r14, r15

const COND_EQUAL: u8 = 4;
const COND_NOT_EQUAL: u8 = 5;

const ALU_ADD: u8 = 0;
const ALU_SUB: u8 = 1;
const ALU_AND: u8 = 2;
const ALU_CMP: u8 = 5;
const ALU_TEST: u8 = 6;

fn is_callee_saved(r: u8) -> bool {
    CALLEE_SAVED.contains(&r)
}

fn gpr_name(r: u8) -> &'static str {
    GPR_NAMES.get(r as usize).copied().unwrap_or("r?")
}

#[derive(Debug, Clone)]
pub struct AuditOptions {
    pub only_fn: Option<String>,
    pub emit_proof: Option<String>,
    pub cache: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuditStatus {
    Verified,
    Refused,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuditClass {
    Acyclic,
    PureLoop,
    BufferLoop {
        base_reg: u8,
        len_reg: u8,
        elem_sz: u8,
        stride: usize,
        writable: bool,
    },
}

#[derive(Debug, Clone)]
pub struct FunctionAudit {
    pub name: String,
    pub section: String,
    pub offset: u64,
    pub size: u64,
    pub status: AuditStatus,
    pub class: Option<AuditClass>,
    pub terminates: bool,
    pub properties: Vec<String>,
    pub required_features: Vec<String>,
    pub stack_depth: usize,
    pub writable_contract: String,
    pub theorem_names: Vec<String>,
    pub kernel_axioms: usize,
    pub check_ms: f64,
    pub refusal_reason: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ObjectAuditReport {
    pub audited_count: usize,
    pub verified_count: usize,
    pub refused_count: usize,
    pub emitted_proof_path: Option<String>,
    pub functions: Vec<FunctionAudit>,
}

// ============================================================================
// Decoded instruction summary parsed from `Foreign::Summary::summarize_stream`
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CpuFeature {
    leaf: u32,
    subleaf: u32,
    reg_pos: u8,
    bit: u8,
}

impl CpuFeature {
    fn cpuid_reg_heather(self) -> &'static str {
        match self.reg_pos {
            0 => "CpuidReg::eax",
            1 => "CpuidReg::ebx",
            2 => "CpuidReg::ecx",
            _ => "CpuidReg::edx",
        }
    }

    fn named(self) -> Option<&'static str> {
        match (self.leaf, self.subleaf, self.reg_pos, self.bit) {
            (1, 0, 2, 0) => Some("sse3"),
            (1, 0, 2, 1) => Some("pclmulqdq"),
            (1, 0, 2, 9) => Some("ssse3"),
            (1, 0, 2, 12) => Some("fma"),
            (1, 0, 2, 19) => Some("sse41"),
            (1, 0, 2, 20) => Some("sse42"),
            (1, 0, 2, 22) => Some("movbe"),
            (1, 0, 2, 23) => Some("popcnt"),
            (1, 0, 2, 25) => Some("aes"),
            (1, 0, 2, 28) => Some("avx"),
            (1, 0, 3, 15) => Some("cmov"),
            (1, 0, 3, 25) => Some("sse"),
            (1, 0, 3, 26) => Some("sse2"),
            (7, 0, 1, 3) => Some("bmi1"),
            (7, 0, 1, 5) => Some("avx2"),
            (7, 0, 1, 8) => Some("bmi2"),
            (7, 0, 1, 19) => Some("adx"),
            (7, 0, 1, 29) => Some("sha"),
            (0x8000_0001, 0, 2, 0) => Some("lahf"),
            (0x8000_0001, 0, 2, 5) => Some("lzcnt"),
            (0x8000_0001, 0, 3, 11) => Some("syscall"),
            _ => None,
        }
    }

    fn heather_expr(self) -> String {
        if let Some(name) = self.named() {
            format!("Feature::{name}")
        } else {
            format!(
                "Feature(leaf = {}, subleaf = {}, reg = {}, bit = {})",
                self.leaf,
                self.subleaf,
                self.cpuid_reg_heather(),
                self.bit
            )
        }
    }

    fn display_name(self) -> String {
        if let Some(name) = self.named() {
            name.to_string()
        } else {
            format!("cpuid({:#x},{},{}:{})", self.leaf, self.subleaf, self.reg_pos, self.bit)
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MemAddr {
    seg: u8,
    addr_sz: u8,
    rip_rel: bool,
    base: Option<u8>,
    idx: Option<u8>,
    scale: u8,
    disp: u64,
}

impl MemAddr {
    fn is_flat_64(&self) -> bool {
        self.seg <= 3 && self.addr_sz == 8 && !self.rip_rel
    }
}

#[derive(Debug, Clone)]
enum InsnOp {
    Nop,
    Ret { pop_bytes: u16 },
    JmpRel { disp: u64 },
    JccRel { cond: u8, disp: u64 },
    CallRel,
    IndirectFlow,
    PushReg { reg: Option<u8>, bytes: u8 },
    PopReg { reg: u8, bytes: u8 },
    Leave { bytes: u8 },
    MovRegReg { dst: u8, src: u8, bytes: u8 },
    MovRegImm { dst: u8 },
    AluRegImm { op: u8, dst: u8, bytes: u8, imm: u64 },
    AluRegReg { op: u8, dst: u8, src: u8, bytes: u8 },
    Lea { dst: u8, bytes: u8, addr: MemAddr },
    MemRead { dst_reg: Option<u8>, bytes: u8, addr: MemAddr },
    MemWrite { src_reg: Option<u8>, bytes: u8, also_reads: bool, addr: MemAddr },
    PureReg { dst_mask: u16, sets_df: bool, writes_kept: bool, has_div: bool },
    RepStos,
    RepMovs,
    Other,
}

#[derive(Debug, Clone)]
struct DecodedLine {
    offset: u64,
    byte_len: u64,
    act_ok: bool,
    op: InsnOp,
}

impl DecodedLine {
    fn next_offset(&self) -> u64 {
        self.offset + self.byte_len
    }

    fn jump_target(&self, disp: u64) -> u64 {
        self.next_offset().wrapping_add(disp)
    }
}

#[derive(Debug, Clone)]
struct DecodedFunc {
    required_features: Vec<CpuFeature>,
    lines: Vec<DecodedLine>,
}

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn read_u8(&mut self) -> Result<u8, String> {
        let b = *self.data.get(self.pos).ok_or_else(|| "truncated ForeignSummary stream".to_string())?;
        self.pos += 1;
        Ok(b)
    }

    fn read_u16(&mut self) -> Result<u16, String> {
        let b0 = self.read_u8()?;
        let b1 = self.read_u8()?;
        Ok(u16::from_le_bytes([b0, b1]))
    }

    fn read_u32(&mut self) -> Result<u32, String> {
        let mut buf = [0u8; 4];
        for slot in &mut buf {
            *slot = self.read_u8()?;
        }
        Ok(u32::from_le_bytes(buf))
    }

    fn read_u64(&mut self) -> Result<u64, String> {
        let mut buf = [0u8; 8];
        for slot in &mut buf {
            *slot = self.read_u8()?;
        }
        Ok(u64::from_le_bytes(buf))
    }

    fn read_feature(&mut self) -> Result<CpuFeature, String> {
        Ok(CpuFeature {
            leaf: self.read_u32()?,
            subleaf: self.read_u32()?,
            reg_pos: self.read_u8()?,
            bit: self.read_u8()?,
        })
    }

    fn read_addr(&mut self) -> Result<MemAddr, String> {
        let seg = self.read_u8()?;
        let addr_sz = self.read_u8()?;
        let rip_rel = self.read_u8()? != 0;
        let base_raw = self.read_u8()?;
        let idx_raw = self.read_u8()?;
        let scale = self.read_u8()?;
        let disp = self.read_u64()?;
        Ok(MemAddr {
            seg,
            addr_sz,
            rip_rel,
            base: if base_raw == 255 { None } else { Some(base_raw) },
            idx: if idx_raw == 255 { None } else { Some(idx_raw) },
            scale,
            disp,
        })
    }
}

fn decode_err_name(code: u8) -> &'static str {
    match code {
        1 => "invalid opcode/encoding",
        2 => "instruction exceeds 15-byte x86-64 limit",
        3 => "unmodelled instruction encoding",
        4 => "processor may reject encoding",
        5 => "reserved encoding",
        6 => "truncated instruction at end of function",
        7 => "Intel/AMD decode length mismatch",
        _ => "unknown decode error",
    }
}

fn parse_summary(raw: &[u8]) -> Result<DecodedFunc, String> {
    let mut c = Cursor::new(raw);
    let status = c.read_u8()?;
    let err_off = c.read_u32()?;
    let _all_act_ok = c.read_u8()? != 0;
    let n_feats = c.read_u16()? as usize;
    let mut required_features = Vec::with_capacity(n_feats);
    for _ in 0..n_feats {
        required_features.push(c.read_feature()?);
    }
    if status != 0 {
        return Err(format!(
            "x86-64 decode failed at +0x{err_off:x}: {}",
            decode_err_name(status)
        ));
    }
    let n_lines = c.read_u16()? as usize;
    let mut lines = Vec::with_capacity(n_lines);
    for _ in 0..n_lines {
        let offset = c.read_u32()? as u64;
        let byte_len = c.read_u8()? as u64;
        let act_ok = c.read_u8()? != 0;
        let n_act_feats = c.read_u8()? as usize;
        for _ in 0..n_act_feats {
            let _ = c.read_feature()?;
        }
        let payload_len = c.read_u8()? as usize;
        let start_pos = c.pos;
        let tag = c.read_u8()?;
        let op = match tag {
            0 => InsnOp::Nop,
            1 => InsnOp::Ret { pop_bytes: c.read_u16()? },
            2 => InsnOp::JmpRel { disp: c.read_u64()? },
            3 => InsnOp::JccRel { cond: c.read_u8()?, disp: c.read_u64()? },
            4 => {
                let _ = c.read_u64()?;
                InsnOp::CallRel
            }
            5 => InsnOp::IndirectFlow,
            6 => {
                let r = c.read_u8()?;
                let bytes = c.read_u8()?;
                InsnOp::PushReg { reg: if r == 255 { None } else { Some(r) }, bytes }
            }
            7 => InsnOp::PopReg { reg: c.read_u8()?, bytes: c.read_u8()? },
            8 => InsnOp::Leave { bytes: c.read_u8()? },
            9 => InsnOp::MovRegReg { dst: c.read_u8()?, src: c.read_u8()?, bytes: c.read_u8()? },
            10 => {
                let dst = c.read_u8()?;
                let _ = c.read_u8()?;
                let _ = c.read_u64()?;
                InsnOp::MovRegImm { dst }
            }
            11 => InsnOp::AluRegImm {
                op: c.read_u8()?,
                dst: c.read_u8()?,
                bytes: c.read_u8()?,
                imm: c.read_u64()?,
            },
            12 => InsnOp::AluRegReg {
                op: c.read_u8()?,
                dst: c.read_u8()?,
                src: c.read_u8()?,
                bytes: c.read_u8()?,
            },
            13 => InsnOp::Lea { dst: c.read_u8()?, bytes: c.read_u8()?, addr: c.read_addr()? },
            14 => {
                let dst = c.read_u8()?;
                let bytes = c.read_u8()?;
                let addr = c.read_addr()?;
                InsnOp::MemRead { dst_reg: if dst == 255 { None } else { Some(dst) }, bytes, addr }
            }
            15 => {
                let src = c.read_u8()?;
                let bytes = c.read_u8()?;
                let also_reads = c.read_u8()? != 0;
                let addr = c.read_addr()?;
                InsnOp::MemWrite {
                    src_reg: if src == 255 { None } else { Some(src) },
                    bytes,
                    also_reads,
                    addr,
                }
            }
            16 => {
                let dst_mask = c.read_u16()?;
                let sets_df = c.read_u8()? != 0;
                let writes_kept = c.read_u8()? != 0;
                let has_div = c.read_u8()? != 0;
                let _div_reg = c.read_u8()?;
                InsnOp::PureReg { dst_mask, sets_df, writes_kept, has_div }
            }
            17 => {
                let _ = c.read_u8()?;
                let _ = c.read_u8()?;
                InsnOp::RepStos
            }
            18 => {
                let _ = c.read_u8()?;
                let _ = c.read_u8()?;
                InsnOp::RepMovs
            }
            _ => InsnOp::Other,
        };
        if c.pos != start_pos + payload_len {
            c.pos = start_pos + payload_len;
        }
        lines.push(DecodedLine { offset, byte_len, act_ok, op });
    }
    Ok(DecodedFunc { required_features, lines })
}

// ============================================================================
// Reusable kernel session (`lib/x86` loaded once per object file)
// ============================================================================

fn discover_foreign_files() -> Result<Vec<files::Source>, String> {
    let lib_dir = library::find()?;
    let roots = Roots::new(&lib_dir, &Ok(lib_dir.clone()))?;
    let answer_path = lib_dir.join("native/answer.hthr");
    let foreign_path = lib_dir.join("x86/Thread/Foreign.hthr");
    let summary_path = lib_dir.join("x86/Thread/ForeignSummary.hthr");
    let image_path = lib_dir.join("x86/Thread/Image.hthr");
    files::discover_every(
        &[
            answer_path.as_path(),
            foreign_path.as_path(),
            summary_path.as_path(),
            image_path.as_path(),
        ],
        roots,
    )
}

struct ForeignSession<'a> {
    workspace: &'a Workspace,
    opened: heather_k1_modules::Opened<'a>,
}

impl<'a> ForeignSession<'a> {
    fn open(workspace: &'a Workspace, files: &'a [files::Source]) -> Result<Self, String> {
        let opened = match workspace.open_checked(files)? {
            Ok(o) => o,
            Err(failures) => {
                return Err(format!("failed to load x86 foreign verification library:\n{}", failures.report()));
            }
        };
        Ok(Self { workspace, opened })
    }

    fn decode_bytes(&self, bytes: &[u8]) -> Result<DecodedFunc, String> {
        let q_head = "import native::answer;\nimport x86::Thread::ForeignSummary;\n";
        let virtual_files = vec![files::Source {
            name: DECODE_QUERY_MOD.to_string(),
            path: PathBuf::from(DECODE_QUERY_MOD),
            text: q_head.to_string(),
            imports: vec![
                "native::answer".to_string(),
                "x86::Thread::ForeignSummary".to_string(),
            ],
            library: false,
            entry: true,
            refused: Vec::new(),
            ..Default::default()
        }];
        let extended = match self.workspace.extend_checked(&self.opened, &virtual_files)? {
            Ok(ext) => ext,
            Err(failures) => {
                return Err(format!("decoder setup failed:\n{}", failures.report()));
            }
        };
        let byte_list = format_bv_bytes(bytes);
        let eval_src = format!(
            "{q_head}fn foreign_decode_eval → ℕ {{ Native::answer(Foreign::Summary::summarize_stream({byte_list})) }}\n"
        );
        let summary_bytes = extended
            .with_client(DECODE_QUERY_MOD, |client| {
                let mut trial = client
                    .elaborate(&eval_src)
                    .map_err(|e| std::io::Error::other(format!("decoder elaboration failed: {e}")))?;
                unpack_answer_bytes(trial.number(0, SUMMARY_STEPS)).map_err(std::io::Error::other)
            })
            .map_err(|e| format!("x86 formal decoder error: {e}"))?;
        parse_summary(&summary_bytes)
    }

    fn check_proof_module(&self, mod_name: &str, imports: Vec<String>, source: &str) -> Result<usize, String> {
        let virtual_files = vec![files::Source {
            name: mod_name.to_string(),
            path: PathBuf::from(format!("{mod_name}.hthr")),
            text: source.to_string(),
            imports,
            library: false,
            entry: true,
            refused: Vec::new(),
            ..Default::default()
        }];
        let extended = match self.workspace.extend_checked(&self.opened, &virtual_files)? {
            Ok(ext) => ext,
            Err(failures) => {
                return Err(format!("kernel rejected generated proof:\n{}", failures.report()));
            }
        };
        let mut kernel_axioms = 0usize;
        if let Some(declared) = extended.declared.get(mod_name) {
            let k_ax = extended
                .modules
                .get(mod_name)
                .map_or(declared.kernel_axioms, |seg| seg.kernel_axioms().max(declared.kernel_axioms));
            kernel_axioms += k_ax.max(declared.axioms.len());
        }
        if kernel_axioms != 0 {
            return Err(format!("generated proof introduced {kernel_axioms} axiom(s) (expected 0)"));
        }
        Ok(kernel_axioms)
    }
}

fn format_bv_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 12 + 2);
    out.push('[');
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "bv(0x{b:02X}, 8)");
    }
    out.push(']');
    out
}

fn format_features_list(feats: &[CpuFeature]) -> String {
    let mut out = String::from("[");
    for (i, f) in feats.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&f.heather_expr());
    }
    out.push(']');
    out
}

fn sanitize_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert_str(0, "fn_");
    }
    out
}

fn hex_slice(bytes: &[u8], off: usize, len: usize) -> String {
    bytes
        .get(off..off.saturating_add(len))
        .unwrap_or(&[])
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<Vec<_>>()
        .join(" ")
}

// ============================================================================
// Common static pre-checks & CFG back-edge detection
// ============================================================================

struct CfgInfo {
    off_to_idx: BTreeMap<u64, usize>,
    loop_heads: BTreeSet<u64>,
    has_mem_or_stack: bool,
    touched_regs: BTreeSet<u8>,
}

fn validate_and_build_cfg(func: &FuncSymbol, decoded: &DecodedFunc) -> Result<CfgInfo, String> {
    if decoded.lines.is_empty() {
        return Err("function has zero instructions".into());
    }
    let mut off_to_idx = BTreeMap::new();
    for (idx, line) in decoded.lines.iter().enumerate() {
        off_to_idx.insert(line.offset, idx);
    }

    let mut has_mem_or_stack = false;
    let mut touched_regs = BTreeSet::new();

    for line in &decoded.lines {
        if !line.act_ok {
            return Err(format!(
                "instruction at +0x{:x} ({}) is not yet supported by `Act::run` semantics",
                line.offset,
                hex_slice(&func.bytes, line.offset as usize, line.byte_len as usize)
            ));
        }
        match &line.op {
            InsnOp::Nop => {}
            InsnOp::Ret { pop_bytes } => {
                if *pop_bytes != 0 {
                    return Err(format!(
                        "ret {pop_bytes} at +0x{:x} pops extra stack bytes (violates System V ABI)",
                        line.offset
                    ));
                }
            }
            InsnOp::JmpRel { disp } => {
                let target = line.jump_target(*disp);
                if !off_to_idx.contains_key(&target) {
                    return Err(format!(
                        "jump at +0x{:x} targets out-of-function or mid-instruction offset +0x{target:x}",
                        line.offset
                    ));
                }
            }
            InsnOp::JccRel { disp, .. } => {
                let target = line.jump_target(*disp);
                if !off_to_idx.contains_key(&target) {
                    return Err(format!(
                        "branch at +0x{:x} targets out-of-function or mid-instruction offset +0x{target:x}",
                        line.offset
                    ));
                }
            }
            InsnOp::CallRel => {
                return Err(format!(
                    "direct call at +0x{:x}: automated audit currently handles leaf/self-contained functions without calls",
                    line.offset
                ));
            }
            InsnOp::IndirectFlow => {
                return Err(format!(
                    "indirect jump or call at +0x{:x}: control target is not statically bounded",
                    line.offset
                ));
            }
            InsnOp::PushReg { bytes, .. } => {
                if *bytes != 8 {
                    return Err(format!("non-64-bit push ({bytes}B) at +0x{:x}", line.offset));
                }
                has_mem_or_stack = true;
                touched_regs.insert(RSP);
            }
            InsnOp::PopReg { reg, bytes } => {
                if *bytes != 8 {
                    return Err(format!("non-64-bit pop ({bytes}B) at +0x{:x}", line.offset));
                }
                has_mem_or_stack = true;
                touched_regs.insert(RSP);
                touched_regs.insert(*reg);
            }
            InsnOp::Leave { bytes } => {
                if *bytes != 8 {
                    return Err(format!("non-64-bit leave ({bytes}B) at +0x{:x}", line.offset));
                }
                has_mem_or_stack = true;
                touched_regs.insert(RSP);
                touched_regs.insert(RBP);
            }
            InsnOp::MovRegReg { dst, .. } | InsnOp::MovRegImm { dst, .. } | InsnOp::Lea { dst, .. } => {
                touched_regs.insert(*dst);
            }
            InsnOp::AluRegImm { op, dst, .. } | InsnOp::AluRegReg { op, dst, .. } => {
                if *op != ALU_CMP && *op != ALU_TEST {
                    touched_regs.insert(*dst);
                }
            }
            InsnOp::MemRead { dst_reg, addr, .. } => {
                if !addr.is_flat_64() {
                    return Err(format!(
                        "non-flat or RIP-relative memory read at +0x{:x}",
                        line.offset
                    ));
                }
                has_mem_or_stack = true;
                if let Some(d) = dst_reg {
                    touched_regs.insert(*d);
                }
            }
            InsnOp::MemWrite { addr, .. } => {
                if !addr.is_flat_64() {
                    return Err(format!(
                        "non-flat or RIP-relative memory write at +0x{:x}",
                        line.offset
                    ));
                }
                has_mem_or_stack = true;
            }
            InsnOp::PureReg { dst_mask, sets_df, writes_kept, has_div } => {
                if *sets_df {
                    return Err(format!(
                        "instruction at +0x{:x} sets DF=1 (violates System V ABI direction flag rule)",
                        line.offset
                    ));
                }
                if *writes_kept {
                    return Err(format!(
                        "instruction at +0x{:x} mutates preserved system/x87/segment state",
                        line.offset
                    ));
                }
                if *has_div {
                    return Err(format!(
                        "division at +0x{:x} requires non-zero / non-overflow divisor precondition (not yet automated)",
                        line.offset
                    ));
                }
                for r in 0..16u8 {
                    if (dst_mask & (1u16 << r)) != 0 {
                        touched_regs.insert(r);
                    }
                }
            }
            InsnOp::RepStos | InsnOp::RepMovs => {
                return Err(format!(
                    "string instruction (`rep stos`/`rep movs`) at +0x{:x} is not yet automated",
                    line.offset
                ));
            }
            InsnOp::Other => {
                return Err(format!(
                    "instruction at +0x{:x} ({}) is outside the automated audit fragment",
                    line.offset,
                    hex_slice(&func.bytes, line.offset as usize, line.byte_len as usize)
                ));
            }
        }
    }

    // DFS from offset 0 to detect back-edges and ensure no fall-off-the-end path exists.
    let mut color = vec![0u8; decoded.lines.len()]; // 0=white, 1=gray, 2=black
    let mut loop_heads = BTreeSet::new();
    fn dfs(
        idx: usize,
        lines: &[DecodedLine],
        off_to_idx: &BTreeMap<u64, usize>,
        color: &mut [u8],
        loop_heads: &mut BTreeSet<u64>,
    ) -> Result<(), String> {
        color[idx] = 1;
        let line = &lines[idx];
        let mut succs = Vec::with_capacity(2);
        match line.op {
            InsnOp::Ret { .. } => {}
            InsnOp::JmpRel { disp } => {
                succs.push(off_to_idx[&line.jump_target(disp)]);
            }
            InsnOp::JccRel { disp, .. } => {
                succs.push(off_to_idx[&line.jump_target(disp)]);
                let next = line.next_offset();
                let next_idx = *off_to_idx.get(&next).ok_or_else(|| {
                    format!("branch at +0x{:x} falls off end of function", line.offset)
                })?;
                succs.push(next_idx);
            }
            _ => {
                let next = line.next_offset();
                let next_idx = *off_to_idx.get(&next).ok_or_else(|| {
                    format!("control falls off end of function after +0x{:x}", line.offset)
                })?;
                succs.push(next_idx);
            }
        }
        for s in succs {
            if color[s] == 1 {
                loop_heads.insert(lines[s].offset);
            } else if color[s] == 0 {
                dfs(s, lines, off_to_idx, color, loop_heads)?;
            }
        }
        color[idx] = 2;
        Ok(())
    }

    dfs(0, &decoded.lines, &off_to_idx, &mut color, &mut loop_heads)?;
    Ok(CfgInfo { off_to_idx, loop_heads, has_mem_or_stack, touched_regs })
}

// ============================================================================
// Proof synthesis shared header
// ============================================================================

const BASE_PROOF_IMPORTS: &[&str] = &[
    "std::num",
    "std::tactic::bv_decide",
    "x86::Base::Bits",
    "x86::Base::Lts",
    "x86::Base::Prelude",
    "x86::Config::Config",
    "x86::Config::Feature",
    "x86::Init::Basic",
    "x86::Isa",
    "x86::Machine::Machine",
    "x86::Machine::Processor",
    "x86::Machine::Step",
    "x86::State::Regs",
    "x86::Std::BitVec",
    "x86::Std::List",
    "x86::Thread::Assumptions",
    "x86::Thread::Calls",
    "x86::Thread::Decoded",
    "x86::Thread::Ends",
    "x86::Thread::Foreign",
    "x86::Thread::Image",
    "x86::Thread::Path",
    "x86::Thread::Placed",
    "x86::Thread::Program",
    "x86::Thread::Ranges",
    "x86::Thread::Rules",
    "x86::Thread::Shows",
    "x86::Thread::Steps",
    "x86::Thread::Theorem",
    "x86::Thread::Tree",
    "x86::Thread::View",
];

fn proof_imports_block() -> String {
    let mut out = String::new();
    for imp in BASE_PROOF_IMPORTS {
        let _ = writeln!(out, "import {imp};");
    }
    out
}

fn proof_import_names() -> Vec<String> {
    BASE_PROOF_IMPORTS.iter().map(|s| (*s).to_string()).collect()
}

struct GeneratedProof {
    class: AuditClass,
    terminates: bool,
    properties: Vec<String>,
    stack_depth: usize,
    writable_contract: String,
    theorem_names: Vec<String>,
    body_in_namespace: String,
}

// ============================================================================
// Class A & B: Acyclic leaf, branchy, stack-frame, spill & red-zone verifier
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum AcyclicVal {
    Init(u8),
    SpOff { delta: i64, eq: String }, // proves `expr = v.gpr.rsp - bv(-delta, 64)` (delta <= 0)
    Restored {
        saved_reg: u8,
        read_off: u64,
        read_eq: String,
        hit_eq: String,
        skips: Vec<(u64, u8, String)>, // newest-first writes after spill: (off, sz, eq)
    },
    Unknown,
}

#[derive(Clone, Debug)]
struct StackWriteRec {
    off: u64,
    sz: u8,
    eq: String,
    val: AcyclicVal,
}

#[derive(Clone, Debug)]
enum AcyclicNeed {
    StackWrite { off: u64, sz: u8, eq: String },
    StackRead { off: u64, sz: u8, eq: String },
}

#[derive(Clone, Debug)]
struct AcyclicState {
    regs: [AcyclicVal; 16],
    writes: Vec<StackWriteRec>,
    rsp_touched: bool,
}

fn sp_step_add(old_delta: i64, new_delta: i64, old_eq: &str) -> String {
    let a = (-old_delta) as u64;
    let b = (-new_delta) as u64;
    format!("Foreign::sp_add({a}, {b}, {old_eq}, Refl())")
}

fn sp_step_sub(old_delta: i64, new_delta: i64, old_eq: &str) -> String {
    let a = (-old_delta) as u64;
    let b = (-new_delta) as u64;
    format!("Foreign::sp_sub({a}, {b}, {old_eq}, Refl())")
}

impl AcyclicState {
    fn entry() -> Self {
        let mut regs = std::array::from_fn(|i| AcyclicVal::Init(i as u8));
        regs[RSP as usize] = AcyclicVal::SpOff {
            delta: 0,
            eq: "Foreign::sp_zero(v.gpr.rsp)".to_string(),
        };
        Self { regs, writes: Vec::new(), rsp_touched: false }
    }

    fn resolve_stack(&self, addr: &MemAddr) -> Option<(i64, String)> {
        if !addr.is_flat_64() || addr.idx.is_some() {
            return None;
        }
        let b = addr.base?;
        match &self.regs[b as usize] {
            AcyclicVal::SpOff { delta, eq } => {
                let new_d = delta.wrapping_add(addr.disp as i64);
                if addr.disp == 0 {
                    Some((new_d, eq.clone()))
                } else if new_d <= 0 {
                    Some((new_d, sp_step_add(*delta, new_d, eq)))
                } else {
                    Some((new_d, String::new()))
                }
            }
            _ => None,
        }
    }

    fn lookup_spill(&self, read_off: u64, read_eq: &str) -> AcyclicVal {
        // Walk writes from newest to oldest. Every write before the spill must be strictly
        // disjoint from `[sp - read_off, sp - read_off + 8)`.
        let mut skips = Vec::new();
        for w in self.writes.iter().rev() {
            let w_sz = w.sz as u64;
            if w.off == read_off && w_sz == 8 {
                if let AcyclicVal::Init(r) = w.val
                    && is_callee_saved(r)
                {
                    return AcyclicVal::Restored {
                        saved_reg: r,
                        read_off,
                        read_eq: read_eq.to_string(),
                        hit_eq: w.eq.clone(),
                        skips,
                    };
                }
                return AcyclicVal::Unknown;
            }
            // Disjoint iff w is strictly below read (`read_off + w_sz <= w.off`)
            // or strictly above read (`w.off + 8 <= read_off`).
            let disjoint = read_off.saturating_add(w_sz) <= w.off || w.off.saturating_add(8) <= read_off;
            if !disjoint {
                return AcyclicVal::Unknown;
            }
            skips.push((w.off, w.sz, w.eq.clone()));
        }
        AcyclicVal::Unknown
    }
}

enum AcyclicTree {
    Branch {
        needs: Vec<AcyclicNeed>,
        taken: Box<AcyclicTree>,
        fallthrough: Box<AcyclicTree>,
    },
    Return {
        needs: Vec<AcyclicNeed>,
        writes: Vec<(u64, u8, String)>,
        rsp_touched: bool,
        rsp_eq: String,
        saved_proofs: Box<[SavedRegProof; 6]>,
    },
}

#[derive(Clone, Debug)]
enum SavedRegProof {
    Refl,
    Restored {
        read_off: u64,
        read_eq: String,
        hit_eq: String,
        skips: Vec<(u64, u8, String)>,
    },
}

fn explore_acyclic(
    mut idx: usize,
    mut st: AcyclicState,
    decoded: &DecodedFunc,
    cfg: &CfgInfo,
    depth: usize,
    path_count: &mut usize,
    max_stack: &mut u64,
) -> Result<AcyclicTree, String> {
    let mut needs = Vec::new();
    let mut steps = 0usize;
    loop {
        if depth + steps > MAX_PATH_DEPTH {
            return Err("acyclic path exceeds depth limit".into());
        }
        steps += 1;
        let line = &decoded.lines[idx];
        match &line.op {
            InsnOp::Nop => {
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::JmpRel { disp } => {
                idx = cfg.off_to_idx[&line.jump_target(*disp)];
            }
            InsnOp::JccRel { disp, .. } => {
                *path_count += 1;
                if *path_count > MAX_ACYCLIC_PATHS {
                    return Err(format!(
                        "function exceeds branch-explosion limit ({MAX_ACYCLIC_PATHS} paths)"
                    ));
                }
                let taken_idx = cfg.off_to_idx[&line.jump_target(*disp)];
                let fall_idx = cfg.off_to_idx[&line.next_offset()];
                let taken = explore_acyclic(
                    taken_idx,
                    st.clone(),
                    decoded,
                    cfg,
                    depth + steps,
                    path_count,
                    max_stack,
                )?;
                let fallthrough = explore_acyclic(
                    fall_idx,
                    st,
                    decoded,
                    cfg,
                    depth + steps,
                    path_count,
                    max_stack,
                )?;
                return Ok(AcyclicTree::Branch {
                    needs,
                    taken: Box::new(taken),
                    fallthrough: Box::new(fallthrough),
                });
            }
            InsnOp::PushReg { reg, bytes } => {
                let sz = *bytes as u64;
                let AcyclicVal::SpOff { delta: d, eq: prev_eq } = st.regs[RSP as usize].clone() else {
                    return Err(format!("push at +0x{:x} with untracked rsp", line.offset));
                };
                let new_d = d.checked_sub(sz as i64).ok_or_else(|| "stack offset underflow".to_string())?;
                if new_d >= 0 || ((-new_d) as u64) < sz {
                    return Err(format!(
                        "push at +0x{:x} writes at rsp{new_d:+} (escapes callee stack frame below rsp0)",
                        line.offset
                    ));
                }
                let off = (-new_d) as u64;
                *max_stack = (*max_stack).max(off);
                let new_eq = sp_step_add(d, new_d, &prev_eq);
                let val = reg.map_or(AcyclicVal::Unknown, |r| st.regs[r as usize].clone());
                needs.push(AcyclicNeed::StackWrite { off, sz: *bytes, eq: new_eq.clone() });
                st.writes.push(StackWriteRec { off, sz: *bytes, eq: new_eq.clone(), val });
                st.regs[RSP as usize] = AcyclicVal::SpOff { delta: new_d, eq: new_eq };
                st.rsp_touched = true;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::PopReg { reg, bytes } => {
                let sz = *bytes as u64;
                let AcyclicVal::SpOff { delta: d, eq: prev_eq } = st.regs[RSP as usize].clone() else {
                    return Err(format!("pop at +0x{:x} with untracked rsp", line.offset));
                };
                if d >= 0 || ((-d) as u64) < sz {
                    return Err(format!(
                        "pop at +0x{:x} reads at rsp{d:+} (outside callee stack frame below rsp0)",
                        line.offset
                    ));
                }
                let off = (-d) as u64;
                *max_stack = (*max_stack).max(off);
                needs.push(AcyclicNeed::StackRead { off, sz: *bytes, eq: prev_eq.clone() });
                let loaded = st.lookup_spill(off, &prev_eq);
                st.regs[*reg as usize] = loaded;
                let new_d = d + sz as i64;
                st.regs[RSP as usize] = if new_d <= 0 {
                    AcyclicVal::SpOff { delta: new_d, eq: sp_step_add(d, new_d, &prev_eq) }
                } else {
                    AcyclicVal::Unknown
                };
                st.rsp_touched = true;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::Leave { bytes } => {
                let sz = *bytes as u64;
                let AcyclicVal::SpOff { delta: d, eq: bp_eq } = st.regs[RBP as usize].clone() else {
                    return Err(format!("leave at +0x{:x} with untracked rbp", line.offset));
                };
                if d >= 0 || ((-d) as u64) < sz {
                    return Err(format!(
                        "leave at +0x{:x} reads at rsp{d:+} (outside callee stack frame below rsp0)",
                        line.offset
                    ));
                }
                let off = (-d) as u64;
                *max_stack = (*max_stack).max(off);
                needs.push(AcyclicNeed::StackRead { off, sz: *bytes, eq: bp_eq.clone() });
                let loaded = st.lookup_spill(off, &bp_eq);
                st.regs[RBP as usize] = loaded;
                let new_d = d + sz as i64;
                st.regs[RSP as usize] = if new_d <= 0 {
                    AcyclicVal::SpOff { delta: new_d, eq: sp_step_add(d, new_d, &bp_eq) }
                } else {
                    AcyclicVal::Unknown
                };
                st.rsp_touched = true;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MovRegReg { dst, src, bytes } => {
                if *bytes == 8 {
                    st.regs[*dst as usize] = st.regs[*src as usize].clone();
                } else {
                    st.regs[*dst as usize] = AcyclicVal::Unknown;
                }
                if *dst == RSP {
                    st.rsp_touched = true;
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MovRegImm { dst } => {
                st.regs[*dst as usize] = AcyclicVal::Unknown;
                if *dst == RSP {
                    st.rsp_touched = true;
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::AluRegImm { op, dst, bytes, imm } => {
                if *op != ALU_CMP && *op != ALU_TEST {
                    if *bytes == 8 {
                        if let AcyclicVal::SpOff { delta: d, eq: prev_eq } = st.regs[*dst as usize].clone() {
                            let next = match *op {
                                ALU_ADD => {
                                    let nd = d.wrapping_add(*imm as i64);
                                    if nd <= 0 {
                                        Some(AcyclicVal::SpOff {
                                            delta: nd,
                                            eq: sp_step_add(d, nd, &prev_eq),
                                        })
                                    } else {
                                        None
                                    }
                                }
                                ALU_SUB => {
                                    let nd = d.wrapping_sub(*imm as i64);
                                    if nd <= 0 {
                                        Some(AcyclicVal::SpOff {
                                            delta: nd,
                                            eq: sp_step_sub(d, nd, &prev_eq),
                                        })
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            };
                            st.regs[*dst as usize] = next.unwrap_or(AcyclicVal::Unknown);
                        } else {
                            st.regs[*dst as usize] = AcyclicVal::Unknown;
                        }
                    } else {
                        st.regs[*dst as usize] = AcyclicVal::Unknown;
                    }
                    if *dst == RSP {
                        st.rsp_touched = true;
                    }
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::AluRegReg { op, dst, .. } => {
                if *op != ALU_CMP && *op != ALU_TEST {
                    st.regs[*dst as usize] = AcyclicVal::Unknown;
                    if *dst == RSP {
                        st.rsp_touched = true;
                    }
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::Lea { dst, bytes, addr } => {
                if *bytes == 8
                    && let Some((d, eq)) = st.resolve_stack(addr)
                    && d <= 0
                {
                    st.regs[*dst as usize] = AcyclicVal::SpOff { delta: d, eq };
                } else {
                    st.regs[*dst as usize] = AcyclicVal::Unknown;
                }
                if *dst == RSP {
                    st.rsp_touched = true;
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MemRead { dst_reg, bytes, addr } => {
                let Some((d, eq)) = st.resolve_stack(addr) else {
                    return Err(format!(
                        "memory read at +0x{:x} is not provably within callee stack frame",
                        line.offset
                    ));
                };
                if d >= 0 || ((-d) as u64) < (*bytes as u64) {
                    return Err(format!(
                        "stack read at +0x{:x} (rsp{d:+}, {bytes}B) escapes callee stack frame below rsp0",
                        line.offset
                    ));
                }
                let off = (-d) as u64;
                *max_stack = (*max_stack).max(off);
                needs.push(AcyclicNeed::StackRead { off, sz: *bytes, eq: eq.clone() });
                if let Some(dst) = dst_reg {
                    st.regs[*dst as usize] = if *bytes == 8 {
                        st.lookup_spill(off, &eq)
                    } else {
                        AcyclicVal::Unknown
                    };
                    if *dst == RSP {
                        st.rsp_touched = true;
                    }
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MemWrite { src_reg, bytes, also_reads, addr } => {
                let Some((d, eq)) = st.resolve_stack(addr) else {
                    return Err(format!(
                        "memory write at +0x{:x} escapes callee stack frame (unbounded pointer store)",
                        line.offset
                    ));
                };
                if d >= 0 || ((-d) as u64) < (*bytes as u64) {
                    return Err(format!(
                        "stack write at +0x{:x} (rsp{d:+}, {bytes}B) escapes callee stack frame below rsp0",
                        line.offset
                    ));
                }
                let off = (-d) as u64;
                *max_stack = (*max_stack).max(off);
                if *also_reads {
                    needs.push(AcyclicNeed::StackRead { off, sz: *bytes, eq: eq.clone() });
                }
                needs.push(AcyclicNeed::StackWrite { off, sz: *bytes, eq: eq.clone() });
                let val = if !*also_reads && *bytes == 8 {
                    src_reg.map_or(AcyclicVal::Unknown, |r| st.regs[r as usize].clone())
                } else {
                    AcyclicVal::Unknown
                };
                st.writes.push(StackWriteRec { off, sz: *bytes, eq, val });
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::PureReg { dst_mask, .. } => {
                for r in 0..16u8 {
                    if (dst_mask & (1u16 << r)) != 0 {
                        st.regs[r as usize] = AcyclicVal::Unknown;
                        if r == RSP {
                            st.rsp_touched = true;
                        }
                    }
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::Ret { .. } => {
                let rsp_eq = match &st.regs[RSP as usize] {
                    AcyclicVal::SpOff { delta: 0, eq } => eq.clone(),
                    AcyclicVal::SpOff { delta: d, .. } => {
                        return Err(format!(
                            "unbalanced rsp at ret (+0x{:x}): rsp = rsp0{d:+} (expected rsp0)",
                            line.offset
                        ));
                    }
                    _ => {
                        return Err(format!(
                            "untracked rsp at ret (+0x{:x}): cannot prove stack balance",
                            line.offset
                        ));
                    }
                };
                let mut saved_proofs = std::array::from_fn(|_| SavedRegProof::Refl);
                for (slot_i, &r) in CALLEE_SAVED.iter().enumerate() {
                    match &st.regs[r as usize] {
                        AcyclicVal::Init(r0) if *r0 == r => {
                            saved_proofs[slot_i] = SavedRegProof::Refl;
                        }
                        AcyclicVal::Restored { saved_reg, read_off, read_eq, hit_eq, skips }
                            if *saved_reg == r =>
                        {
                            saved_proofs[slot_i] = SavedRegProof::Restored {
                                read_off: *read_off,
                                read_eq: read_eq.clone(),
                                hit_eq: hit_eq.clone(),
                                skips: skips.clone(),
                            };
                        }
                        _ => {
                            return Err(format!(
                                "callee-saved register `{}` is clobbered and not restored before ret (+0x{:x})",
                                gpr_name(r),
                                line.offset
                            ));
                        }
                    }
                }
                let writes = st.writes.iter().map(|w| (w.off, w.sz, w.eq.clone())).collect();
                return Ok(AcyclicTree::Return {
                    needs,
                    writes,
                    rsp_touched: st.rsp_touched,
                    rsp_eq,
                    saved_proofs: Box::new(saved_proofs),
                });
            }
            _ => unreachable!("pre-checked in validate_and_build_cfg"),
        }
    }
}

fn emit_skip_chain_top(writes: &[(u64, u8, String)]) -> String {
    let mut expr = "Refl()".to_string();
    for (off, _sz, eq) in writes {
        expr = format!(
            "Foreign::skip_stack_top(v.gpr.rsp, {off}, {eq}, by omega, by omega, {expr})"
        );
    }
    expr
}

fn emit_restore_proof(
    read_off: u64,
    read_eq: &str,
    hit_eq: &str,
    skips: &[(u64, u8, String)],
) -> String {
    let mut inner = format!("Foreign::hit_stack_slot(v.gpr.rsp, {read_off}, {hit_eq})");
    // `skips` is newest-first; build from innermost (oldest skip right above hit) outward to newest!
    for (w_off, _w_sz, w_eq) in skips.iter().rev() {
        if *w_off > read_off {
            inner = format!(
                "Foreign::skip_stack_slot_lo(v.gpr.rsp, {w_off}, {read_off}, {w_eq}, by omega, by omega, {inner})"
            );
        } else {
            inner = format!(
                "Foreign::skip_stack_slot_hi(v.gpr.rsp, {w_off}, {read_off}, {w_eq}, by omega, by omega, {inner})"
            );
        }
    }
    format!("WordKept::at_addr({read_eq}, {inner})")
}

fn emit_only_writes_stack(writes: &[(u64, u8, String)], stack_depth: u64) -> String {
    if writes.is_empty() {
        return "OnlyWrites::refl(allowed, v)".to_string();
    }
    let mut expr = "OnlyWrites::refl(allowed, v)".to_string();
    for (off, _sz, eq) in writes {
        expr = format!(
            "Foreign::only_write_stack(v.gpr.rsp, {stack_depth}, {off}, {expr}, {eq}, by omega, by omega)"
        );
    }
    expr
}

fn wrap_acyclic_needs(needs: &[AcyclicNeed], stack_depth: u64, inner: String) -> String {
    let mut expr = inner;
    for need in needs.iter().rev() {
        let head = match need {
            AcyclicNeed::StackWrite { off, sz, eq } => format!(
                "Foreign::stack_write_ok(v.gpr.rsp, {stack_depth}, {off}, {sz}, stack_room, {eq}, by omega, by omega)"
            ),
            AcyclicNeed::StackRead { off, sz, eq } => format!(
                "Foreign::stack_read_ok(v.gpr.rsp, {stack_depth}, {off}, {sz}, stack_room, {eq}, by omega, by omega)"
            ),
        };
        expr = format!("({head}, {expr})");
    }
    expr
}

fn emit_acyclic_tree(tree: &AcyclicTree, stack_depth: u64) -> String {
    match tree {
        AcyclicTree::Branch { needs, taken, fallthrough } => {
            let t = emit_acyclic_tree(taken, stack_depth);
            let f = emit_acyclic_tree(fallthrough, stack_depth);
            wrap_acyclic_needs(needs, stack_depth, format!("(λ _ => {t}, λ _ => {f})"))
        }
        AcyclicTree::Return { needs, writes, rsp_touched, rsp_eq, saved_proofs } => {
            let ret_addr_eq = format!("Foreign::sp_eq_sp({rsp_eq})");
            let ret_read = if !*rsp_touched {
                "Rights::reading(v.gpr.rsp, 8, g.readable)".to_string()
            } else {
                format!("Foreign::ret_read_ok(v.gpr.rsp, g.readable, {ret_addr_eq})")
            };
            let ret_eq_expr = if writes.is_empty() && !*rsp_touched {
                None
            } else {
                let chain = emit_skip_chain_top(writes);
                if *rsp_touched {
                    Some(format!("WordKept::at_addr({ret_addr_eq}, {chain})"))
                } else {
                    Some(chain)
                }
            };
            let rsp_ret_proof = if !*rsp_touched {
                "Refl()".to_string()
            } else {
                format!("Foreign::sp_ret_rsp({rsp_eq})")
            };
            let all_refl = saved_proofs.iter().all(|p| matches!(p, SavedRegProof::Refl));
            let saved_eq = if all_refl {
                "Refl()".to_string()
            } else {
                let parts: Vec<String> = saved_proofs
                    .iter()
                    .map(|p| match p {
                        SavedRegProof::Refl => "Refl()".to_string(),
                        SavedRegProof::Restored { read_off, read_eq, hit_eq, skips } => {
                            emit_restore_proof(*read_off, read_eq, hit_eq, skips)
                        }
                    })
                    .collect();
                format!("Foreign::saved_eq({})", parts.join(", "))
            };
            let mem_proof = emit_only_writes_stack(writes, stack_depth);
            let body = if let Some(ret_eq) = ret_eq_expr {
                format!(
                    "Foreign::ret_ok(v.returnTo(), {ret_read}, g.lands, {ret_eq}, λ ret_eq => AbiDone(returned = HasReturned(rip = ret_eq, rsp = {rsp_ret_proof}, saved = {saved_eq}, kept = Refl(), up = g.up), memory = {mem_proof}))"
                )
            } else {
                format!(
                    "({ret_read}, (g.lands, AbiDone(returned = HasReturned(rip = Refl(), rsp = {rsp_ret_proof}, saved = {saved_eq}, kept = Refl(), up = g.up), memory = {mem_proof})))"
                )
            };
            wrap_acyclic_needs(needs, stack_depth, body)
        }
    }
}

fn analyze_and_emit_acyclic(
    func: &FuncSymbol,
    decoded: &DecodedFunc,
    cfg: &CfgInfo,
) -> Result<GeneratedProof, String> {
    let mut path_count = 0usize;
    let mut max_stack = 0u64;
    let tree = explore_acyclic(0, AcyclicState::entry(), decoded, cfg, 0, &mut path_count, &mut max_stack)?;

    let ns = sanitize_ident(&func.name);
    let feats_lit = format_features_list(&decoded.required_features);
    let bytes_lit = format_bv_bytes(&func.bytes);
    let term = emit_acyclic_tree(&tree, max_stack);

    let (allowed_def, stack_param, stack_arg, writable_contract) = if max_stack == 0 {
        ("[]".to_string(), String::new(), String::new(), "none".to_string())
    } else {
        (
            format!("[Range::mk(v.gpr.rsp - bv({max_stack}, 64), {max_stack})]"),
            format!("\n            stack_room: own.Writes(Range::mk(v.gpr.rsp - bv({max_stack}, 64), {max_stack})),"),
            ", stack_room".to_string(),
            format!("stack[-{max_stack}..0)"),
        )
    };

    let body = format!(
        r#"    namespace {ns} {{
        fn features → List<Feature> {{ {feats_lit} }}

        fn func_bytes → List<Byte> {{ {bytes_lit} }}

        fn code → Code {{ Foreign::decode_code(func_bytes) }}

        theorem code_bytes: code.bytes() = func_bytes {{ Refl() }}

        theorem code_right: Code::RightWith(features, code) {{
            Code::decoded_with(features, code, Refl(), λ _ _ => Refl(), λ _ _ => Refl())
        }}

        theorem works(
            own: Rights,
            sound: Rights::Sound(own.using(features)),
            base: Linear,
            placed: Code::Placed(own.using(features), base, code),
            v: x86::Thread::View::View,
            g: Called(own.using(features), v),
            at_base: v.rip = base,{stack_param}
        ): x86::Thread::Steps::Eventually(own.using(features), AbiDone({allowed_def}, v), v) {{
            let mine := own.using(features);
            let allowed: List<Range> := {allowed_def};
            let p := Program(sound = sound, right = code_right, placed = placed);
            have here: v.rip = base + bv(0, 64) := at_base.trans(Linear::plus_zero(base).symm);
            Program::run(own := mine, base := base, lines := code, p, [], AbiDone(allowed, v), 0, v, here, λ _ => {term})
        }}

        theorem works_one_thread(
            {{ n: ℕ }}, cfg: Config(n), own: Rights,
            sound: Rights::Sound(own.using(features)),
            base: Linear,
            placed: Code::Placed(own.using(features), base, code),
            run: Lts::Run<_, _>(Step::machine(Isa::x86Isa, cfg)),
            calm: Undisturbed(_, Isa::x86Isa, cfg, own.using(features), run),
            t: ℕ, h: Home(n), v: x86::Thread::View::View,
            runs: calm.runs(t) = Some(h),
            ready': run.state(t).processors.get(h.processor).status = Status::ready,
            shows: Shows(_, cfg, own.using(features), run.state(t), h, v),
            g: Called(own.using(features), v),
            at_base: v.rip = base,{stack_param}
        ): Arrives(_, cfg, own.using(features), run, calm, AbiDone({allowed_def}, v), t) {{
            one_thread(cfg, own.using(features), run, calm, AbiDone({allowed_def}, v), t, h, v, runs, ready', shows, works(own, sound, base, placed, v, g, at_base{stack_arg}))
        }}
    }}"#
    );

    Ok(GeneratedProof {
        class: AuditClass::Acyclic,
        terminates: true,
        properties: vec![
            "decoding (Intel + AMD)".into(),
            "memory safety".into(),
            "System V ABI + callee-saved + DF=0".into(),
            format!("write-frame ({writable_contract})"),
            "termination".into(),
            "multicore soundness (X86Machine)".into(),
        ],
        stack_depth: max_stack as usize,
        writable_contract,
        theorem_names: vec![
            format!("ForeignAudit::{ns}::code_bytes"),
            format!("ForeignAudit::{ns}::code_right"),
            format!("ForeignAudit::{ns}::works"),
            format!("ForeignAudit::{ns}::works_one_thread"),
        ],
        body_in_namespace: body,
    })
}

// ============================================================================
// Class C: Pure-register loops (arbitrary CFG, single or multi-cutpoint)
// ============================================================================

fn emit_pure_loop_segment(
    start_idx: usize,
    is_cutpoint_start: bool,
    decoded: &DecodedFunc,
    cfg: &CfgInfo,
    cutpoints: &[u64],
    up_expr: &str,
    depth: usize,
) -> Result<String, String> {
    if depth > MAX_PATH_DEPTH {
        return Err("pure-loop segment exceeds depth limit".into());
    }
    let mut idx = start_idx;
    let mut stepped = false;
    loop {
        let line = &decoded.lines[idx];
        if stepped && let Some(cp_pos) = cutpoints.iter().position(|&c| c == line.offset) {
            let inv_ctor = format!("mk_at_{cp_pos}(v, base, {up_expr})");
            return Ok(format!("Inr({})", wrap_sum_inj(cp_pos, cutpoints.len(), &inv_ctor)));
        }
        stepped = true;
        match &line.op {
            InsnOp::Ret { .. } => {
                return Ok(format!(
                    "(Rights::reading(v.gpr.rsp, 8, g.readable), (g.lands, Inl(AbiDone(returned = HasReturned(rip = Refl(), rsp = Refl(), saved = Refl(), kept = Refl(), up = {up_expr}), memory = OnlyWrites::refl([], v)))))"
                ));
            }
            InsnOp::JmpRel { disp } => {
                let target = line.jump_target(*disp);
                if let Some(cp_pos) = cutpoints.iter().position(|&c| c == target) {
                    let inv_ctor = format!("mk_at_{cp_pos}(v, base, {up_expr})");
                    return Ok(format!("Inr({})", wrap_sum_inj(cp_pos, cutpoints.len(), &inv_ctor)));
                }
                idx = cfg.off_to_idx[&target];
            }
            InsnOp::JccRel { disp, .. } => {
                let t_off = line.jump_target(*disp);
                let f_off = line.next_offset();
                let t_expr = if let Some(cp_pos) = cutpoints.iter().position(|&c| c == t_off) {
                    let inv_ctor = format!("mk_at_{cp_pos}(v, base, {up_expr})");
                    format!("Inr({})", wrap_sum_inj(cp_pos, cutpoints.len(), &inv_ctor))
                } else {
                    emit_pure_loop_segment(
                        cfg.off_to_idx[&t_off],
                        false,
                        decoded,
                        cfg,
                        cutpoints,
                        up_expr,
                        depth + 1,
                    )?
                };
                let f_expr = if let Some(cp_pos) = cutpoints.iter().position(|&c| c == f_off) {
                    let inv_ctor = format!("mk_at_{cp_pos}(v, base, {up_expr})");
                    format!("Inr({})", wrap_sum_inj(cp_pos, cutpoints.len(), &inv_ctor))
                } else {
                    emit_pure_loop_segment(
                        cfg.off_to_idx[&f_off],
                        false,
                        decoded,
                        cfg,
                        cutpoints,
                        up_expr,
                        depth + 1,
                    )?
                };
                let _ = is_cutpoint_start;
                return Ok(format!("(λ _ => {t_expr}, λ _ => {f_expr})"));
            }
            _ => {
                let next_off = line.next_offset();
                if let Some(cp_pos) = cutpoints.iter().position(|&c| c == next_off) {
                    let inv_ctor = format!("mk_at_{cp_pos}(v, base, {up_expr})");
                    return Ok(format!("Inr({})", wrap_sum_inj(cp_pos, cutpoints.len(), &inv_ctor)));
                }
                idx = cfg.off_to_idx[&next_off];
            }
        }
    }
}

fn wrap_sum_inj(idx: usize, total: usize, inner: &str) -> String {
    if total == 1 {
        return inner.to_string();
    }
    if idx + 1 == total {
        let mut s = inner.to_string();
        for _ in 0..idx {
            s = format!("Inr({s})");
        }
        s
    } else {
        let mut s = format!("Inl({inner})");
        for _ in 0..idx {
            s = format!("Inr({s})");
        }
        s
    }
}

fn format_state_fn(fn_name: &str, cp_off: u64, regs: &[u8]) -> String {
    if regs.is_empty() {
        format!(
            "fn {fn_name}(v0: x86::Thread::View::View, base: Linear, f: Flags) → x86::Thread::View::View {{ v0 with {{ flags = f, rip = base + bv({cp_off}, 64) }} }}"
        )
    } else {
        let params: Vec<String> = regs.iter().map(|&r| format!("r_{}", gpr_name(r))).collect();
        let updates: Vec<String> = regs
            .iter()
            .map(|&r| format!("{} = r_{}", gpr_name(r), gpr_name(r)))
            .collect();
        format!(
            "fn {fn_name}(v0: x86::Thread::View::View, base: Linear, {}: Bits(64), f: Flags) → x86::Thread::View::View {{ v0 with {{ gpr = v0.gpr with {{ {} }}, flags = f, rip = base + bv({cp_off}, 64) }} }}",
            params.join(", "),
            updates.join(", ")
        )
    }
}

fn format_at_record(rec_name: &str, state_fn: &str, regs: &[u8]) -> String {
    let mut fields = String::new();
    for &r in regs {
        let _ = writeln!(fields, "            r_{}: Bits(64),", gpr_name(r));
    }
    let call_args = if regs.is_empty() {
        "v0, base, flags".to_string()
    } else {
        let r_args: Vec<String> = regs.iter().map(|&r| format!("r_{}", gpr_name(r))).collect();
        format!("v0, base, {}, flags", r_args.join(", "))
    };
    format!(
        "        record {rec_name}(v0: x86::Thread::View::View, base: Linear, w: x86::Thread::View::View) {{\n{fields}            flags: Flags,\n            at: {state_fn}({call_args}) = w,\n            up: flags.df = false,\n        }}"
    )
}

fn format_mk_at_theorem(thm_name: &str, rec_name: &str, state_fn: &str, regs: &[u8]) -> String {
    if regs.is_empty() {
        format!(
            "        theorem {thm_name}(\n            v0: x86::Thread::View::View, base: Linear, {{ f: Flags }},\n            up: f.df = false,\n        ): {rec_name}(v0, base, {state_fn}(v0, base, f)) {{\n            {rec_name}(flags = f, at = Refl(), up = up)\n        }}"
        )
    } else {
        let r_names: Vec<String> = regs.iter().map(|&r| format!("r_{}", gpr_name(r))).collect();
        let r_assigns: Vec<String> = r_names.iter().map(|n| format!("{n} = {n}")).collect();
        format!(
            "        theorem {thm_name}(\n            v0: x86::Thread::View::View, base: Linear, {{ {}: Bits(64) }}, {{ f: Flags }},\n            up: f.df = false,\n        ): {rec_name}(v0, base, {state_fn}(v0, base, {}, f)) {{\n            {rec_name}({}, flags = f, at = Refl(), up = up)\n        }}",
            r_names.join(", "),
            r_names.join(", "),
            r_assigns.join(", "),
        )
    }
}

fn analyze_and_emit_pure_loop(
    func: &FuncSymbol,
    decoded: &DecodedFunc,
    cfg: &CfgInfo,
) -> Result<GeneratedProof, String> {
    if cfg.touched_regs.contains(&RSP) {
        return Err("looping function modifies `rsp` outside recognized stack/buffer pattern".into());
    }
    for &r in &CALLEE_SAVED {
        if cfg.touched_regs.contains(&r) {
            return Err(format!(
                "looping function modifies callee-saved register `{}` without recognized restore",
                gpr_name(r)
            ));
        }
    }

    let touched_caller: Vec<u8> = cfg.touched_regs.iter().copied().collect();
    let cutpoints: Vec<u64> = cfg.loop_heads.iter().copied().collect();
    let stops_lit = format!(
        "[{}]",
        cutpoints.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(", ")
    );

    let ns = sanitize_ident(&func.name);
    let feats_lit = format_features_list(&decoded.required_features);
    let bytes_lit = format_bv_bytes(&func.bytes);

    let mut defs = String::new();
    for (i, &cp) in cutpoints.iter().enumerate() {
        let _ = writeln!(defs, "        {}", format_state_fn(&format!("state_{i}"), cp, &touched_caller));
        let _ = writeln!(defs, "{}", format_at_record(&format!("At_{i}"), &format!("state_{i}"), &touched_caller));
        let _ = writeln!(
            defs,
            "{}",
            format_mk_at_theorem(&format!("mk_at_{i}"), &format!("At_{i}"), &format!("state_{i}"), &touched_caller)
        );
    }
    let inv_type = if cutpoints.len() == 1 {
        "At_0(v0, base, w)".to_string()
    } else {
        (0..cutpoints.len())
            .map(|i| format!("At_{i}(v0, base, w)"))
            .collect::<Vec<_>>()
            .join(" ∨ ")
    };
    let _ = writeln!(defs, "        fn Inv(v0: x86::Thread::View::View, base: Linear, w: x86::Thread::View::View) → Sort {{ {inv_type} }}");

    // Build step_body matching Inv(v, base, w) -> Progress(...)
    let mut arms = Vec::new();
    for (i, &cp) in cutpoints.iter().enumerate() {
        let cp_idx = cfg.off_to_idx[&cp];
        let seg = emit_pure_loop_segment(cp_idx, true, decoded, cfg, &cutpoints, "inv.up", 0)?;
        let state_call = if touched_caller.is_empty() {
            format!("state_{i}(v, base, inv.flags)")
        } else {
            let args: Vec<String> = touched_caller
                .iter()
                .map(|&r| format!("inv.r_{}", gpr_name(r)))
                .collect();
            format!("state_{i}(v, base, {}, inv.flags)", args.join(", "))
        };
        arms.push(format!(
            "Progress::along(own := mine, P := λ u => AbiDone([], v, u) ∨ Inv(v, base, u), inv.at, Progress::program_run(own := mine, base := base, lines := code, p, {stops_lit}, λ u => AbiDone([], v, u) ∨ Inv(v, base, u), {cp}, {state_call}, Refl(), Refl(), λ _ => {seg}))"
        ));
    }

    let step_fn_body = if arms.len() == 1 {
        format!("λ w inv => {}", arms[0])
    } else {
        fn build_sum_match(arms: &[String], depth: usize) -> String {
            if arms.len() == 1 {
                format!("{{ let inv := h_{depth}; {} }}", arms[0])
            } else {
                let rest = build_sum_match(&arms[1..], depth + 1);
                format!(
                    "match h_{depth} {{ Inl(inv) => {}, Inr(h_{}) => {rest} }}",
                    arms[0],
                    depth + 1
                )
            }
        }
        format!("λ w h_0 => {}", build_sum_match(&arms, 0))
    };

    // If offset 0 is itself a cutpoint (e.g. `pause; jmp -4`), entry `v` already satisfies `Inv`.
    let safe_body = if let Some(cp0_pos) = cutpoints.iter().position(|&c| c == 0) {
        let init_fields = if touched_caller.is_empty() {
            "flags = v.flags, at = cong_fn(λ (a: Linear) => v with { rip = a }, here.symm), up = g.up".to_string()
        } else {
            let r_inits: Vec<String> = touched_caller
                .iter()
                .map(|&r| format!("r_{} = v.gpr.{}", gpr_name(r), gpr_name(r)))
                .collect();
            format!(
                "{}, flags = v.flags, at = cong_fn(λ (a: Linear) => v with {{ rip = a }}, here.symm), up = g.up",
                r_inits.join(", ")
            )
        };
        let init_inv = wrap_sum_inj(cp0_pos, cutpoints.len(), &format!("At_{cp0_pos}({init_fields})"));
        format!(
            r#"            x86::Thread::Foreign::Safe::induct(own := mine, Inv(v, base), AbiDone([], v), {step_fn_body}, k, v, {init_inv})"#
        )
    } else {
        let entry_seg = emit_pure_loop_segment(0, false, decoded, cfg, &cutpoints, "g.up", 0)?;
        format!(
            r#"            let first := Program::run(own := mine, base := base, lines := code, p, {stops_lit}, λ u => AbiDone([], v, u) ∨ Inv(v, base, u), 0, v, here, λ _ => {entry_seg});
            let step: (w: x86::Thread::View::View) → Inv(v, base, w) → Progress(mine, λ u => AbiDone([], v, u) ∨ Inv(v, base, u), w) := {step_fn_body};
            x86::Thread::Foreign::Safe::then(own := mine, P := λ u => AbiDone([], v, u) ∨ Inv(v, base, u), Q := AbiDone([], v), v := v, first, λ w0 res k' => match res {{
                Inl(done) => x86::Thread::Foreign::Safe::now(k', w0, done),
                Inr(inv0) => x86::Thread::Foreign::Safe::induct(own := mine, Inv(v, base), AbiDone([], v), step, k', w0, inv0),
            }}, k)"#
        )
    };

    let body = format!(
        r#"    namespace {ns} {{
        fn features → List<Feature> {{ {feats_lit} }}

        fn func_bytes → List<Byte> {{ {bytes_lit} }}

        fn code → Code {{ Foreign::decode_code(func_bytes) }}

        theorem code_bytes: code.bytes() = func_bytes {{ Refl() }}

        theorem code_right: Code::RightWith(features, code) {{
            Code::decoded_with(features, code, Refl(), λ _ _ => Refl(), λ _ _ => Refl())
        }}

{defs}
        theorem safe(
            own: Rights,
            sound: Rights::Sound(own.using(features)),
            base: Linear,
            placed: Code::Placed(own.using(features), base, code),
            k: ℕ, v: x86::Thread::View::View,
            g: Called(own.using(features), v),
            at_base: v.rip = base,
        ): x86::Thread::Foreign::Safe(own.using(features), AbiDone([], v), k, v) {{
            let mine := own.using(features);
            let p := Program(sound = sound, right = code_right, placed = placed);
            have here: v.rip = base + bv(0, 64) := at_base.trans(Linear::plus_zero(base).symm);
{safe_body}
        }}

        theorem safe_one_thread(
            {{ n: ℕ }}, cfg: Config(n), own: Rights,
            sound: Rights::Sound(own.using(features)),
            base: Linear,
            placed: Code::Placed(own.using(features), base, code),
            run: Lts::Run<_, _>(Step::machine(Isa::x86Isa, cfg)),
            calm: Undisturbed(_, Isa::x86Isa, cfg, own.using(features), run),
            k, t: ℕ, h: Home(n), v: x86::Thread::View::View,
            runs: calm.runs(t) = Some(h),
            ready': run.state(t).processors.get(h.processor).status = Status::ready,
            shows: Shows(_, cfg, own.using(features), run.state(t), h, v),
            g: Called(own.using(features), v),
            at_base: v.rip = base,
        ): SafeFor(_, cfg, own.using(features), run, calm, k, AbiDone([], v), t) {{
            x86::Thread::Foreign::Safe::one_thread(cfg, own.using(features), run, calm, k, AbiDone([], v), t, h, v, runs, ready', shows, safe(own, sound, base, placed, k, v, g, at_base))
        }}
    }}"#
    );

    Ok(GeneratedProof {
        class: AuditClass::PureLoop,
        terminates: false,
        properties: vec![
            "decoding (Intel + AMD)".into(),
            "unbounded partial memory safety (∀ k)".into(),
            "System V ABI + callee-saved + DF=0".into(),
            "write-frame (none)".into(),
            "multicore soundness (X86Machine)".into(),
        ],
        stack_depth: 0,
        writable_contract: "none".into(),
        theorem_names: vec![
            format!("ForeignAudit::{ns}::code_bytes"),
            format!("ForeignAudit::{ns}::code_right"),
            format!("ForeignAudit::{ns}::safe"),
            format!("ForeignAudit::{ns}::safe_one_thread"),
        ],
        body_in_namespace: body,
    })
}

// ============================================================================
// Class D: Bounded pointer-walk buffer loops (read-only & mutating, stride 1/2)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EndHow {
    Lea { scale: u8 }, // `lea end, [base + len*scale]`
    AddComm,           // `add len, base` (scale = 1)
    AddDirect,         // `add base_copy, len` (scale = 1)
}

#[derive(Clone, Debug)]
struct BufLoopShape {
    head_off: u64,
    base_reg: u8,
    len_reg: u8,
    ptr_reg: u8,
    end_reg: u8,
    elem_sz: u8,
    stride: usize,
    writable: bool,
    end_how: EndHow,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum LoopFlag {
    None,
    TestLen,
    AndLen1 { bytes: u8 },
    CmpPtrEnd { step_elems: usize, reversed: bool },
}

#[derive(Clone, Debug)]
enum BufNeed {
    Read { idx_expr: String, addr_eq: String },
    Write { idx_expr: String, addr_eq: String },
    ReadFromWrites { idx_expr: String, addr_eq: String },
}

/// Detect a pointer-walk buffer loop with single header `head_off`, recovering
/// `(base_reg, len_reg, ptr_reg, end_reg, elem_sz, stride, writable, end_how)`.
fn detect_buf_loop(decoded: &DecodedFunc, cfg: &CfgInfo) -> Result<BufLoopShape, String> {
    if cfg.loop_heads.len() != 1 {
        return Err("memory-accessing loop has multiple loop headers (only single-loop buffer scans are automated)".into());
    }
    if cfg.touched_regs.contains(&RSP) {
        return Err("buffer loop modifies `rsp` (stack-spilling buffer loops are not yet automated)".into());
    }
    for &r in &CALLEE_SAVED {
        if cfg.touched_regs.contains(&r) {
            return Err(format!(
                "buffer loop modifies callee-saved register `{}` without recognized restore",
                gpr_name(r)
            ));
        }
    }
    let head_off = *cfg.loop_heads.iter().next().unwrap();

    // 1. Scan prologue instructions before `head_off` to find `end_reg` computation:
    //    either `lea end, [base + len*scale]` (disp=0) or `add len, base` (64-bit).
    let mut end_cand: Option<(u8, u8, u8, u8, EndHow)> = None; // (base, len, end, scale, how)
    for line in &decoded.lines {
        if line.offset >= head_off {
            break;
        }
        match &line.op {
            InsnOp::Lea { dst, bytes: 8, addr }
                if addr.is_flat_64()
                    && addr.disp == 0
                    && addr.base.is_some()
                    && addr.idx.is_some() =>
            {
                let b = addr.base.unwrap();
                let l = addr.idx.unwrap();
                if b != l && matches!(addr.scale, 1 | 2 | 4 | 8) {
                    end_cand = Some((b, l, *dst, addr.scale, EndHow::Lea { scale: addr.scale }));
                }
            }
            InsnOp::AluRegReg { op: ALU_ADD, dst, src, bytes: 8 } if dst != src => {
                // e.g. `add rsi, rdi` (`c_sum_u8`): if `src` is rdi (7) and `dst` is rsi (6),
                // `base = src`, `len = dst`, `end = dst` (`n + base`).
                if end_cand.is_none() {
                    if *src == 7 && *dst == 6 {
                        end_cand = Some((*src, *dst, *dst, 1, EndHow::AddComm));
                    } else if *dst == 7 && *src == 6 {
                        end_cand = Some((*dst, *src, *dst, 1, EndHow::AddDirect));
                    }
                }
            }
            _ => {}
        }
    }
    let Some((base_reg, len_reg, end_reg, elem_sz, end_how)) = end_cand else {
        return Err("could not identify bounded buffer `(base, len, end)` setup before loop header".into());
    };

    // 2. Trace straight-line loop body starting at `head_off` to find `ptr_reg`, `stride`, `writable`.
    let mut ptr_reg = base_reg;
    let mut step_bytes: Option<u64> = None;
    let mut writable = false;
    let mut idx = cfg.off_to_idx[&head_off];
    let mut visited = BTreeSet::new();
    let mut found_backedge = false;

    while visited.insert(idx) {
        let line = &decoded.lines[idx];
        match &line.op {
            InsnOp::Nop => {
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MemRead { bytes, addr, .. } => {
                if *bytes != elem_sz || addr.idx.is_some() || addr.base != Some(ptr_reg) {
                    return Err(format!(
                        "loop read at +0x{:x} does not match element size {elem_sz}B on pointer `{}`",
                        line.offset,
                        gpr_name(ptr_reg)
                    ));
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MemWrite { bytes, addr, .. } => {
                if *bytes != elem_sz || addr.idx.is_some() || addr.base != Some(ptr_reg) {
                    return Err(format!(
                        "loop write at +0x{:x} does not match element size {elem_sz}B on pointer `{}`",
                        line.offset,
                        gpr_name(ptr_reg)
                    ));
                }
                writable = true;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::AluRegImm { op: ALU_ADD, dst, bytes: 8, imm } if *dst == ptr_reg => {
                step_bytes = Some(step_bytes.unwrap_or(0) + *imm);
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::JccRel { cond, disp } => {
                let target = line.jump_target(*disp);
                if target == head_off && *cond == COND_NOT_EQUAL {
                    found_backedge = true;
                    break;
                }
                return Err(format!(
                    "unsupported branch inside buffer loop body at +0x{:x}",
                    line.offset
                ));
            }
            InsnOp::JmpRel { disp } => {
                idx = cfg.off_to_idx[&line.jump_target(*disp)];
            }
            InsnOp::MovRegReg { dst, src, bytes: 8 } if *src == ptr_reg => {
                ptr_reg = *dst;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::Ret { .. } => {
                return Err("buffer loop body reaches `ret` before back-edge".into());
            }
            _ => {
                idx = cfg.off_to_idx[&line.next_offset()];
            }
        }
    }

    if !found_backedge {
        return Err("buffer loop body does not end with conditional back-edge to loop header".into());
    }
    let Some(sb) = step_bytes else {
        return Err("buffer loop does not advance pointer register by constant stride".into());
    };
    if sb == 0 || sb % (elem_sz as u64) != 0 {
        return Err(format!(
            "buffer loop step {sb}B is not a positive multiple of element size {elem_sz}B"
        ));
    }
    let stride = (sb / (elem_sz as u64)) as usize;
    if stride == 0 || stride > 4 {
        return Err(format!("buffer loop stride {stride} exceeds supported unroll factor (1..=4)"));
    }

    Ok(BufLoopShape {
        head_off,
        base_reg,
        len_reg,
        ptr_reg,
        end_reg,
        elem_sz,
        stride,
        writable,
        end_how,
    })
}

fn buf_elem_addr_eq(
    base_expr: &str,
    elem_sz: u8,
    i_expr: &str,
    add_bytes: i64,
    disp: i64,
    in_loop: bool,
) -> Result<(usize, String), String> {
    let total = add_bytes + disp;
    if total < 0 || !(total as u64).is_multiple_of(elem_sz as u64) {
        return Err(format!(
            "buffer access byte offset {total} is not a non-negative multiple of element size {elem_sz}"
        ));
    }
    let d = (total as u64 / elem_sz as u64) as usize;
    if in_loop {
        if add_bytes == 0 && disp == 0 {
            Ok((d, "Refl()".to_string()))
        } else if add_bytes == 0 && disp > 0 {
            Ok((d, format!("Foreign::ptr_step_eq({base_expr}, {elem_sz}, {i_expr}, {d})")))
        } else if add_bytes > 0 && disp == 0 {
            let s = (add_bytes as u64 / elem_sz as u64) as usize;
            Ok((d, format!("Foreign::ptr_step_eq({base_expr}, {elem_sz}, {i_expr}, {s})")))
        } else if add_bytes > 0 && disp != 0 {
            let s = (add_bytes as u64 / elem_sz as u64) as usize;
            let disp_u64 = disp as u64;
            Ok((
                d,
                format!(
                    "Foreign::ptr_step_disp_eq({base_expr}, {elem_sz}, {i_expr}, {s}, {d}, bv(0x{disp_u64:X}, 64), by bv_decide)"
                ),
            ))
        } else {
            Err("unsupported negative pointer step in buffer loop".into())
        }
    } else {
        // Prologue: `i = 0`, `ptr` starts at `base` (not `base + bv(0, 64)`!).
        if add_bytes == 0 && disp == 0 {
            Ok((0, format!("Foreign::base_plus_zero({base_expr})")))
        } else if add_bytes > 0 && disp == 0 {
            // `base + bv(elem_sz * d, 64)` reduces definitionally when `d == 1` or via `by bv_decide`.
            Ok((d, "by bv_decide".to_string()))
        } else {
            Ok((d, "by bv_decide".to_string()))
        }
    }
}

fn emit_buf_needs(
    needs: &[BufNeed],
    base_expr: &str,
    len_expr: &str,
    elem_sz: u8,
    inner: String,
) -> String {
    let mut expr = inner;
    for need in needs.iter().rev() {
        let head = match need {
            BufNeed::Read { idx_expr, addr_eq } => format!(
                "Foreign::buf_read_ok({base_expr}, {elem_sz}, {len_expr}, {idx_expr}, buf_room, {addr_eq}, by omega)"
            ),
            BufNeed::ReadFromWrites { idx_expr, addr_eq } => format!(
                "Foreign::buf_read_from_writes_ok({base_expr}, {elem_sz}, {len_expr}, {idx_expr}, buf_room, {addr_eq}, by omega)"
            ),
            BufNeed::Write { idx_expr, addr_eq } => format!(
                "Foreign::buf_write_ok({base_expr}, {elem_sz}, {len_expr}, {idx_expr}, buf_room, {addr_eq}, by omega)"
            ),
        };
        expr = format!("({head}, {expr})");
    }
    expr
}

fn emit_buf_only_writes(
    base_ow: &str,
    writes: &[(String, String)], // (idx_expr, addr_eq)
    base_expr: &str,
    len_expr: &str,
    elem_sz: u8,
) -> String {
    let mut expr = base_ow.to_string();
    for (idx_expr, addr_eq) in writes {
        expr = format!(
            "Foreign::only_write_buf_0({base_expr}, {elem_sz}, {len_expr}, {idx_expr}, {expr}, {addr_eq}, by omega)"
        );
    }
    expr
}

fn emit_end_eq_expr(shape: &BufLoopShape, base_expr: &str, len_raw: &str) -> String {
    match shape.end_how {
        EndHow::Lea { scale } => {
            let scaled = match scale {
                1 => "Foreign::scaled_x1",
                2 => "Foreign::scaled_x2",
                4 => "Foreign::scaled_x4",
                _ => "Foreign::scaled_x8",
            };
            format!("cong_fn(λ (x: Bits(64)) => {base_expr} + x, {scaled}({len_raw}))")
        }
        EndHow::AddComm => format!("Foreign::add_comm_scaled_1({base_expr}, {len_raw})"),
        EndHow::AddDirect => format!("cong_fn(λ (x: Bits(64)) => {base_expr} + x, Foreign::scaled_x1({len_raw}))"),
    }
}

fn analyze_and_emit_buffer_loop(
    func: &FuncSymbol,
    decoded: &DecodedFunc,
    cfg: &CfgInfo,
) -> Result<GeneratedProof, String> {
    let shape = detect_buf_loop(decoded, cfg)?;
    let base_name = gpr_name(shape.base_reg);
    let len_name = gpr_name(shape.len_reg);
    let ptr_name = gpr_name(shape.ptr_reg);
    let end_name = gpr_name(shape.end_reg);
    let elem_sz = shape.elem_sz;
    let stride = shape.stride;
    let base_expr = format!("v.gpr.{base_name}");
    let len_raw = format!("v.gpr.{len_name}");
    let len_expr = format!("v.gpr.{len_name}.to_nat()");

    // Free caller-saved registers tracked in `state_at` (all touched regs except ptr_reg & end_reg).
    let free_regs: Vec<u8> = cfg
        .touched_regs
        .iter()
        .copied()
        .filter(|&r| r != shape.ptr_reg && r != shape.end_reg)
        .collect();

    // 1. Verify the loop body (`head_off` -> `jne head_off` -> `ret`) and synthesize its proof term!
    let mut loop_needs = Vec::new();
    let mut loop_writes: Vec<(String, String)> = Vec::new();
    let mut ptr_add_bytes: i64 = 0;
    let mut last_flag = LoopFlag::None;
    let mut idx = cfg.off_to_idx[&shape.head_off];
    let mut loop_visited = BTreeSet::new();
    let mut cmp_reversed = false;
    let mut exit_idx = None;

    while loop_visited.insert(idx) {
        let line = &decoded.lines[idx];
        match &line.op {
            InsnOp::Nop => {
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MemRead { addr, .. } => {
                let (d, addr_eq) = buf_elem_addr_eq(
                    &base_expr,
                    elem_sz,
                    "i",
                    ptr_add_bytes,
                    addr.disp as i64,
                    true,
                )?;
                if d >= stride {
                    return Err(format!(
                        "buffer loop read at +0x{:x} accesses element `i + {d}` >= stride `{stride}` (out of bounds)",
                        line.offset
                    ));
                }
                let idx_expr = if d == 0 { "i".to_string() } else { format!("i + {d}") };
                loop_needs.push(if shape.writable {
                    BufNeed::ReadFromWrites { idx_expr, addr_eq }
                } else {
                    BufNeed::Read { idx_expr, addr_eq }
                });
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::MemWrite { also_reads, addr, .. } => {
                let (d, addr_eq) = buf_elem_addr_eq(
                    &base_expr,
                    elem_sz,
                    "i",
                    ptr_add_bytes,
                    addr.disp as i64,
                    true,
                )?;
                if d >= stride {
                    return Err(format!(
                        "buffer loop write at +0x{:x} accesses element `i + {d}` >= stride `{stride}` (out of bounds)",
                        line.offset
                    ));
                }
                let idx_expr = if d == 0 { "i".to_string() } else { format!("i + {d}") };
                if *also_reads {
                    loop_needs.push(BufNeed::ReadFromWrites {
                        idx_expr: idx_expr.clone(),
                        addr_eq: addr_eq.clone(),
                    });
                }
                loop_needs.push(BufNeed::Write {
                    idx_expr: idx_expr.clone(),
                    addr_eq: addr_eq.clone(),
                });
                loop_writes.push((idx_expr, addr_eq));
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::AluRegImm { op: ALU_ADD, dst, bytes: 8, imm } if *dst == shape.ptr_reg => {
                ptr_add_bytes += *imm as i64;
                last_flag = LoopFlag::None;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::AluRegReg { op: ALU_CMP, dst, src, bytes: 8 } => {
                if *dst == shape.ptr_reg && *src == shape.end_reg {
                    last_flag = LoopFlag::CmpPtrEnd {
                        step_elems: (ptr_add_bytes / elem_sz as i64) as usize,
                        reversed: false,
                    };
                } else if *dst == shape.end_reg && *src == shape.ptr_reg {
                    last_flag = LoopFlag::CmpPtrEnd {
                        step_elems: (ptr_add_bytes / elem_sz as i64) as usize,
                        reversed: true,
                    };
                } else {
                    last_flag = LoopFlag::None;
                }
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::JccRel { cond: COND_NOT_EQUAL, disp }
                if line.jump_target(*disp) == shape.head_off =>
            {
                let LoopFlag::CmpPtrEnd { step_elems, reversed } = last_flag else {
                    return Err(format!(
                        "loop back-edge at +0x{:x} is not preceded by `cmp ptr, end`",
                        line.offset
                    ));
                };
                if step_elems != stride {
                    return Err(format!(
                        "loop pointer step ({step_elems}) does not match detected stride ({stride})"
                    ));
                }
                cmp_reversed = reversed;
                exit_idx = Some(cfg.off_to_idx[&line.next_offset()]);
                break;
            }
            InsnOp::JmpRel { disp } => {
                idx = cfg.off_to_idx[&line.jump_target(*disp)];
            }
            InsnOp::AluRegImm { dst, .. }
            | InsnOp::AluRegReg { dst, .. }
            | InsnOp::MovRegReg { dst, .. }
            | InsnOp::MovRegImm { dst, .. }
            | InsnOp::Lea { dst, .. } => {
                if *dst == shape.ptr_reg || *dst == shape.end_reg {
                    return Err(format!(
                        "loop body overwrites pointer/end register `{}` unexpectedly at +0x{:x}",
                        gpr_name(*dst),
                        line.offset
                    ));
                }
                last_flag = LoopFlag::None;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            InsnOp::PureReg { dst_mask, .. } => {
                if (dst_mask & (1 << shape.ptr_reg)) != 0 || (dst_mask & (1 << shape.end_reg)) != 0 {
                    return Err(format!(
                        "loop body clobbers pointer/end register at +0x{:x}",
                        line.offset
                    ));
                }
                last_flag = LoopFlag::None;
                idx = cfg.off_to_idx[&line.next_offset()];
            }
            _ => {
                return Err(format!(
                    "unsupported instruction inside buffer loop body at +0x{:x}",
                    line.offset
                ));
            }
        }
    }

    // Verify fallthrough after `jne head_off` goes directly (via pure/nop ops) to `ret`.
    let Some(mut e_idx) = exit_idx else {
        return Err("buffer loop missing exit fallthrough".into());
    };
    let mut exit_steps = 0usize;
    loop {
        if exit_steps > 32 {
            return Err("buffer loop exit path too long".into());
        }
        exit_steps += 1;
        let line = &decoded.lines[e_idx];
        match &line.op {
            InsnOp::Ret { .. } => break,
            InsnOp::Nop => e_idx = cfg.off_to_idx[&line.next_offset()],
            InsnOp::JmpRel { disp } => e_idx = cfg.off_to_idx[&line.jump_target(*disp)],
            InsnOp::MovRegReg { .. } | InsnOp::MovRegImm { .. } | InsnOp::PureReg { .. } => {
                e_idx = cfg.off_to_idx[&line.next_offset()];
            }
            _ => {
                return Err(format!(
                    "unsupported instruction on buffer loop exit path at +0x{:x}",
                    line.offset
                ));
            }
        }
    }

    // 2. Symbolically trace the prologue (from offset 0 to `head_off` or early `ret`)!
    #[derive(Clone, Debug)]
    struct ProlState {
        has_pos: bool,
        parity: Option<u8>, // Some(0) = even, Some(1) = odd
        end_ready: bool,
        ptr_elems: usize, // 0 before peel, 1 after 1-element peel
        writes: Vec<(String, String)>,
        last_flag: LoopFlag,
    }

    struct ProlCtx<'a> {
        decoded: &'a DecodedFunc,
        cfg: &'a CfgInfo,
        shape: &'a BufLoopShape,
        free_regs: &'a [u8],
        base_expr: &'a str,
        len_raw: &'a str,
        len_expr: &'a str,
    }

    fn explore_prologue(
        ctx: &ProlCtx<'_>,
        mut idx: usize,
        mut st: ProlState,
        depth: usize,
    ) -> Result<String, String> {
        let ProlCtx { decoded, cfg, shape, free_regs, base_expr, len_raw, len_expr } = *ctx;
        if depth > MAX_PATH_DEPTH {
            return Err("buffer loop prologue exceeds depth limit".into());
        }
        let mut needs = Vec::new();
        let elem_sz = shape.elem_sz;
        let stride = shape.stride;
        loop {
            let line = &decoded.lines[idx];
            if line.offset == shape.head_off {
                if !st.end_ready {
                    return Err("prologue reaches loop header before computing end pointer".into());
                }
                if !st.has_pos {
                    return Err("prologue reaches loop header without checking `len > 0`".into());
                }
                if stride == 2 && st.parity.is_none() {
                    return Err("2x-unrolled loop reaches header without checking `len % 2`".into());
                }
                if stride > 2 {
                    return Err(format!("stride {stride} prologue entry invariant is not yet automated"));
                }
                let end_eq = emit_end_eq_expr(shape, base_expr, len_raw);
                let init_i = st.ptr_elems;
                let ptr_eq = if init_i == 0 {
                    format!("Foreign::base_plus_zero({base_expr})")
                } else {
                    "Refl()".to_string()
                };
                let at_proof = emit_state_at_eq(shape, free_regs, &ptr_eq, &end_eq, shape.writable);
                let mut fields = vec![format!("i = {init_i}")];
                for &r in free_regs {
                    fields.push(format!("r_{} = _", gpr_name(r)));
                }
                fields.push("flags = _".into());
                if shape.writable {
                    fields.push("mem = _".into());
                }
                fields.push(format!("at = {at_proof}"));
                fields.push("bound = by omega".into());
                if stride > 1 {
                    fields.push("parity = by omega".into());
                }
                if shape.writable {
                    let ow = emit_buf_only_writes(
                        "OnlyWrites::refl(allowed, v)",
                        &st.writes,
                        base_expr,
                        len_expr,
                        elem_sz,
                    );
                    fields.push(format!("ow = {ow}"));
                }
                fields.push("measure = by omega".into());
                fields.push("up = g.up".into());
                let body = format!("Inr(⟨{len_expr} - {init_i}, Inv({})⟩)", fields.join(", "));
                return Ok(emit_buf_needs(&needs, base_expr, len_expr, elem_sz, body));
            }

            match &line.op {
                InsnOp::Nop => {
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::JmpRel { disp } => {
                    idx = cfg.off_to_idx[&line.jump_target(*disp)];
                }
                InsnOp::Ret { .. } => {
                    let body = if st.writes.is_empty() {
                        "(Rights::reading(v.gpr.rsp, 8, g.readable), (g.lands, Inl(AbiDone(returned = HasReturned(rip = Refl(), rsp = Refl(), saved = Refl(), kept = Refl(), up = g.up), memory = OnlyWrites::refl(allowed, v)))))".to_string()
                    } else {
                        let ow = emit_buf_only_writes(
                            "OnlyWrites::refl(allowed, v)",
                            &st.writes,
                            base_expr,
                            len_expr,
                            elem_sz,
                        );
                        format!(
                            "{{ let ow_done := {ow}; let ret_eq := Foreign::only_writes_word_kept(allowed, v, _, v.gpr.rsp, ow_done, (buf_apart_ret, ())); (Rights::reading(v.gpr.rsp, 8, g.readable), (Foreign::ret_lands_ok(ret_eq, g.lands), Inl(AbiDone(returned = HasReturned(rip = ret_eq, rsp = Refl(), saved = Refl(), kept = Refl(), up = g.up), memory = ow_done)))) }}"
                        )
                    };
                    return Ok(emit_buf_needs(&needs, base_expr, len_expr, elem_sz, body));
                }
                InsnOp::AluRegReg { op: ALU_TEST, dst, src, bytes: 8 }
                    if *dst == shape.len_reg && *src == shape.len_reg && !st.end_ready =>
                {
                    st.last_flag = LoopFlag::TestLen;
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::Lea { dst, bytes: 8, addr }
                    if *dst == shape.end_reg
                        && addr.base == Some(shape.base_reg)
                        && addr.idx == Some(shape.len_reg)
                        && addr.scale == elem_sz
                        && addr.disp == 0 =>
                {
                    st.end_ready = true;
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::AluRegReg { op: ALU_ADD, dst, src, bytes: 8 }
                    if *dst == shape.end_reg
                        && ((shape.end_how == EndHow::AddComm
                            && *dst == shape.len_reg
                            && *src == shape.base_reg)
                            || (shape.end_how == EndHow::AddDirect
                                && *dst == shape.base_reg
                                && *src == shape.len_reg)) =>
                {
                    st.end_ready = true;
                    st.last_flag = LoopFlag::None;
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::AluRegImm { op: ALU_AND, dst, bytes, imm: 1 }
                    if *dst == shape.len_reg && *bytes == 4 =>
                {
                    st.last_flag = LoopFlag::AndLen1 { bytes: *bytes };
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::MemRead { bytes, addr, .. }
                    if *bytes == elem_sz && addr.base == Some(shape.ptr_reg) && addr.idx.is_none() =>
                {
                    if !st.has_pos || st.ptr_elems != 0 || addr.disp != 0 {
                        return Err(format!(
                            "unverified prologue buffer read at +0x{:x}",
                            line.offset
                        ));
                    }
                    let addr_eq = format!("Foreign::base_plus_zero({base_expr})");
                    needs.push(if shape.writable {
                        BufNeed::ReadFromWrites { idx_expr: "0".into(), addr_eq }
                    } else {
                        BufNeed::Read { idx_expr: "0".into(), addr_eq }
                    });
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::MemWrite { bytes, also_reads, addr, .. }
                    if *bytes == elem_sz && addr.base == Some(shape.ptr_reg) && addr.idx.is_none() =>
                {
                    if !st.has_pos || st.ptr_elems != 0 || addr.disp != 0 {
                        return Err(format!(
                            "unverified prologue buffer write at +0x{:x}",
                            line.offset
                        ));
                    }
                    let addr_eq = format!("Foreign::base_plus_zero({base_expr})");
                    if *also_reads {
                        needs.push(BufNeed::ReadFromWrites {
                            idx_expr: "0".into(),
                            addr_eq: addr_eq.clone(),
                        });
                    }
                    needs.push(BufNeed::Write { idx_expr: "0".into(), addr_eq: addr_eq.clone() });
                    st.writes.push(("0".into(), addr_eq));
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::AluRegImm { op: ALU_ADD, dst, bytes: 8, imm }
                    if *dst == shape.ptr_reg && *imm == elem_sz as u64 =>
                {
                    st.ptr_elems += 1;
                    st.last_flag = LoopFlag::None;
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::AluRegReg { op: ALU_CMP, dst, src, bytes: 8 }
                    if st.end_ready
                        && ((*dst == shape.ptr_reg && *src == shape.end_reg)
                            || (*dst == shape.end_reg && *src == shape.ptr_reg)) =>
                {
                    st.last_flag = LoopFlag::CmpPtrEnd {
                        step_elems: st.ptr_elems,
                        reversed: *dst == shape.end_reg,
                    };
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                InsnOp::JccRel { cond, disp } => {
                    let t_idx = cfg.off_to_idx[&line.jump_target(*disp)];
                    let f_idx = cfg.off_to_idx[&line.next_offset()];
                    let (t_prefix, f_prefix, t_st, f_st) = match (&st.last_flag, *cond) {
                        (LoopFlag::TestLen, COND_EQUAL) => {
                            let mut f_st = st.clone();
                            f_st.has_pos = true;
                            f_st.last_flag = LoopFlag::None;
                            let mut t_st = st.clone();
                            t_st.last_flag = LoopFlag::None;
                            (
                                String::new(),
                                format!("have h_pos: 0 < {len_expr} := Foreign::test_nonzero({len_raw}, h_cond); "),
                                t_st,
                                f_st,
                            )
                        }
                        (LoopFlag::TestLen, COND_NOT_EQUAL) => {
                            let mut t_st = st.clone();
                            t_st.has_pos = true;
                            t_st.last_flag = LoopFlag::None;
                            let mut f_st = st.clone();
                            f_st.last_flag = LoopFlag::None;
                            (
                                format!(
                                    "have h_pos: 0 < {len_expr} := Foreign::test_nonzero({len_raw}, Foreign::not_true_eq_false(_, h_cond)); "
                                ),
                                String::new(),
                                t_st,
                                f_st,
                            )
                        }
                        (LoopFlag::AndLen1 { bytes: 4 }, COND_EQUAL) => {
                            let mut t_st = st.clone();
                            t_st.parity = Some(0);
                            t_st.last_flag = LoopFlag::None;
                            let mut f_st = st.clone();
                            f_st.parity = Some(1);
                            f_st.last_flag = LoopFlag::None;
                            (
                                format!("have h_even: {len_expr} % 2 = 0 := Foreign::and1_even({len_raw}, h_cond); "),
                                format!("have h_odd: {len_expr} % 2 = 1 := Foreign::and1_odd({len_raw}, h_cond); "),
                                t_st,
                                f_st,
                            )
                        }
                        (LoopFlag::AndLen1 { bytes: 4 }, COND_NOT_EQUAL) => {
                            let mut t_st = st.clone();
                            t_st.parity = Some(1);
                            t_st.last_flag = LoopFlag::None;
                            let mut f_st = st.clone();
                            f_st.parity = Some(0);
                            f_st.last_flag = LoopFlag::None;
                            (
                                format!(
                                    "have h_odd: {len_expr} % 2 = 1 := Foreign::and1_odd({len_raw}, Foreign::not_true_eq_false(_, h_cond)); "
                                ),
                                format!(
                                    "have h_even: {len_expr} % 2 = 0 := Foreign::and1_even({len_raw}, Foreign::not_false_eq_true(_, h_cond)); "
                                ),
                                t_st,
                                f_st,
                            )
                        }
                        (LoopFlag::CmpPtrEnd { step_elems, reversed }, COND_EQUAL) => {
                            let mut t_st = st.clone();
                            t_st.last_flag = LoopFlag::None;
                            let mut f_st = st.clone();
                            f_st.last_flag = LoopFlag::None;
                            let end_eq = emit_end_eq_expr(shape, base_expr, len_raw);
                            let h_zf = if *reversed {
                                format!("Foreign::cmp_sub_comm({base_expr} + bv({elem_sz} * {step_elems}, 64), _).symm.trans(h_cond)")
                            } else {
                                "h_cond".to_string()
                            };
                            let f_pref = format!(
                                "have h_peel_zf: beq(({base_expr} + bv({elem_sz} * {step_elems}, 64)) - ({base_expr} + bv({elem_sz} * {len_expr}, 64)), bv(0, 64)) = false := eq_subst_r(λ (e: Linear) => beq(({base_expr} + bv({elem_sz} * {step_elems}, 64)) - e, bv(0, 64)) = false, {end_eq}, {h_zf}); have h_peel_ne: {step_elems} = {len_expr} → False := Foreign::ptr_ne_implies_index_ne({base_expr}, {elem_sz}, {step_elems}, {len_expr}, by omega, buf_fit, by omega, h_peel_zf); "
                            );
                            (String::new(), f_pref, t_st, f_st)
                        }
                        _ => {
                            return Err(format!(
                                "unrecognized prologue branch condition at +0x{:x}",
                                line.offset
                            ));
                        }
                    };
                    let t_body = explore_prologue(ctx, t_idx, t_st, depth + 1)?;
                    let f_body = explore_prologue(ctx, f_idx, f_st, depth + 1)?;
                    let t_lam = if t_prefix.is_empty() {
                        format!("λ _ => {t_body}")
                    } else {
                        format!("λ h_cond => {{ {t_prefix}{t_body} }}")
                    };
                    let f_lam = if f_prefix.is_empty() {
                        format!("λ _ => {f_body}")
                    } else {
                        format!("λ h_cond => {{ {f_prefix}{f_body} }}")
                    };
                    return Ok(emit_buf_needs(
                        &needs,
                        base_expr,
                        len_expr,
                        elem_sz,
                        format!("({t_lam}, {f_lam})"),
                    ));
                }
                InsnOp::MovRegReg { .. }
                | InsnOp::MovRegImm { .. }
                | InsnOp::AluRegImm { .. }
                | InsnOp::AluRegReg { .. }
                | InsnOp::Lea { .. }
                | InsnOp::PureReg { .. } => {
                    idx = cfg.off_to_idx[&line.next_offset()];
                }
                _ => {
                    return Err(format!(
                        "unsupported instruction in buffer loop prologue at +0x{:x}",
                        line.offset
                    ));
                }
            }
        }
    }

    let prol_ctx = ProlCtx {
        decoded,
        cfg,
        shape: &shape,
        free_regs: &free_regs,
        base_expr: &base_expr,
        len_raw: &len_raw,
        len_expr: &len_expr,
    };
    let prol_term = explore_prologue(
        &prol_ctx,
        0,
        ProlState {
            has_pos: false,
            parity: None,
            end_ready: false,
            ptr_elems: 0,
            writes: Vec::new(),
            last_flag: LoopFlag::None,
        },
        0,
    )?;

    // 3. Assemble the loop-step (`turn`) proof term!
    let back_zf = if cmp_reversed {
        format!(
            "Foreign::cmp_sub_comm(({base_expr} + bv({elem_sz} * i, 64)) + bv({elem_sz} * {stride}, 64), {base_expr} + bv({elem_sz} * {len_expr}, 64)).symm.trans(Foreign::not_true_eq_false(_, h_ne))"
        )
    } else {
        "Foreign::not_true_eq_false(_, h_ne)".to_string()
    };
    let next_ptr_eq = format!("Foreign::ptr_step_eq({base_expr}, {elem_sz}, i, {stride})");
    let next_at_eq = emit_loop_back_at_eq(&shape, &free_regs, &next_ptr_eq, shape.writable);

    let mut back_fields = vec![format!("i = i + {stride}")];
    for &r in &free_regs {
        back_fields.push(format!("r_{} = _", gpr_name(r)));
    }
    back_fields.push("flags = _".into());
    if shape.writable {
        back_fields.push("mem = _".into());
    }
    back_fields.push(format!("at = {next_at_eq}"));
    back_fields.push("bound = by omega".into());
    if stride > 1 {
        back_fields.push("parity = by omega".into());
    }
    if shape.writable {
        let ow_step = emit_buf_only_writes("inv.ow", &loop_writes, &base_expr, &len_expr, elem_sz);
        back_fields.push(format!("ow = {ow_step}"));
    }
    back_fields.push("measure = by omega".into());
    back_fields.push("up = inv.up".into());

    let taken_branch = format!(
        "λ h_ne => {{ have h_step_ne: i + {stride} = {len_expr} → False := Foreign::ptr_step_ne_implies_index_ne({base_expr}, {elem_sz}, i, {stride}, {len_expr}, by omega, buf_fit, inv.bound, {back_zf}); Eventually::Around::turned({len_expr} - (i + {stride}), by omega, Inv({})) }}",
        back_fields.join(", ")
    );

    let fall_branch = if !shape.writable {
        "λ _ => (Rights::reading(v.gpr.rsp, 8, g.readable), (g.lands, Eventually::Around::left(AbiDone(returned = HasReturned(rip = Refl(), rsp = Refl(), saved = Refl(), kept = Refl(), up = inv.up), memory = OnlyWrites::refl(allowed, v)))))".to_string()
    } else {
        let ow_done = emit_buf_only_writes("inv.ow", &loop_writes, &base_expr, &len_expr, elem_sz);
        format!(
            "λ _ => {{ let ow_done := {ow_done}; let ret_eq := Foreign::only_writes_word_kept(allowed, v, _, v.gpr.rsp, ow_done, (buf_apart_ret, ())); (Rights::reading(v.gpr.rsp, 8, g.readable), (Foreign::ret_lands_ok(ret_eq, g.lands), Eventually::Around::left(AbiDone(returned = HasReturned(rip = ret_eq, rsp = Refl(), saved = Refl(), kept = Refl(), up = inv.up), memory = ow_done)))) }}"
        )
    };

    let turn_term = emit_buf_needs(
        &loop_needs,
        &base_expr,
        &len_expr,
        elem_sz,
        format!("({taken_branch}, {fall_branch})"),
    );

    // 4. Emit complete zero-axiom Heather proof module!
    let ns = sanitize_ident(&func.name);
    let feats_lit = format_features_list(&decoded.required_features);
    let bytes_lit = format_bv_bytes(&func.bytes);
    let head_off = shape.head_off;

    let allowed_lit = if shape.writable {
        format!("[Range::mk({base_expr}, {elem_sz} * {len_expr})]")
    } else {
        "[]".to_string()
    };

    let buf_params = if shape.writable {
        format!(
            "\n            buf_fit: {elem_sz} * {len_expr} < 2 ^ 64,\n            buf_room: own.using(features).Writes(Range::mk({base_expr}, {elem_sz} * {len_expr})),\n            buf_apart_ret: Range::mk({base_expr}, {elem_sz} * {len_expr}).Apart(v.top()),"
        )
    } else {
        format!(
            "\n            buf_fit: {elem_sz} * {len_expr} < 2 ^ 64,\n            buf_room: own.using(features).Reads(Range::mk({base_expr}, {elem_sz} * {len_expr})),"
        )
    };
    let buf_args = if shape.writable {
        ", buf_fit, buf_room, buf_apart_ret"
    } else {
        ", buf_fit, buf_room"
    };

    let state_at_def = emit_buf_state_at_def(&shape, &free_regs, shape.writable);
    let state_eq_def = emit_buf_state_eq_def(&shape, &free_regs, shape.writable);
    let inv_record_def = emit_buf_inv_record(&shape, &free_regs, &base_expr, &len_expr, shape.writable);
    let state_call_from_inv = emit_buf_state_call_from_inv(&free_regs, shape.writable);

    let writable_contract = if shape.writable {
        format!("buf({base_name}, {elem_sz}*{len_name})")
    } else {
        format!("none (reads buf({base_name}, {elem_sz}*{len_name}))")
    };

    let parity_bind = if stride > 1 {
        "\n                have h_parity := inv.parity;"
    } else {
        ""
    };
    let body = format!(
        r#"    namespace {ns} {{
        fn features → List<Feature> {{ {feats_lit} }}

        fn func_bytes → List<Byte> {{ {bytes_lit} }}

        fn code → Code {{ Foreign::decode_code(func_bytes) }}

        theorem code_bytes: code.bytes() = func_bytes {{ Refl() }}

        theorem code_right: Code::RightWith(features, code) {{
            Code::decoded_with(features, code, Refl(), λ _ _ => Refl(), λ _ _ => Refl())
        }}

{state_at_def}

{state_eq_def}

{inv_record_def}

        theorem works(
            own: Rights,
            sound: Rights::Sound(own.using(features)),
            base: Linear,
            placed: Code::Placed(own.using(features), base, code),
            v: x86::Thread::View::View,
            g: Called(own.using(features), v),
            at_base: v.rip = base,{buf_params}
        ): x86::Thread::Steps::Eventually(own.using(features), AbiDone({allowed_lit}, v), v) {{
            let mine := own.using(features);
            let allowed: List<Range> := {allowed_lit};
            let p := Program(sound = sound, right = code_right, placed = placed);
            have here: v.rip = base + bv(0, 64) := at_base.trans(Linear::plus_zero(base).symm);
            let first := Program::run(own := mine, base := base, lines := code, p, [{head_off}], λ u => AbiDone(allowed, v, u) ∨ (∃ k: ℕ, Inv(v, base, k, u)), 0, v, here, λ _ => {prol_term});
            let turn: (k: ℕ, w: x86::Thread::View::View) → Inv(v, base, k, w) → x86::Thread::Steps::Eventually(mine, Eventually::Around(Inv(v, base), AbiDone(allowed, v), k), w) := λ k w inv => {{
                let i := inv.i;
                have h_bound := inv.bound;{parity_bind}
                have h_measure := inv.measure;
                Eventually::along(own := mine, Q := Eventually::Around(Inv(v, base), AbiDone(allowed, v), k), inv.at, Program::run(own := mine, base := base, lines := code, p, [{head_off}], Eventually::Around(Inv(v, base), AbiDone(allowed, v), k), {head_off}, {state_call_from_inv}, Refl(), λ _ => {turn_term}))
            }};
            Eventually::then(own := mine, P := λ u => AbiDone(allowed, v, u) ∨ (∃ k: ℕ, Inv(v, base, k, u)), Q := AbiDone(allowed, v), v := v, first, λ w res => match res {{
                Inl(done) => x86::Thread::Steps::Eventually::now(w, done),
                Inr(⟨k, inv⟩) => Eventually::loop(own := mine, Inv(v, base), Q := AbiDone(allowed, v), turn, k, w, inv),
            }})
        }}

        theorem works_one_thread(
            {{ n: ℕ }}, cfg: Config(n), own: Rights,
            sound: Rights::Sound(own.using(features)),
            base: Linear,
            placed: Code::Placed(own.using(features), base, code),
            run: Lts::Run<_, _>(Step::machine(Isa::x86Isa, cfg)),
            calm: Undisturbed(_, Isa::x86Isa, cfg, own.using(features), run),
            t: ℕ, h: Home(n), v: x86::Thread::View::View,
            runs: calm.runs(t) = Some(h),
            ready': run.state(t).processors.get(h.processor).status = Status::ready,
            shows: Shows(_, cfg, own.using(features), run.state(t), h, v),
            g: Called(own.using(features), v),
            at_base: v.rip = base,{buf_params}
        ): Arrives(_, cfg, own.using(features), run, calm, AbiDone({allowed_lit}, v), t) {{
            one_thread(cfg, own.using(features), run, calm, AbiDone({allowed_lit}, v), t, h, v, runs, ready', shows, works(own, sound, base, placed, v, g, at_base{buf_args}))
        }}
    }}"#
    );

    let mode_label = if shape.writable { "mutating" } else { "read-only" };
    let stride_label = if stride == 1 {
        "stride-1".to_string()
    } else {
        format!("{stride}x-unrolled")
    };
    let _ = (ptr_name, end_name);

    Ok(GeneratedProof {
        class: AuditClass::BufferLoop {
            base_reg: shape.base_reg,
            len_reg: shape.len_reg,
            elem_sz,
            stride,
            writable: shape.writable,
        },
        terminates: true,
        properties: vec![
            "decoding (Intel + AMD)".into(),
            format!("bounded {mode_label} buffer loop ({stride_label}, {elem_sz}B elements)"),
            "System V ABI + callee-saved + DF=0".into(),
            format!("write-frame ({writable_contract})"),
            "termination".into(),
            "multicore soundness (X86Machine)".into(),
        ],
        stack_depth: 0,
        writable_contract,
        theorem_names: vec![
            format!("ForeignAudit::{ns}::code_bytes"),
            format!("ForeignAudit::{ns}::code_right"),
            format!("ForeignAudit::{ns}::works"),
            format!("ForeignAudit::{ns}::works_one_thread"),
        ],
        body_in_namespace: body,
    })
}

fn emit_buf_state_at_def(shape: &BufLoopShape, free_regs: &[u8], writable: bool) -> String {
    let base_name = gpr_name(shape.base_reg);
    let len_name = gpr_name(shape.len_reg);
    let ptr_name = gpr_name(shape.ptr_reg);
    let end_name = gpr_name(shape.end_reg);
    let mut params = vec!["v0: x86::Thread::View::View".to_string(), "base: Linear".to_string(), "i: ℕ".to_string()];
    if !free_regs.is_empty() {
        let rs: Vec<String> = free_regs.iter().map(|&r| format!("r_{}", gpr_name(r))).collect();
        params.push(format!("{}: Bits(64)", rs.join(", ")));
    }
    params.push("f: Flags".to_string());
    if writable {
        params.push("m: Bytewise".to_string());
    }
    let mut gpr_updates = vec![
        format!("{ptr_name} = v0.gpr.{base_name} + bv({} * i, 64)", shape.elem_sz),
        format!("{end_name} = v0.gpr.{base_name} + bv({} * v0.gpr.{len_name}.to_nat(), 64)", shape.elem_sz),
    ];
    for &r in free_regs {
        gpr_updates.push(format!("{} = r_{}", gpr_name(r), gpr_name(r)));
    }
    let mem_update = if writable { ", mem = m" } else { "" };
    format!(
        "        fn state_at({}) → x86::Thread::View::View {{\n            v0 with {{ gpr = v0.gpr with {{ {} }}, flags = f, rip = base + bv({}, 64){mem_update} }}\n        }}",
        params.join(", "),
        gpr_updates.join(", "),
        shape.head_off,
    )
}

fn emit_buf_state_eq_def(shape: &BufLoopShape, free_regs: &[u8], writable: bool) -> String {
    let ptr_name = gpr_name(shape.ptr_reg);
    let end_name = gpr_name(shape.end_reg);
    let mut params = vec![
        "v0: x86::Thread::View::View".to_string(),
        "base: Linear".to_string(),
        "{ p1, p2, e1, e2: Linear }".to_string(),
    ];
    if !free_regs.is_empty() {
        let rs: Vec<String> = free_regs.iter().map(|&r| format!("r_{}", gpr_name(r))).collect();
        params.push(format!("{{ {}: Bits(64) }}", rs.join(", ")));
    }
    params.push("{ f: Flags }".to_string());
    if writable {
        params.push("{ m: Bytewise }".to_string());
    }
    params.push("hp: p1 = p2".to_string());
    params.push("he: e1 = e2".to_string());

    let mk_view = |p: &str, e: &str| {
        let mut gprs = vec![format!("{ptr_name} = {p}"), format!("{end_name} = {e}")];
        for &r in free_regs {
            gprs.push(format!("{} = r_{}", gpr_name(r), gpr_name(r)));
        }
        let mem_u = if writable { ", mem = m" } else { "" };
        format!(
            "v0 with {{ gpr = v0.gpr with {{ {} }}, flags = f, rip = base + bv({}, 64){mem_u} }}",
            gprs.join(", "),
            shape.head_off
        )
    };
    let lhs = mk_view("p1", "e1");
    let rhs = mk_view("p2", "e2");
    let lam = mk_view("p", "e");
    format!(
        "        theorem state_eq(\n            {},\n        ): {lhs} = {rhs} {{\n            cong_args(λ (p, e: Linear) => {lam}, hp, he)\n        }}",
        params.join(", "),
    )
}

fn emit_buf_inv_record(
    shape: &BufLoopShape,
    free_regs: &[u8],
    base_expr: &str,
    len_expr: &str,
    writable: bool,
) -> String {
    let v0_base = base_expr.replace("v.gpr", "v0.gpr");
    let v0_len = len_expr.replace("v.gpr", "v0.gpr");
    let mut fields = String::new();
    fields.push_str("            i: ℕ,\n");
    for &r in free_regs {
        let _ = writeln!(fields, "            r_{}: Bits(64),", gpr_name(r));
    }
    fields.push_str("            flags: Flags,\n");
    if writable {
        fields.push_str("            mem: Bytewise,\n");
    }
    let mut args = vec!["v0".to_string(), "base".to_string(), "i".to_string()];
    for &r in free_regs {
        args.push(format!("r_{}", gpr_name(r)));
    }
    args.push("flags".to_string());
    if writable {
        args.push("mem".to_string());
    }
    let _ = writeln!(fields, "            at: state_at({}) = w,", args.join(", "));
    let _ = writeln!(fields, "            bound: i + {} <= {v0_len},", shape.stride);
    if shape.stride > 1 {
        let _ = writeln!(fields, "            parity: ({v0_len} - i) % {} = 0,", shape.stride);
    }
    if writable {
        let _ = writeln!(
            fields,
            "            ow: OnlyWrites([Range::mk({v0_base}, {} * {v0_len})], v0, v0 with {{ mem = mem }}),",
            shape.elem_sz
        );
    }
    let _ = writeln!(fields, "            measure: {v0_len} - i = k,");
    fields.push_str("            up: flags.df = false,\n");
    format!("        record Inv(v0: x86::Thread::View::View, base: Linear, k: ℕ, w: x86::Thread::View::View) {{\n{fields}        }}")
}

fn emit_buf_state_call_from_inv(free_regs: &[u8], writable: bool) -> String {
    let mut args = vec!["v".to_string(), "base".to_string(), "i".to_string()];
    for &r in free_regs {
        args.push(format!("inv.r_{}", gpr_name(r)));
    }
    args.push("inv.flags".to_string());
    if writable {
        args.push("inv.mem".to_string());
    }
    format!("state_at({})", args.join(", "))
}

fn emit_state_at_eq(
    _shape: &BufLoopShape,
    _free_regs: &[u8],
    ptr_eq: &str,
    end_eq: &str,
    _writable: bool,
) -> String {
    let hp = if ptr_eq == "Refl()" {
        "Refl()".to_string()
    } else {
        format!("({ptr_eq}).symm")
    };
    let he = if end_eq == "Refl()" {
        "Refl()".to_string()
    } else {
        format!("({end_eq}).symm")
    };
    format!("state_eq(v, base, {hp}, {he})")
}

fn emit_loop_back_at_eq(
    _shape: &BufLoopShape,
    _free_regs: &[u8],
    next_ptr_eq: &str,
    _writable: bool,
) -> String {
    format!("state_eq(v, base, ({next_ptr_eq}).symm, Refl())")
}

// ============================================================================
// Top-level object auditing entrypoint
// ============================================================================

fn refuse(func: &FuncSymbol, reason: String, features: Vec<String>, check_ms: f64) -> FunctionAudit {
    FunctionAudit {
        name: func.name.clone(),
        section: func.section_name.clone(),
        offset: func.st_value,
        size: func.st_size,
        status: AuditStatus::Refused,
        class: None,
        terminates: false,
        properties: Vec::new(),
        required_features: features,
        stack_depth: 0,
        writable_contract: "unverified".into(),
        theorem_names: Vec::new(),
        kernel_axioms: 0,
        check_ms,
        refusal_reason: Some(reason),
    }
}

pub fn audit_object(
    obj_path: &str,
    obj_bytes: &[u8],
    report: &ElfReport,
    opts: &AuditOptions,
) -> Result<ObjectAuditReport, String> {
    if report.deep_error != 0 {
        return Err(format!(
            "{obj_path}: cannot audit invalid ELF64 file (deep error {})",
            report.deep_error
        ));
    }
    let header = report.header.as_ref().ok_or_else(|| format!("{obj_path}: missing ELF header"))?;
    if header.e_type != ET_REL {
        return Err(format!(
            "{obj_path}: --audit requires a relocatable x86-64 object file (ET_REL), got e_type={}",
            header.e_type
        ));
    }
    if header.e_machine != EM_X86_64 {
        return Err(format!(
            "{obj_path}: --audit currently supports x86-64 (EM_X86_64=62), got e_machine={}",
            header.e_machine
        ));
    }

    let targets: Vec<&FuncSymbol> = if let Some(only) = &opts.only_fn {
        let found: Vec<_> = report.functions.iter().filter(|f| f.name == *only).collect();
        if found.is_empty() {
            return Err(format!(
                "{obj_path}: function symbol `{only}` not found in symbol table"
            ));
        }
        found
    } else {
        report.functions.iter().collect()
    };

    if targets.is_empty() {
        return Err(format!("{obj_path}: no defined `STT_FUNC` symbols found to audit"));
    }

    let foreign_files = discover_foreign_files()?;
    let workspace = Workspace::new(opts.cache.as_deref(), None)?;
    let session = ForeignSession::open(&workspace, &foreign_files)?;
    let mut results = Vec::with_capacity(targets.len());
    let mut verified_bodies = Vec::new();

    for func in &targets {
        let start = Instant::now();
        if !func.relocations.is_empty() {
            let desc: Vec<String> = func
                .relocations
                .iter()
                .map(|r| {
                    let sym = if r.symbol.is_empty() { "<local>" } else { r.symbol.as_str() };
                    format!("+0x{:x} (type {} -> `{sym}`)", r.r_offset.saturating_sub(func.st_value), r.r_type)
                })
                .collect();
            results.push(refuse(
                func,
                format!(
                    "function contains {} unresolved relocation(s): {}",
                    func.relocations.len(),
                    desc.join(", ")
                ),
                Vec::new(),
                start.elapsed().as_secs_f64() * 1000.0,
            ));
            continue;
        }
        if func.bytes.is_empty() {
            results.push(refuse(
                func,
                "function has zero size (`st_size == 0`)".into(),
                Vec::new(),
                start.elapsed().as_secs_f64() * 1000.0,
            ));
            continue;
        }

        let decoded = match session.decode_bytes(&func.bytes) {
            Ok(d) => d,
            Err(e) => {
                results.push(refuse(func, e, Vec::new(), start.elapsed().as_secs_f64() * 1000.0));
                continue;
            }
        };
        let feat_names: Vec<String> = decoded
            .required_features
            .iter()
            .map(|f| f.display_name())
            .collect();

        let cfg = match validate_and_build_cfg(func, &decoded) {
            Ok(c) => c,
            Err(e) => {
                results.push(refuse(func, e, feat_names, start.elapsed().as_secs_f64() * 1000.0));
                continue;
            }
        };

        let gen_res = if cfg.loop_heads.is_empty() {
            analyze_and_emit_acyclic(func, &decoded, &cfg)
        } else if !cfg.has_mem_or_stack {
            analyze_and_emit_pure_loop(func, &decoded, &cfg)
        } else {
            analyze_and_emit_buffer_loop(func, &decoded, &cfg)
        };

        let generated = match gen_res {
            Ok(g) => g,
            Err(e) => {
                results.push(refuse(func, e, feat_names, start.elapsed().as_secs_f64() * 1000.0));
                continue;
            }
        };

        // Independently check the generated proof in Heather's kernel with 0 axioms!
        let mod_name = format!("the_foreign_audit_{}", sanitize_ident(&func.name));
        let proof_src = format!(
            "// Generated by `heather inspect --audit` for `{}`\n{}\nnamespace ForeignAudit {{\n{}\n}}\n",
            func.name,
            proof_imports_block(),
            generated.body_in_namespace,
        );
        match session.check_proof_module(&mod_name, proof_import_names(), &proof_src) {
            Ok(kernel_axioms) => {
                verified_bodies.push((func.name.clone(), generated.body_in_namespace.clone()));
                results.push(FunctionAudit {
                    name: func.name.clone(),
                    section: func.section_name.clone(),
                    offset: func.st_value,
                    size: func.st_size,
                    status: AuditStatus::Verified,
                    class: Some(generated.class),
                    terminates: generated.terminates,
                    properties: generated.properties,
                    required_features: feat_names,
                    stack_depth: generated.stack_depth,
                    writable_contract: generated.writable_contract,
                    theorem_names: generated.theorem_names,
                    kernel_axioms,
                    check_ms: start.elapsed().as_secs_f64() * 1000.0,
                    refusal_reason: None,
                });
            }
            Err(e) => {
                results.push(refuse(func, e, feat_names, start.elapsed().as_secs_f64() * 1000.0));
            }
        }
    }

    let verified_count = results.iter().filter(|r| r.status == AuditStatus::Verified).count();
    let refused_count = results.len() - verified_count;

    let mut emitted_proof_path = None;
    if let Some(out_path) = &opts.emit_proof {
        if verified_bodies.is_empty() {
            return Err(format!(
                "{obj_path}: --emit-proof requested, but 0 functions passed kernel audit"
            ));
        }
        let obj_bytes_lit = format_bv_bytes(obj_bytes);
        let bound_bodies: Vec<String> = verified_bodies
            .iter()
            .map(|(sym_name, body)| {
                let sym_lit = format_bv_bytes(sym_name.as_bytes());
                let trimmed = body.trim_end();
                if let Some(prefix) = trimmed.strip_suffix('}') {
                    format!(
                        "{prefix}\n        fn sym_name → List<Byte> {{ {sym_lit} }}\n\n        theorem func_in_object: Elf::Raw::func_bytes(ForeignAudit::object_bytes, sym_name) = Some(func_bytes) {{ Refl() }}\n    }}"
                    )
                } else {
                    body.clone()
                }
            })
            .collect();
        let full_src = format!(
            "// Generated by `heather inspect --audit` for `{obj_path}`\n// Zero-axiom x86-64 machine-code audit certificate; verify with:\n//   heather inspect {obj_path} --proof {out_path}\nimport native::elf::parse;\n{}\nnamespace ForeignAudit {{\n    fn object_bytes → List<u8> {{ {obj_bytes_lit} }}\n\n{}\n}}\n",
            proof_imports_block(),
            bound_bodies.join("\n\n"),
        );
        fs::write(out_path, &full_src).map_err(|e| format!("{out_path}: {e}"))?;
        emitted_proof_path = Some(out_path.clone());
    }

    Ok(ObjectAuditReport {
        audited_count: results.len(),
        verified_count,
        refused_count,
        emitted_proof_path,
        functions: results,
    })
}
