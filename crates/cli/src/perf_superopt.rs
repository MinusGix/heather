//! `heather obj superopt` (`heather superopt-obj`):
//! Rung 4 Phase B abductive `bv_decide` superoptimizer
//! (docs/native/performance-models-design.md §6.3, §7).
//!
//! Zero `unsafe` Rust: given a bitvector target expression (via `--expr` or a
//! built-in `--preset`), runs bottom-up observational-equivalence CEGIS
//! enumeration up to `--max-len` operations, scores candidates under
//! `M_core(cpu)` (`CoreProfile`), optionally synthesizes weakest preconditions
//! (`--abduce`) that unlock strictly cheaper conditional rewrites, emits a
//! zero-axiom Heather theorem (`by bv_decide()`), and optionally invokes
//! `heather check --deny-axioms` (`--verify`) to kernel-check the rewrite.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::color;
use crate::perf_obj::CoreProfile;

const USAGE: &str = "usage: heather obj superopt [--expr <expr> | --preset <name> | --list-presets] [--width <8|16|32|64>] [--max-len <1..=4>] [--abduce] [--cpu <name>] [--emit <out.hthr>] [--verify] [--cache-dir <dir>] [--json]";

// ===========================================================================
// 1. Expression IR, Parser, Evaluator, and Heather Pretty-Printer

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Expr {
    Var(u8), // 0 = x, 1 = y, 2 = z
    Const(u64),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    Shl(Box<Expr>, u8),
    Shr(Box<Expr>, u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Lt,
    Eq,
}

impl BinOp {
    fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::And => "&",
            BinOp::Or => "|",
            BinOp::Xor => "^",
            BinOp::Lt => "<",
            BinOp::Eq => "==",
        }
    }

    fn is_bool_out(self) -> bool {
        matches!(self, BinOp::Lt | BinOp::Eq)
    }
}

fn width_mask(width: u8) -> u64 {
    if width >= 64 { u64::MAX } else { (1u64 << width) - 1 }
}

fn var_name(idx: u8) -> &'static str {
    match idx {
        0 => "x",
        1 => "y",
        _ => "z",
    }
}

impl Expr {
    pub(crate) fn is_bool(&self) -> bool {
        matches!(self, Expr::Bin(op, _, _) if op.is_bool_out())
    }

    fn eval(&self, vars: [u64; 3], width: u8) -> u64 {
        let mask = width_mask(width);
        match self {
            Expr::Var(i) => vars[(*i as usize).min(2)] & mask,
            Expr::Const(c) => *c & mask,
            Expr::Not(a) => (!a.eval(vars, width)) & mask,
            Expr::Neg(a) => a.eval(vars, width).wrapping_neg() & mask,
            Expr::Shl(a, k) => {
                if *k >= width { 0 } else { (a.eval(vars, width) << *k) & mask }
            }
            Expr::Shr(a, k) => {
                if *k >= width { 0 } else { (a.eval(vars, width) & mask) >> *k }
            }
            Expr::Bin(op, a, b) => {
                let va = a.eval(vars, width) & mask;
                let vb = b.eval(vars, width) & mask;
                match op {
                    BinOp::Add => va.wrapping_add(vb) & mask,
                    BinOp::Sub => va.wrapping_sub(vb) & mask,
                    BinOp::Mul => va.wrapping_mul(vb) & mask,
                    BinOp::And => va & vb,
                    BinOp::Or => va | vb,
                    BinOp::Xor => va ^ vb,
                    BinOp::Lt => u64::from(va < vb),
                    BinOp::Eq => u64::from(va == vb),
                }
            }
        }
    }

    pub(crate) fn collect_vars(&self, out: &mut BTreeSet<u8>) {
        match self {
            Expr::Var(i) => { out.insert(*i); }
            Expr::Const(_) => {}
            Expr::Not(a) | Expr::Neg(a) | Expr::Shl(a, _) | Expr::Shr(a, _) => a.collect_vars(out),
            Expr::Bin(_, a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
        }
    }

    fn collect_consts(&self, out: &mut BTreeSet<u64>, width: u8) {
        let mask = width_mask(width);
        match self {
            Expr::Const(c) => { out.insert(*c & mask); }
            Expr::Var(_) => {}
            Expr::Not(a) | Expr::Neg(a) => a.collect_consts(out, width),
            Expr::Shl(a, k) | Expr::Shr(a, k) => {
                out.insert(*k as u64);
                a.collect_consts(out, width);
            }
            Expr::Bin(_, a, b) => {
                a.collect_consts(out, width);
                b.collect_consts(out, width);
            }
        }
    }

    fn collect_shifts(&self, out: &mut BTreeSet<u8>) {
        match self {
            Expr::Shl(a, k) | Expr::Shr(a, k) => {
                out.insert(*k);
                a.collect_shifts(out);
            }
            Expr::Not(a) | Expr::Neg(a) => a.collect_shifts(out),
            Expr::Bin(_, a, b) => {
                a.collect_shifts(out);
                b.collect_shifts(out);
            }
            Expr::Var(_) | Expr::Const(_) => {}
        }
    }

    pub(crate) fn fmt_readable(&self, width: u8) -> String {
        let mask = width_mask(width);
        match self {
            Expr::Var(i) => var_name(*i).to_string(),
            Expr::Const(c) => {
                let v = *c & mask;
                if v <= 16 { format!("{v}") } else { format!("0x{v:x}") }
            }
            Expr::Not(a) => format!("~{}", a.fmt_atom(width)),
            Expr::Neg(a) => format!("-{}", a.fmt_atom(width)),
            Expr::Shl(a, k) => format!("({} << {k})", a.fmt_atom(width)),
            Expr::Shr(a, k) => format!("({} >> {k})", a.fmt_atom(width)),
            Expr::Bin(op, a, b) => format!("({} {} {})", a.fmt_atom(width), op.symbol(), b.fmt_atom(width)),
        }
    }

    fn fmt_atom(&self, width: u8) -> String {
        match self {
            Expr::Var(_) | Expr::Const(_) => self.fmt_readable(width),
            _ => {
                let s = self.fmt_readable(width);
                if s.starts_with('(') && s.ends_with(')') { s } else { format!("({s})") }
            }
        }
    }

    /// Format as a Heather `BitVec(W)` term suitable for `by bv_decide()`.
    pub(crate) fn fmt_heather(&self, width: u8) -> String {
        let mask = width_mask(width);
        let ty = heather_ty(width);
        match self {
            Expr::Var(i) => var_name(*i).to_string(),
            Expr::Const(c) => {
                let v = *c & mask;
                if v <= 255 {
                    format!("({v}: {ty})")
                } else {
                    format!("(0x{v:x}: {ty})")
                }
            }
            Expr::Not(a) => format!("({}).complement()", a.fmt_heather(width)),
            Expr::Neg(a) => format!("(-({}))", a.fmt_heather(width)),
            Expr::Shl(a, k) => format!("(({}) << {k})", a.fmt_heather(width)),
            Expr::Shr(a, k) => format!("(({}) >> {k})", a.fmt_heather(width)),
            Expr::Bin(op, a, b) => {
                let la = a.fmt_heather(width);
                let lb = b.fmt_heather(width);
                match op {
                    BinOp::Add => format!("({la} + {lb})"),
                    BinOp::Sub => format!("({la} - {lb})"),
                    BinOp::Mul => format!("({la} * {lb})"),
                    BinOp::And => format!("({la} & {lb})"),
                    BinOp::Or => format!("({la} | {lb})"),
                    BinOp::Xor => format!("({la}).bxor({lb})"),
                    BinOp::Lt => format!("({la}).unsigned_lt_bit({lb})"),
                    BinOp::Eq => format!("({la}).eq_bit({lb})"),
                }
            }
        }
    }
}

fn heather_ty(width: u8) -> &'static str {
    match width {
        8 => "u8",
        16 => "u16",
        32 => "u32",
        _ => "u64",
    }
}

// ===========================================================================
// 2. Recursive-Descent Expression Parser

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(s: &'a str) -> Self {
        Self { bytes: s.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn eat_str(&mut self, pat: &str) -> bool {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(pat.as_bytes()) {
            self.pos += pat.len();
            true
        } else {
            false
        }
    }

    fn parse_all(&mut self) -> Result<Expr, String> {
        let e = self.parse_cmp()?;
        self.skip_ws();
        if self.pos < self.bytes.len() {
            return Err(format!(
                "unexpected trailing token `{}`",
                String::from_utf8_lossy(&self.bytes[self.pos..])
            ));
        }
        Ok(e)
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitor()?;
        loop {
            if self.eat_str("==") {
                let rhs = self.parse_bitor()?;
                lhs = Expr::Bin(BinOp::Eq, Box::new(lhs), Box::new(rhs));
            } else if self.peek() == Some(b'<') && !self.bytes[self.pos..].starts_with(b"<<") {
                self.pos += 1;
                let rhs = self.parse_bitor()?;
                lhs = Expr::Bin(BinOp::Lt, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek() == Some(b'|') && !self.bytes[self.pos..].starts_with(b"||") {
            self.pos += 1;
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Bin(BinOp::Or, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitand()?;
        while self.peek() == Some(b'^') {
            self.pos += 1;
            let rhs = self.parse_bitand()?;
            lhs = Expr::Bin(BinOp::Xor, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_shift()?;
        while self.peek() == Some(b'&') && !self.bytes[self.pos..].starts_with(b"&&") {
            self.pos += 1;
            let rhs = self.parse_shift()?;
            lhs = Expr::Bin(BinOp::And, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            if self.eat_str("<<") {
                let k = self.parse_shift_imm()?;
                lhs = Expr::Shl(Box::new(lhs), k);
            } else if self.eat_str(">>") {
                let k = self.parse_shift_imm()?;
                lhs = Expr::Shr(Box::new(lhs), k);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_shift_imm(&mut self) -> Result<u8, String> {
        let rhs = self.parse_add()?;
        match rhs {
            Expr::Const(c) if c < 64 => Ok(c as u8),
            _ => Err("shift amount must be a constant in 0..64".to_string()),
        }
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            if self.peek() == Some(b'+') {
                self.pos += 1;
                let rhs = self.parse_mul()?;
                lhs = Expr::Bin(BinOp::Add, Box::new(lhs), Box::new(rhs));
            } else if self.peek() == Some(b'-') {
                self.pos += 1;
                let rhs = self.parse_mul()?;
                lhs = Expr::Bin(BinOp::Sub, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        while self.peek() == Some(b'*') {
            self.pos += 1;
            let rhs = self.parse_unary()?;
            lhs = Expr::Bin(BinOp::Mul, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        match self.peek() {
            Some(b'~') => {
                self.pos += 1;
                Ok(Expr::Not(Box::new(self.parse_unary()?)))
            }
            Some(b'-') => {
                self.pos += 1;
                Ok(Expr::Neg(Box::new(self.parse_unary()?)))
            }
            _ => self.parse_atom(),
        }
    }

    fn parse_atom(&mut self) -> Result<Expr, String> {
        self.skip_ws();
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err("unexpected end of expression".to_string());
        };
        if b == b'(' {
            self.pos += 1;
            let inner = self.parse_cmp()?;
            if !self.eat_str(")") {
                return Err("missing closing `)`".to_string());
            }
            return Ok(inner);
        }
        if b.is_ascii_digit() {
            let start = self.pos;
            if self.bytes[self.pos..].starts_with(b"0x") || self.bytes[self.pos..].starts_with(b"0X") {
                self.pos += 2;
                let hex_start = self.pos;
                while self.pos < self.bytes.len() && (self.bytes[self.pos].is_ascii_hexdigit() || self.bytes[self.pos] == b'_') {
                    self.pos += 1;
                }
                let raw: String = std::str::from_utf8(&self.bytes[hex_start..self.pos])
                    .unwrap_or("")
                    .chars()
                    .filter(|&c| c != '_')
                    .collect();
                let v = u64::from_str_radix(&raw, 16)
                    .map_err(|_| format!("invalid hex literal `0x{raw}`"))?;
                return Ok(Expr::Const(v));
            }
            while self.pos < self.bytes.len() && (self.bytes[self.pos].is_ascii_digit() || self.bytes[self.pos] == b'_') {
                self.pos += 1;
            }
            let raw: String = std::str::from_utf8(&self.bytes[start..self.pos])
                .unwrap_or("")
                .chars()
                .filter(|&c| c != '_')
                .collect();
            let v = raw.parse::<u64>().map_err(|_| format!("invalid integer `{raw}`"))?;
            return Ok(Expr::Const(v));
        }
        if b.is_ascii_alphabetic() {
            let start = self.pos;
            while self.pos < self.bytes.len() && (self.bytes[self.pos].is_ascii_alphanumeric() || self.bytes[self.pos] == b'_') {
                self.pos += 1;
            }
            let ident = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap_or("");
            return match ident {
                "x" => Ok(Expr::Var(0)),
                "y" => Ok(Expr::Var(1)),
                "z" => Ok(Expr::Var(2)),
                _ => Err(format!("unknown identifier `{ident}` (allowed variables: x, y, z)")),
            };
        }
        Err(format!("unexpected character `{}`", b as char))
    }
}

pub(crate) fn parse_expr(s: &str) -> Result<Expr, String> {
    Parser::new(s).parse_all()
}

// ===========================================================================
// 3. M_core(cpu) Cost Model for Candidate Sequences

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExprCost {
    pub(crate) ops: usize,
    pub(crate) latency_cyc: u64,
    pub(crate) uops: u64,
    pub(crate) est_bytes: usize,
}

impl ExprCost {
    /// Lexicographic cost key: prefer lower latency, then fewer uops, then fewer ops, then smaller bytes.
    fn rank_key(self) -> (u64, u64, usize, usize) {
        (self.latency_cyc, self.uops, self.ops, self.est_bytes)
    }

    fn is_strictly_cheaper_than(self, other: Self) -> bool {
        self.rank_key() < other.rank_key()
    }
}

fn const_bytes(c: u64, width: u8) -> usize {
    let v = c & width_mask(width);
    if v == 0 {
        2 // xor r32, r32
    } else if v <= i32::MAX as u64 {
        5 // mov r32, imm32
    } else if (v as i64) >= i32::MIN as i64 {
        7 // mov r64, sign-ext imm32
    } else {
        10 // movabs r64, imm64
    }
}

fn const_uops_lat(c: u64, width: u8) -> (u64, u64) {
    let v = c & width_mask(width);
    if v == 0 {
        (0, 0) // zero-idiom
    } else {
        (1, 1)
    }
}

pub(crate) fn score_expr(e: &Expr, profile: &CoreProfile, width: u8) -> ExprCost {
    let mask = width_mask(width);
    // Recognize x86-64 LEA `(x << k) + y` / `(x << k) + x` for k in 1..=3 as 1 LEA op!
    if let Expr::Bin(BinOp::Add, a, b) = e {
        if let Expr::Shl(inner, k) = a.as_ref()
            && (1..=3).contains(k)
            && matches!(inner.as_ref(), Expr::Var(_))
            && matches!(b.as_ref(), Expr::Var(_))
        {
            return ExprCost {
                ops: 1,
                latency_cyc: profile.lea_simple_lat.max(1),
                uops: 1,
                est_bytes: 4,
            };
        }
        if let Expr::Shl(inner, k) = b.as_ref()
            && (1..=3).contains(k)
            && matches!(inner.as_ref(), Expr::Var(_))
            && matches!(a.as_ref(), Expr::Var(_))
        {
            return ExprCost {
                ops: 1,
                latency_cyc: profile.lea_simple_lat.max(1),
                uops: 1,
                est_bytes: 4,
            };
        }
    }

    match e {
        Expr::Var(_) => ExprCost { ops: 0, latency_cyc: 0, uops: 0, est_bytes: 0 },
        Expr::Const(c) => {
            let (lat, uops) = const_uops_lat(*c, width);
            ExprCost { ops: 0, latency_cyc: lat, uops, est_bytes: const_bytes(*c, width) }
        }
        Expr::Not(a) | Expr::Neg(a) => {
            let ca = score_expr(a, profile, width);
            ExprCost {
                ops: ca.ops + 1,
                latency_cyc: ca.latency_cyc + profile.alu_lat,
                uops: ca.uops + 1,
                est_bytes: ca.est_bytes + 3,
            }
        }
        Expr::Shl(a, _) | Expr::Shr(a, _) => {
            let ca = score_expr(a, profile, width);
            ExprCost {
                ops: ca.ops + 1,
                latency_cyc: ca.latency_cyc + profile.shift_lat,
                uops: ca.uops + 1,
                est_bytes: ca.est_bytes + 4,
            }
        }
        Expr::Bin(op, a, b) => {
            let ca = score_expr(a, profile, width);
            // Immediate RHS folds into ALU/IMUL when it fits in signed 32-bit!
            let rhs_imm_fits = matches!(b.as_ref(), Expr::Const(c) if {
                let v = *c & mask;
                v <= i32::MAX as u64 || (width == 64 && (v as i64) >= i32::MIN as i64)
            });
            let (cb_lat, cb_uops, cb_ops, cb_bytes) = if rhs_imm_fits {
                let imm_bytes = match b.as_ref() {
                    Expr::Const(c) if (*c & mask) <= 127 => 1,
                    _ => 4,
                };
                (0, 0, 0, imm_bytes)
            } else {
                let cb = score_expr(b, profile, width);
                (cb.latency_cyc, cb.uops, cb.ops, cb.est_bytes)
            };
            let (op_lat, op_uops, op_bytes) = match op {
                BinOp::Mul => (profile.mul_lat, 1, if rhs_imm_fits { 4 } else { 4 }),
                BinOp::Lt | BinOp::Eq => (profile.alu_lat + profile.setcc_lat, 1 + profile.setcc_uops, 6),
                BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor => (profile.alu_lat, 1, 3),
            };
            ExprCost {
                ops: ca.ops + cb_ops + 1,
                latency_cyc: ca.latency_cyc.max(cb_lat) + op_lat,
                uops: ca.uops + cb_uops + op_uops,
                est_bytes: ca.est_bytes + cb_bytes + op_bytes,
            }
        }
    }
}

// ===========================================================================
// 4. Built-in Presets & Precondition Lattice (Abductive Synthesis)

pub(crate) struct Preset {
    pub(crate) name: &'static str,
    pub(crate) expr: &'static str,
    pub(crate) width: u8,
    pub(crate) abduce: bool,
    pub(crate) description: &'static str,
}

pub(crate) const PRESETS: &[Preset] = &[
    Preset {
        name: "not_xor_neg1",
        expr: "x ^ 0xffffffffffffffff",
        width: 64,
        abduce: false,
        description: "fold xor with -1 (10B movabs + xor) into single-op `not`",
    },
    Preset {
        name: "mul_pow2_add",
        expr: "x * 9",
        width: 64,
        abduce: false,
        description: "S-tree 9-ary child multiply `x * 9` -> single-cycle LEA `(x << 3) + x`",
    },
    Preset {
        name: "mul_pow2_sub",
        expr: "x * 7",
        width: 64,
        abduce: false,
        description: "multiply by 7 -> `(x << 3) - x`",
    },
    Preset {
        name: "demorgan_and",
        expr: "(~x) & (~y)",
        width: 64,
        abduce: false,
        description: "De Morgan `(~x) & (~y)` -> `~(x | y)` (3 ops -> 2 ops)",
    },
    Preset {
        name: "demorgan_or",
        expr: "(~x) | (~y)",
        width: 64,
        abduce: false,
        description: "De Morgan `(~x) | (~y)` -> `~(x & y)` (3 ops -> 2 ops)",
    },
    Preset {
        name: "xor_cancel",
        expr: "(x ^ y) ^ x",
        width: 64,
        abduce: false,
        description: "self-inverse XOR cancellation `(x ^ y) ^ x` -> `y`",
    },
    Preset {
        name: "and_mask_shr",
        expr: "(x >> 3) << 3",
        width: 64,
        abduce: false,
        description: "round-down shift pair `(x >> 3) << 3` -> `x & ~7` (2 ops -> 1 op)",
    },
    Preset {
        name: "bit_clear_lsb",
        expr: "x ^ (x & (0 - x))",
        width: 64,
        abduce: false,
        description: "SWAR clear lowest set bit -> `x & (x - 1)` (3 ops -> 2 ops)",
    },
    Preset {
        name: "add_sub_cancel",
        expr: "(x + y) - y",
        width: 64,
        abduce: false,
        description: "modular add-sub inverse `(x + y) - y` -> `x`",
    },
    Preset {
        name: "abduce_and_lt",
        expr: "(x & (y - 1)) < y",
        width: 64,
        abduce: true,
        description: "abduce weakest guard making `(x & (y - 1)) < y` fold to `True` (`y != 0`)",
    },
    Preset {
        name: "abduce_shl_shr",
        expr: "(x << 3) >> 3",
        width: 64,
        abduce: true,
        description: "abduce shift-overflow guard making `(x << 3) >> 3 == x` (`x < 2^61`)",
    },
    Preset {
        name: "abduce_mul2_shr",
        expr: "(x * 2) >> 1",
        width: 64,
        abduce: true,
        description: "abduce MSB-zero guard making `(x * 2) >> 1 == x` (`x < 2^63`)",
    },
];

#[derive(Clone, Debug)]
pub(crate) struct Precond {
    pub(crate) label: String,
    pub(crate) heather_prop: String,
    pub(crate) check: PrecondKind,
}

#[derive(Clone, Debug)]
pub(crate) enum PrecondKind {
    VarNeZero(u8),
    VarPow2Nz(u8),
    VarLtConst(u8, u64),
    VarLtVar(u8, u8),
    VarMaskZero(u8, u64),
    BothLtConst(u8, u8, u64),
}

impl PrecondKind {
    fn holds(&self, vars: [u64; 3], width: u8) -> bool {
        let mask = width_mask(width);
        let v = |i: u8| vars[(i as usize).min(2)] & mask;
        match *self {
            PrecondKind::VarNeZero(i) => v(i) != 0,
            PrecondKind::VarPow2Nz(i) => {
                let x = v(i);
                x != 0 && (x & x.wrapping_sub(1)) == 0
            }
            PrecondKind::VarLtConst(i, c) => v(i) < (c & mask),
            PrecondKind::VarLtVar(i, j) => v(i) < v(j),
            PrecondKind::VarMaskZero(i, m) => (v(i) & (m & mask)) == 0,
            PrecondKind::BothLtConst(i, j, c) => v(i) < (c & mask) && v(j) < (c & mask),
        }
    }
}

fn build_precond_lattice(used_vars: &[u8], width: u8) -> Vec<Precond> {
    let ty = heather_ty(width);
    let mut out = Vec::new();
    for &i in used_vars {
        let name = var_name(i);
        out.push(Precond {
            label: format!("{name} != 0"),
            heather_prop: format!("{name}.eq_bit((0: {ty})) = False"),
            check: PrecondKind::VarNeZero(i),
        });
        for shift in [1u8, 2, 3, 4, 8] {
            if shift < width {
                let bound = 1u64 << (width - shift);
                out.push(Precond {
                    label: format!("{name} < 0x{bound:x}"),
                    heather_prop: format!("{name}.unsigned_lt_bit((0x{bound:x}: {ty})) = True"),
                    check: PrecondKind::VarLtConst(i, bound),
                });
            }
        }
        for m in [1u64, 3, 7] {
            out.push(Precond {
                label: format!("({name} & {m}) == 0"),
                heather_prop: format!("({name} & ({m}: {ty})).eq_bit((0: {ty})) = True"),
                check: PrecondKind::VarMaskZero(i, m),
            });
        }
        out.push(Precond {
            label: format!("{name} != 0 && ({name} & ({name} - 1)) == 0"),
            heather_prop: format!(
                "(!{name}.eq_bit((0: {ty})) && ({name} & ({name} - (1: {ty}))).eq_bit((0: {ty}))) = True"
            ),
            check: PrecondKind::VarPow2Nz(i),
        });
    }
    if used_vars.len() >= 2 {
        let (a, b) = (used_vars[0], used_vars[1]);
        let (na, nb) = (var_name(a), var_name(b));
        out.push(Precond {
            label: format!("{na} < {nb}"),
            heather_prop: format!("{na}.unsigned_lt_bit({nb}) = True"),
            check: PrecondKind::VarLtVar(a, b),
        });
        out.push(Precond {
            label: format!("{nb} < {na}"),
            heather_prop: format!("{nb}.unsigned_lt_bit({na}) = True"),
            check: PrecondKind::VarLtVar(b, a),
        });
        let half = 1u64 << (width - 1);
        out.push(Precond {
            label: format!("{na} < 0x{half:x} && {nb} < 0x{half:x}"),
            heather_prop: format!(
                "({na}.unsigned_lt_bit((0x{half:x}: {ty})) && {nb}.unsigned_lt_bit((0x{half:x}: {ty}))) = True"
            ),
            check: PrecondKind::BothLtConst(a, b, half),
        });
    }
    out
}

// ===========================================================================
// 5. Bottom-Up Observational-Equivalence CEGIS Superoptimizer

fn make_test_vectors(width: u8, count: usize, seed: u64) -> Vec<[u64; 3]> {
    let mask = width_mask(width);
    let edges: &[u64] = &[
        0,
        1,
        2,
        3,
        4,
        7,
        8,
        15,
        16,
        31,
        63,
        127,
        128,
        255,
        mask >> 3,
        mask >> 2,
        mask >> 1,
        (mask >> 1) + 1,
        mask.wrapping_sub(7) & mask,
        mask.wrapping_sub(1) & mask,
        mask,
        0x5555_5555_5555_5555 & mask,
        0xaaaa_aaaa_aaaa_aaaa & mask,
    ];
    let mut vecs = Vec::with_capacity(count);
    let mut r = seed;
    let mut next_r = || {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        r & mask
    };
    for i in 0..count {
        if i < edges.len() {
            let a = edges[i];
            let b = edges[(i * 5 + 1) % edges.len()];
            let c = edges[(i * 7 + 3) % edges.len()];
            vecs.push([a, b, c]);
        } else {
            vecs.push([next_r(), next_r(), next_r()]);
        }
    }
    vecs
}

#[derive(Clone, Debug)]
pub(crate) struct SuperoptCandidate {
    pub(crate) expr: Expr,
    pub(crate) cost: ExprCost,
    pub(crate) precond: Option<Precond>,
    pub(crate) coverage_pct: f64,
}

#[derive(Clone, Debug)]
pub(crate) struct SuperoptResult {
    pub(crate) target: Expr,
    pub(crate) target_cost: ExprCost,
    pub(crate) width: u8,
    pub(crate) best: Option<SuperoptCandidate>,
    pub(crate) candidates_explored: usize,
    pub(crate) unique_semantics: usize,
    pub(crate) theorem_source: Option<String>,
    pub(crate) verified: Option<Result<(), String>>,
}

pub(crate) fn superoptimize(
    target: &Expr,
    width: u8,
    max_len: usize,
    abduce: bool,
    profile: &CoreProfile,
) -> SuperoptResult {
    let target_cost = score_expr(target, profile, width);
    let mut var_set = BTreeSet::new();
    target.collect_vars(&mut var_set);
    if var_set.is_empty() {
        var_set.insert(0);
    }
    let used_vars: Vec<u8> = var_set.into_iter().collect();

    let mut const_set = BTreeSet::new();
    const_set.insert(0);
    const_set.insert(1);
    const_set.insert(width_mask(width));
    target.collect_consts(&mut const_set, width);
    let mut shift_set = BTreeSet::new();
    shift_set.insert(1);
    shift_set.insert(2);
    shift_set.insert(3);
    target.collect_shifts(&mut shift_set);
    // Add ~((1<<k)-1) masks for every shift in target (unlocks `(x >> k) << k -> x & ~mask`).
    let shifts: Vec<u8> = shift_set.into_iter().filter(|&k| k > 0 && k < width).collect();
    for &k in &shifts {
        let lo = (1u64 << k).wrapping_sub(1);
        const_set.insert((!lo) & width_mask(width));
        const_set.insert(lo & width_mask(width));
    }
    let consts: Vec<u64> = const_set.into_iter().take(10).collect();

    let fast_vecs = make_test_vectors(width, 64, 0x9e37_79b9_7f4a_7c15);
    let check_vecs = make_test_vectors(width, 512, 0xbf58_476d_1ce4_e5b9);
    let target_fast: Vec<u64> = fast_vecs.iter().map(|&v| target.eval(v, width)).collect();
    let target_check: Vec<u64> = check_vecs.iter().map(|&v| target.eval(v, width)).collect();
    let target_is_bool = target.is_bool();

    // Bottom-up observational-equivalence pools by op count (0..=max_len).
    let mut levels: Vec<Vec<(Expr, ExprCost, Vec<u64>)>> = vec![Vec::new(); max_len + 1];
    let mut seen: HashMap<Vec<u64>, (Expr, ExprCost)> = HashMap::new();
    let mut explored = 0usize;

    let consider = |expr: Expr,
                        level: usize,
                        levels: &mut [Vec<(Expr, ExprCost, Vec<u64>)>],
                        seen: &mut HashMap<Vec<u64>, (Expr, ExprCost)>,
                        explored: &mut usize| {
        *explored += 1;
        let cost = score_expr(&expr, profile, width);
        if cost.rank_key() >= target_cost.rank_key() {
            return;
        }
        let sig: Vec<u64> = fast_vecs.iter().map(|&v| expr.eval(v, width)).collect();
        if let Some((_, prev_cost)) = seen.get(&sig)
            && prev_cost.rank_key() <= cost.rank_key()
        {
            return;
        }
        seen.insert(sig.clone(), (expr.clone(), cost));
        levels[level].push((expr, cost, sig));
    };

    // Level 0: variables & constants.
    for &v in &used_vars {
        consider(Expr::Var(v), 0, &mut levels, &mut seen, &mut explored);
    }
    for &c in &consts {
        if target_is_bool && c > 1 {
            continue;
        }
        consider(Expr::Const(c), 0, &mut levels, &mut seen, &mut explored);
    }

    let bin_ops: &[BinOp] = &[BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor];

    for sz in 1..=max_len {
        let mut next_exprs: Vec<Expr> = Vec::new();
        // Unary ops & constant shifts on level sz - 1.
        for (a, _, _) in &levels[sz - 1] {
            if a.is_bool() {
                continue;
            }
            next_exprs.push(Expr::Not(Box::new(a.clone())));
            next_exprs.push(Expr::Neg(Box::new(a.clone())));
            for &k in &shifts {
                next_exprs.push(Expr::Shl(Box::new(a.clone()), k));
                next_exprs.push(Expr::Shr(Box::new(a.clone()), k));
            }
        }
        // Binary ops combining levels i + j == sz - 1 (skipping pure constant folding).
        for i in 0..sz {
            let j = sz - 1 - i;
            if i > j {
                continue;
            }
            let cap_i = levels[i].len().min(64);
            let cap_j = levels[j].len().min(64);
            for (idx_a, (a, _, _)) in levels[i].iter().take(cap_i).enumerate() {
                if a.is_bool() {
                    continue;
                }
                let start_b = if i == j { idx_a } else { 0 };
                for (b, _, _) in levels[j].iter().take(cap_j).skip(start_b) {
                    if b.is_bool() {
                        continue;
                    }
                    if matches!((a, b), (Expr::Const(_), Expr::Const(_))) {
                        continue;
                    }
                    for &op in bin_ops {
                        next_exprs.push(Expr::Bin(op, Box::new(a.clone()), Box::new(b.clone())));
                        if matches!(op, BinOp::Sub) && a != b {
                            next_exprs.push(Expr::Bin(op, Box::new(b.clone()), Box::new(a.clone())));
                        }
                    }
                    if target_is_bool && sz == max_len.min(2) {
                        next_exprs.push(Expr::Bin(BinOp::Lt, Box::new(a.clone()), Box::new(b.clone())));
                        next_exprs.push(Expr::Bin(BinOp::Eq, Box::new(a.clone()), Box::new(b.clone())));
                    }
                }
            }
        }
        for cand in next_exprs {
            consider(cand, sz, &mut levels, &mut seen, &mut explored);
        }
    }

    // 1. Check for exact unconditional rewrite matching ALL 64 fast + 512 check vectors.
    let mut best: Option<SuperoptCandidate> = None;
    if let Some((expr, cost)) = seen.get(&target_fast)
        && cost.is_strictly_cheaper_than(target_cost)
    {
        let exact = check_vecs
            .iter()
            .zip(target_check.iter())
            .all(|(&v, &want)| expr.eval(v, width) == want);
        if exact {
            best = Some(SuperoptCandidate {
                expr: expr.clone(),
                cost: *cost,
                precond: None,
                coverage_pct: 100.0,
            });
        }
    }

    // 2. If `--abduce` is enabled, search the precondition lattice for the weakest `P`
    //    making `P -> (target == cand)` strictly cheaper than both `target` and any
    //    unconditional rewrite found above.
    if abduce {
        let ceiling = best.as_ref().map(|c| c.cost).unwrap_or(target_cost);
        let lattice = build_precond_lattice(&used_vars, width);
        let mut all_cands: Vec<(Expr, ExprCost)> = seen.values().cloned().collect();
        all_cands.sort_by_key(|(_, c)| c.rank_key());

        let mut best_abduced: Option<(f64, SuperoptCandidate)> = None;
        for pre in &lattice {
            let matching_idxs: Vec<usize> = check_vecs
                .iter()
                .enumerate()
                .filter(|(_, v)| pre.check.holds(**v, width))
                .map(|(i, _)| i)
                .collect();
            if matching_idxs.len() < 16 {
                continue;
            }
            let cov = (matching_idxs.len() as f64 / check_vecs.len() as f64) * 100.0;
            for (cand_expr, cand_cost) in &all_cands {
                if !cand_cost.is_strictly_cheaper_than(ceiling) {
                    continue;
                }
                let ok = matching_idxs
                    .iter()
                    .all(|&idx| cand_expr.eval(check_vecs[idx], width) == target_check[idx]);
                if ok {
                    let better = match &best_abduced {
                        None => true,
                        Some((prev_cov, prev)) => {
                            // Prefer strictly cheaper candidate, breaking ties by highest generality (weakest precondition).
                            cand_cost.rank_key() < prev.cost.rank_key()
                                || (cand_cost.rank_key() == prev.cost.rank_key() && cov > *prev_cov + 0.1)
                        }
                    };
                    if better {
                        best_abduced = Some((
                            cov,
                            SuperoptCandidate {
                                expr: cand_expr.clone(),
                                cost: *cand_cost,
                                precond: Some(pre.clone()),
                                coverage_pct: cov,
                            },
                        ));
                    }
                    break; // all_cands is sorted cheapest-first
                }
            }
        }
        if let Some((_, c)) = best_abduced {
            best = Some(c);
        }
    }

    let theorem_source = best
        .as_ref()
        .map(|cand| emit_heather_theorem(target, cand, width, &used_vars));

    SuperoptResult {
        target: target.clone(),
        target_cost,
        width,
        best,
        candidates_explored: explored,
        unique_semantics: seen.len(),
        theorem_source,
        verified: None,
    }
}

pub(crate) fn emit_heather_theorem(
    target: &Expr,
    cand: &SuperoptCandidate,
    width: u8,
    used_vars: &[u8],
) -> String {
    let ty = heather_ty(width);
    let vars_decl: String = used_vars
        .iter()
        .map(|&i| var_name(i))
        .collect::<Vec<_>>()
        .join(", ");
    let lhs = target.fmt_heather(width);
    let rhs = if target.is_bool() {
        match cand.expr {
            Expr::Const(0) => "False".to_string(),
            Expr::Const(1) => "True".to_string(),
            _ => cand.expr.fmt_heather(width),
        }
    } else {
        cand.expr.fmt_heather(width)
    };
    let mut out = String::new();
    let _ = writeln!(out, "// Auto-synthesized by `heather obj superopt`");
    let _ = writeln!(out, "// target:    {}", target.fmt_readable(width));
    let _ = writeln!(out, "// rewrite:   {}", cand.expr.fmt_readable(width));
    if let Some(ref pre) = cand.precond {
        let _ = writeln!(out, "// abduced:   {} ({:.1}% domain coverage)", pre.label, cand.coverage_pct);
    }
    let _ = writeln!(out, "import logic;");
    let _ = writeln!(out, "import bool;");
    let _ = writeln!(out, "import nat;");
    let _ = writeln!(out, "import bitvec;");
    let _ = writeln!(out, "import bv_decide;");
    let _ = writeln!(out);
    if let Some(ref pre) = cand.precond {
        let _ = writeln!(
            out,
            "theorem superopt_rewrite({vars_decl}: {ty}, h: {}): {lhs} = {rhs} {{ by bv_decide() }}",
            pre.heather_prop
        );
    } else {
        let _ = writeln!(
            out,
            "theorem superopt_rewrite({vars_decl}: {ty}): {lhs} = {rhs} {{ by bv_decide() }}"
        );
    }
    out
}

pub(crate) fn verify_theorem_file(path: &Path, cache_dir: Option<&str>) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| format!("finding current heather binary: {e}"))?;
    let mut cmd = Command::new(exe);
    cmd.arg("check")
        .arg("--deny-axioms")
        .arg("--build-jobs")
        .arg("4")
        .arg("--limits")
        .arg("dev,cpu=30");
    if let Some(dir) = cache_dir {
        cmd.arg("--cache-dir").arg(dir);
    }
    cmd.arg(path);
    let out = cmd.output().map_err(|e| format!("running `heather check --deny-axioms`: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let msg = if !stderr.trim().is_empty() { stderr.trim() } else { stdout.trim() };
        Err(msg.lines().take(6).collect::<Vec<_>>().join(" | "))
    }
}

// ===========================================================================
// 6. Terminal & JSON Presentation

pub(crate) fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

pub(crate) fn render_terminal(res: &SuperoptResult, profile: &CoreProfile, use_color: bool) -> String {
    let label = |s: &str| color::dim(&format!("{s:<12}"), use_color);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold("superopt", use_color),
        color::dim(
            &format!(
                "[width=u{}, profile={}, explored={}, unique={}]",
                res.width, profile.name, res.candidates_explored, res.unique_semantics
            ),
            use_color,
        ),
    );
    let _ = writeln!(
        out,
        "  {} {}  {}",
        label("target:"),
        res.target.fmt_readable(res.width),
        color::dim(
            &format!(
                "(ops={}, lat={} cyc, uops={}, ~{} B)",
                res.target_cost.ops,
                res.target_cost.latency_cyc,
                res.target_cost.uops,
                res.target_cost.est_bytes
            ),
            use_color,
        ),
    );

    match &res.best {
        None => {
            let _ = writeln!(
                out,
                "  {} {}",
                label("result:"),
                color::yellow("no strictly cheaper rewrite found within search bound", use_color),
            );
        }
        Some(cand) => {
            let d_lat = cand.cost.latency_cyc as i64 - res.target_cost.latency_cyc as i64;
            let d_uops = cand.cost.uops as i64 - res.target_cost.uops as i64;
            let d_bytes = cand.cost.est_bytes as i64 - res.target_cost.est_bytes as i64;
            let _ = writeln!(
                out,
                "  {} {}  {}",
                label("rewrite:"),
                color::bold_green(&cand.expr.fmt_readable(res.width), use_color),
                color::dim(
                    &format!(
                        "(ops={}, lat={} cyc [{d_lat:+}], uops={} [{d_uops:+}], ~{} B [{d_bytes:+}])",
                        cand.cost.ops, cand.cost.latency_cyc, cand.cost.uops, cand.cost.est_bytes
                    ),
                    use_color,
                ),
            );
            if let Some(ref pre) = cand.precond {
                let _ = writeln!(
                    out,
                    "  {} {}  {}",
                    label("abduced P:"),
                    color::cyan(&pre.label, use_color),
                    color::dim(&format!("(covers {:.1}% of inputs)", cand.coverage_pct), use_color),
                );
            } else {
                let _ = writeln!(
                    out,
                    "  {} {}",
                    label("guard:"),
                    color::green("unconditional (100% of inputs)", use_color),
                );
            }
            if let Some(ref ver) = res.verified {
                match ver {
                    Ok(()) => {
                        let _ = writeln!(
                            out,
                            "  {} {}",
                            label("proof:"),
                            color::bold_green("kernel-checked by bv_decide (0 axioms)", use_color),
                        );
                    }
                    Err(e) => {
                        let _ = writeln!(
                            out,
                            "  {} {} ({e})",
                            label("proof:"),
                            color::bold_red("bv_decide verification failed", use_color),
                        );
                    }
                }
            }
            if let Some(ref src) = res.theorem_source {
                let _ = writeln!(out, "\n{}", color::dim("  emitted Heather certificate:", use_color));
                for line in src.lines() {
                    if line.starts_with("theorem ") {
                        let _ = writeln!(out, "    {}", color::cyan(line, use_color));
                    } else {
                        let _ = writeln!(out, "    {}", color::dim(line, use_color));
                    }
                }
            }
        }
    }
    out
}

pub(crate) fn render_json(res: &SuperoptResult, profile: &CoreProfile) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"schema\": \"heather.perf.superopt.v1\",");
    let _ = writeln!(out, "  \"profile\": \"{}\",", json_escape(&profile.name));
    let _ = writeln!(out, "  \"width\": {},", res.width);
    let _ = writeln!(out, "  \"target\": \"{}\",", json_escape(&res.target.fmt_readable(res.width)));
    let _ = writeln!(
        out,
        "  \"target_cost\": {{\"ops\": {}, \"latency_cyc\": {}, \"uops\": {}, \"est_bytes\": {}}},",
        res.target_cost.ops, res.target_cost.latency_cyc, res.target_cost.uops, res.target_cost.est_bytes
    );
    let _ = writeln!(out, "  \"candidates_explored\": {},", res.candidates_explored);
    let _ = writeln!(out, "  \"unique_semantics\": {},", res.unique_semantics);
    match &res.best {
        None => {
            let _ = writeln!(out, "  \"found\": false");
        }
        Some(cand) => {
            let _ = writeln!(out, "  \"found\": true,");
            let _ = writeln!(out, "  \"rewrite\": \"{}\",", json_escape(&cand.expr.fmt_readable(res.width)));
            let _ = writeln!(
                out,
                "  \"rewrite_cost\": {{\"ops\": {}, \"latency_cyc\": {}, \"uops\": {}, \"est_bytes\": {}}},",
                cand.cost.ops, cand.cost.latency_cyc, cand.cost.uops, cand.cost.est_bytes
            );
            let _ = writeln!(
                out,
                "  \"delta\": {{\"latency_cyc\": {}, \"uops\": {}, \"est_bytes\": {}}},",
                cand.cost.latency_cyc as i64 - res.target_cost.latency_cyc as i64,
                cand.cost.uops as i64 - res.target_cost.uops as i64,
                cand.cost.est_bytes as i64 - res.target_cost.est_bytes as i64,
            );
            match &cand.precond {
                None => { let _ = writeln!(out, "  \"abduced_precond\": null,"); }
                Some(pre) => {
                    let _ = writeln!(
                        out,
                        "  \"abduced_precond\": {{\"label\": \"{}\", \"heather\": \"{}\", \"coverage_pct\": {:.2}}},",
                        json_escape(&pre.label),
                        json_escape(&pre.heather_prop),
                        cand.coverage_pct,
                    );
                }
            }
            match &res.verified {
                None => { let _ = writeln!(out, "  \"verified\": null,"); }
                Some(Ok(())) => { let _ = writeln!(out, "  \"verified\": true,"); }
                Some(Err(e)) => {
                    let _ = writeln!(out, "  \"verified\": false,");
                    let _ = writeln!(out, "  \"verify_error\": \"{}\",", json_escape(e));
                }
            }
            let src = res.theorem_source.as_deref().unwrap_or("");
            let _ = writeln!(out, "  \"theorem_source\": \"{}\"", json_escape(src));
        }
    }
    let _ = writeln!(out, "}}");
    out
}

// ===========================================================================
// 7. CLI Entry Point

pub fn run(args: &[String]) -> ExitCode {
    let fail = |msg: String| {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        ExitCode::from(1)
    };

    let mut expr_str: Option<String> = None;
    let mut preset_name: Option<String> = None;
    let mut list_presets = false;
    let mut width: Option<u8> = None;
    let mut max_len: usize = 3;
    let mut abduce = false;
    let mut cpu_name = "zen3".to_string();
    let mut emit_path: Option<String> = None;
    let mut verify = false;
    let mut cache_dir: Option<String> = None;
    let mut as_json = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--expr" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                expr_str = Some(v.clone());
            }
            "--preset" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                preset_name = Some(v.clone());
            }
            "--list-presets" => list_presets = true,
            "--width" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                match v.parse::<u8>() {
                    Ok(w @ (8 | 16 | 32 | 64)) => width = Some(w),
                    _ => return fail(format!("invalid --width `{v}` (expected 8, 16, 32, or 64)")),
                }
            }
            "--max-len" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                match v.parse::<usize>() {
                    Ok(n @ 1..=4) => max_len = n,
                    _ => return fail(format!("invalid --max-len `{v}` (expected 1..=4)")),
                }
            }
            "--abduce" => abduce = true,
            "--cpu" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                cpu_name = v.clone();
            }
            "--emit" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                emit_path = Some(v.clone());
            }
            "--verify" => verify = true,
            "--cache-dir" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                cache_dir = Some(v.clone());
            }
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
            other => {
                if expr_str.is_none() {
                    expr_str = Some(other.to_string());
                } else {
                    eprintln!("{USAGE}");
                    return ExitCode::from(2);
                }
            }
        }
        i += 1;
    }

    if list_presets {
        let use_color = color::stdout_enabled();
        println!("{}", color::bold("superopt presets:", use_color));
        for p in PRESETS {
            let mode = if p.abduce { "abduce" } else { "exact " };
            println!(
                "  {:<18} [u{:<2} {mode}]  {:<24} {}",
                color::cyan(p.name, use_color),
                p.width,
                p.expr,
                color::dim(p.description, use_color),
            );
        }
        return ExitCode::SUCCESS;
    }

    let (raw_expr, eff_width, eff_abduce) = if let Some(ref pname) = preset_name {
        let Some(p) = PRESETS.iter().find(|p| p.name == pname) else {
            return fail(format!("unknown preset `{pname}` (use `--list-presets`)"));
        };
        (p.expr.to_string(), width.unwrap_or(p.width), abduce || p.abduce)
    } else if let Some(e) = expr_str {
        (e, width.unwrap_or(64), abduce)
    } else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };

    let profile = match CoreProfile::by_name(&cpu_name) {
        Ok(p) => p,
        Err(e) => return fail(e),
    };
    let target = match parse_expr(&raw_expr) {
        Ok(e) => e,
        Err(e) => return fail(format!("parsing `{raw_expr}`: {e}")),
    };

    let mut res = superoptimize(&target, eff_width, max_len, eff_abduce, &profile);

    if let Some(ref src) = res.theorem_source {
        let mut temp_file: Option<PathBuf> = None;
        let check_path = if let Some(ref dest) = emit_path {
            let p = PathBuf::from(dest);
            if let Some(parent) = p.parent()
                && !parent.as_os_str().is_empty()
                && let Err(e) = std::fs::create_dir_all(parent)
            {
                return fail(format!("creating dir {}: {e}", parent.display()));
            }
            if let Err(e) = std::fs::write(&p, src) {
                return fail(format!("writing `{dest}`: {e}"));
            }
            Some(p)
        } else if verify {
            let nonce = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let p = PathBuf::from(format!("/tmp/heather_superopt_{}_{nonce}.hthr", std::process::id()));
            if let Err(e) = std::fs::write(&p, src) {
                return fail(format!("writing temp proof `{}`: {e}", p.display()));
            }
            temp_file = Some(p.clone());
            Some(p)
        } else {
            None
        };

        if verify && let Some(ref p) = check_path {
            res.verified = Some(verify_theorem_file(p, cache_dir.as_deref()));
        }
        if let Some(tf) = temp_file {
            let _ = std::fs::remove_file(tf);
        }
    }

    if as_json {
        print!("{}", render_json(&res, &profile));
    } else {
        print!("{}", render_terminal(&res, &profile, color::stdout_enabled()));
    }

    if matches!(res.verified, Some(Err(_))) {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

// ===========================================================================
// 8. Unit Tests

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn superopt_finds_exact_rewrites_on_core_presets() {
        let zen3 = CoreProfile::zen3();
        for name in ["not_xor_neg1", "mul_pow2_add", "demorgan_and", "xor_cancel", "and_mask_shr", "bit_clear_lsb"] {
            let p = PRESETS.iter().find(|p| p.name == name).unwrap();
            let target = parse_expr(p.expr).unwrap();
            let res = superoptimize(&target, p.width, 3, p.abduce, &zen3);
            let best = res.best.as_ref().unwrap_or_else(|| panic!("preset `{name}` found no rewrite"));
            assert!(best.precond.is_none(), "preset `{name}` should be unconditional");
            assert!(best.cost.is_strictly_cheaper_than(res.target_cost), "preset `{name}` not cheaper");
            let src = res.theorem_source.as_ref().unwrap();
            assert!(src.contains("by bv_decide()"), "{src}");
        }
    }

    #[test]
    fn superopt_abduces_weakest_precondition_on_conditional_presets() {
        let zen3 = CoreProfile::zen3();
        // `(x & (y - 1)) < y` -> `True` under `y != 0`
        let t1 = parse_expr("(x & (y - 1)) < y").unwrap();
        let r1 = superoptimize(&t1, 64, 2, true, &zen3);
        let b1 = r1.best.as_ref().expect("should abduce guard for `(x & (y - 1)) < y`");
        assert_eq!(b1.expr, Expr::Const(1));
        assert_eq!(b1.precond.as_ref().unwrap().label, "y != 0");

        // `(x << 3) >> 3` -> `x` under `x < 0x2000000000000000`
        let t2 = parse_expr("(x << 3) >> 3").unwrap();
        let r2 = superoptimize(&t2, 64, 2, true, &zen3);
        let b2 = r2.best.as_ref().expect("should abduce guard for `(x << 3) >> 3`");
        assert_eq!(b2.expr, Expr::Var(0));
        assert!(b2.precond.as_ref().unwrap().label.contains("0x2000000000000000"));
    }

    #[test]
    fn superopt_plain_and_ansi_layouts_match_and_json_is_valid() {
        let zen3 = CoreProfile::zen3();
        let target = parse_expr("x * 9").unwrap();
        let res = superoptimize(&target, 64, 3, false, &zen3);
        let plain = render_terminal(&res, &zen3, false);
        let ansi = render_terminal(&res, &zen3, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert_eq!(color::strip_ansi(&ansi), plain);
        let json = render_json(&res, &zen3);
        assert!(json.contains("\"schema\": \"heather.perf.superopt.v1\""), "{json}");
        assert!(json.contains("\"found\": true"), "{json}");
    }
}
