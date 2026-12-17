//! Line-oriented DAG wire format (`.k0`) shared between Rust `K0`, Lean `K0`,
//! and the K0.5 machine checker.
//!
//! Grammar:
//! ```text
//! k0 1
//! n <tag> <args...>
//! ...
//! d <name> <ty_id> <body_id|->
//! ```
//!
//! The `n` lines define nodes 0, 1, 2, ... in order. Every child index in `n`
//! line `i` must be `< i`, guaranteeing acyclicity and O(N) non-recursive
//! decoding with full DAG sharing preserved.
//!
//! The decoder accepts exactly this, and nothing a second reader could take
//! another way (`issues/k0-check-cli-hardening.md`):
//!
//! - The file begins with the four bytes `k0 1`, and nothing but spaces and
//!   tabs follows them on the first line. (The K0.5 executable takes its
//!   input for text only when it begins with exactly those bytes, and for its
//!   binary format otherwise.)
//! - Lines end at `\n`; one `\r` before it is dropped, and a `\r` anywhere
//!   else is an error. Fields are separated by spaces and tabs only, so any
//!   other byte is part of a token.
//! - A line is blank, a comment (first token starts with `#`), an `n` line or
//!   a `d` line. An `n` line has exactly the fields its tag takes and a `d`
//!   line exactly three; a further token is an error, so a comment cannot
//!   follow a field.
//! - A number is one or more ASCII digits and fits its width. No sign, no
//!   separators.
//! - A declaration refers only to nodes defined above it, and no two
//!   declarations share a name.
//!
//! `k0_lean` applies the same rules before it decodes
//! (`lean/CoreKernel/WireLex.lean`), and `tests/conformance/` holds the
//! files both must classify alike, with what the K0.5 executable makes of
//! each. The grammar is a subset of what K0.5's parser
//! (`lib/c0/k0_5_parse.hthr`) accepts: that parser does not compare names,
//! does not refuse a certificate that declares nothing, and reads an index
//! wider than it can hold without complaint
//! (`issues/k0-5-input-validation.md`).

use std::fmt::Write as _;

use crate::expr::{Decl, Expr, Node, rc};
use crate::hash::{FastMap, FastSet};
use crate::subst::{for_each_child, map_children};

/// Maximum AST depth accepted by `decode` so untrusted `.k0` inputs cannot
/// trigger stack overflow in recursive traversals or `Rc<Node>::drop`.
pub const MAX_WIRE_DEPTH: u32 = 2048;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    BadHeader,
    DepthLimit { line: usize, max: u32 },
    Line { line: usize, msg: String },
}

impl std::fmt::Display for WireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WireError::BadHeader => write!(f, "expected the file to begin with the header `k0 1`"),
            WireError::DepthLimit { line, max } => {
                write!(f, "line {line}: AST depth exceeds limit {max}")
            }
            WireError::Line { line, msg } => write!(f, "line {line}: {msg}"),
        }
    }
}

/// Encode declarations as a self-contained `.k0` DAG document with bottom-up
/// structural hash-consing across all declarations.
pub fn encode(decls: &[Decl]) -> String {
    let mut out = String::from("k0 1\n");
    let mut ptr_intern: FastMap<usize, u32> = FastMap::default();
    let mut struct_intern: FastMap<String, u32> = FastMap::default();
    let mut next_id: u32 = 0;

    fn emit(
        e: &Expr,
        ptr_intern: &mut FastMap<usize, u32>,
        struct_intern: &mut FastMap<String, u32>,
        next_id: &mut u32,
        out: &mut String,
    ) -> u32 {
        let key = e.ptr_id();
        if let Some(&id) = ptr_intern.get(&key) {
            return id;
        }
        let line = match &**e {
            Node::Var(i) => format!("var {i}"),
            Node::Const(c) => format!("const {c}"),
            Node::Sort(l) => format!("sort {l}"),
            Node::Pi(a, b) => {
                let (ia, ib) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("pi {ia} {ib}")
            }
            Node::Lam(a, b) => {
                let (ia, ib) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("lam {ia} {ib}")
            }
            Node::App(a, b) => {
                let (ia, ib) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("app {ia} {ib}")
            }
            Node::Sigma(a, b) => {
                let (ia, ib) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("sigma {ia} {ib}")
            }
            Node::Pair(at, bt, a, b) => {
                let (iat, ibt, ia, ib) = (
                    emit(at, ptr_intern, struct_intern, next_id, out),
                    emit(bt, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("pair {iat} {ibt} {ia} {ib}")
            }
            Node::Fst(p) => format!("fst {}", emit(p, ptr_intern, struct_intern, next_id, out)),
            Node::Snd(p) => format!("snd {}", emit(p, ptr_intern, struct_intern, next_id, out)),
            Node::Unit(l) => format!("unit {l}"),
            Node::Triv(l) => format!("triv {l}"),
            Node::Empty(l) => format!("empty {l}"),
            Node::ElimEmpty(m, s) => {
                let (im, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("elim_empty {im} {is}")
            }
            Node::Sum(a, b) => {
                let (ia, ib) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("sum {ia} {ib}")
            }
            Node::Inl(a, b, x) => {
                let (ia, ib, ix) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                    emit(x, ptr_intern, struct_intern, next_id, out),
                );
                format!("inl {ia} {ib} {ix}")
            }
            Node::Inr(a, b, y) => {
                let (ia, ib, iy) = (
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                    emit(y, ptr_intern, struct_intern, next_id, out),
                );
                format!("inr {ia} {ib} {iy}")
            }
            Node::Case(m, cl, cr, s) => {
                let (im, il, ir, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(cl, ptr_intern, struct_intern, next_id, out),
                    emit(cr, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("case {im} {il} {ir} {is}")
            }
            Node::Nat => "nat".to_string(),
            Node::Zero => "zero".to_string(),
            Node::NatLit(n) => format!("nat_lit {n}"),
            Node::Succ(n) => format!("succ {}", emit(n, ptr_intern, struct_intern, next_id, out)),
            Node::ElimNat(m, b, st, s) => {
                let (im, ib, ist, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                    emit(st, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("elim_nat {im} {ib} {ist} {is}")
            }
            Node::Id(t, a, b) => {
                let (it, ia, ib) = (
                    emit(t, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("id {it} {ia} {ib}")
            }
            Node::Refl(t, a) => {
                let (it, ia) = (
                    emit(t, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                );
                format!("refl {it} {ia}")
            }
            Node::J(m, b, eq) => {
                let (im, ib, ie) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                    emit(eq, ptr_intern, struct_intern, next_id, out),
                );
                format!("j {im} {ib} {ie}")
            }
            Node::SEq(t, a, b) => {
                let (it, ia, ib) = (
                    emit(t, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(b, ptr_intern, struct_intern, next_id, out),
                );
                format!("seq {it} {ia} {ib}")
            }
            Node::SRefl(t, a) => {
                let (it, ia) = (
                    emit(t, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                );
                format!("srefl {it} {ia}")
            }
            Node::SEmpty(l) => format!("sempty {l}"),
            Node::ElimSEmpty(m, s) => {
                let (im, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("elim_sempty {im} {is}")
            }
            Node::Squash(a) => {
                format!("squash {}", emit(a, ptr_intern, struct_intern, next_id, out))
            }
            Node::MkSquash(t, a) => {
                let (it, ia) = (
                    emit(t, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                );
                format!("mk_squash {it} {ia}")
            }
            Node::ElimSquash(m, c, s) => {
                let (im, ic, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(c, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("elim_squash {im} {ic} {is}")
            }
            Node::UnsquashEmpty(s) => format!(
                "unsquash_empty {}",
                emit(s, ptr_intern, struct_intern, next_id, out)
            ),
            Node::W(s, p) => {
                let (is, ip) = (
                    emit(s, ptr_intern, struct_intern, next_id, out),
                    emit(p, ptr_intern, struct_intern, next_id, out),
                );
                format!("w {is} {ip}")
            }
            Node::Sup(s, p, a, f) => {
                let (is, ip, ia, if_) = (
                    emit(s, ptr_intern, struct_intern, next_id, out),
                    emit(p, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(f, ptr_intern, struct_intern, next_id, out),
                );
                format!("sup {is} {ip} {ia} {if_}")
            }
            Node::ElimW(m, st, s) => {
                let (im, ist, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(st, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("elim_w {im} {ist} {is}")
            }
            Node::Wf(l, s, n) => {
                let (is, in_) = (
                    emit(s, ptr_intern, struct_intern, next_id, out),
                    emit(n, ptr_intern, struct_intern, next_id, out),
                );
                format!("wf {l} {is} {in_}")
            }
            Node::Supf(l, s, n, a, cs) => {
                let (is, in_, ia, ics) = (
                    emit(s, ptr_intern, struct_intern, next_id, out),
                    emit(n, ptr_intern, struct_intern, next_id, out),
                    emit(a, ptr_intern, struct_intern, next_id, out),
                    emit(cs, ptr_intern, struct_intern, next_id, out),
                );
                format!("supf {l} {is} {in_} {ia} {ics}")
            }
            Node::ElimWf(m, st, s) => {
                let (im, ist, is) = (
                    emit(m, ptr_intern, struct_intern, next_id, out),
                    emit(st, ptr_intern, struct_intern, next_id, out),
                    emit(s, ptr_intern, struct_intern, next_id, out),
                );
                format!("elim_wf {im} {ist} {is}")
            }
        };
        if let Some(&id) = struct_intern.get(&line) {
            ptr_intern.insert(key, id);
            return id;
        }
        let id = *next_id;
        *next_id += 1;
        let _ = writeln!(out, "n {line}");
        struct_intern.insert(line, id);
        ptr_intern.insert(key, id);
        id
    }

    let mut decl_lines = Vec::with_capacity(decls.len());
    for d in decls {
        let ty_id = emit(&d.ty, &mut ptr_intern, &mut struct_intern, &mut next_id, &mut out);
        let body_id = d
            .body
            .as_ref()
            .map(|b| emit(b, &mut ptr_intern, &mut struct_intern, &mut next_id, &mut out));
        let clean_name: String = d
            .name
            .chars()
            .map(|c| if c.is_whitespace() { '_' } else { c })
            .collect();
        let name = if clean_name.is_empty() { "_".to_string() } else { clean_name };
        decl_lines.push((name, ty_id, body_id));
    }
    for (name, ty_id, body_id) in decl_lines {
        match body_id {
            Some(b) => {
                let _ = writeln!(out, "d {name} {ty_id} {b}");
            }
            None => {
                let _ = writeln!(out, "d {name} {ty_id} -");
            }
        }
    }
    out
}

/// Encode declarations directly into the native `K0.5` binary arena format (`.k0b`)
/// consumed by the standalone static Linux x86-64 `./k0_5` checker on `stdin`:
/// - 40-byte header: `[n_nodes, MAX_WIRE_DEPTH, n_decls, fuel_per_decl, mode]` (LE `u64`s;
///   `mode = 0` strict zero-axiom, `mode = 3` allow-axioms)
/// - `n_nodes × 64 B` flat arena (`[tag, aux, c0, c1, c2, c3, 0, 0]` LE `u64`s,
///   matching `lib/c0/k0_5_arena.hthr`'s 40-tag layout with structural hash-consing)
/// - `n_decls × 24 B` decl table (`[ty_id, body_id_or_u64_max, 0]` LE `u64`s)
pub fn encode_bin(decls: &[Decl], fuel_per_decl: u64, allow_axioms: bool) -> Vec<u8> {
    type RawNode = [u64; 6];
    let mut ptr_intern: FastMap<usize, u64> = FastMap::default();
    let mut struct_intern: FastMap<RawNode, u64> = FastMap::default();
    let mut nodes: Vec<RawNode> = Vec::new();

    fn emit(
        e: &Expr,
        ptr_intern: &mut FastMap<usize, u64>,
        struct_intern: &mut FastMap<RawNode, u64>,
        nodes: &mut Vec<RawNode>,
    ) -> u64 {
        let key = e.ptr_id();
        if let Some(&id) = ptr_intern.get(&key) {
            return id;
        }
        let raw: RawNode = match &**e {
            Node::Var(i) => [0, u64::from(*i), 0, 0, 0, 0],
            Node::Const(c) => [1, u64::from(*c), 0, 0, 0, 0],
            Node::Sort(l) => [2, *l, 0, 0, 0, 0],
            Node::Unit(l) => [3, *l, 0, 0, 0, 0],
            Node::Triv(l) => [4, *l, 0, 0, 0, 0],
            Node::Empty(l) => [5, *l, 0, 0, 0, 0],
            Node::Nat => [6, 0, 0, 0, 0, 0],
            Node::Zero => [7, 0, 0, 0, 0, 0],
            Node::NatLit(n) => [8, *n, 0, 0, 0, 0],
            Node::SEmpty(l) => [9, *l, 0, 0, 0, 0],
            Node::Fst(p) => [10, 0, emit(p, ptr_intern, struct_intern, nodes), 0, 0, 0],
            Node::Snd(p) => [11, 0, emit(p, ptr_intern, struct_intern, nodes), 0, 0, 0],
            Node::Succ(n) => [12, 0, emit(n, ptr_intern, struct_intern, nodes), 0, 0, 0],
            Node::Squash(a) => [13, 0, emit(a, ptr_intern, struct_intern, nodes), 0, 0, 0],
            Node::UnsquashEmpty(s) => [14, 0, emit(s, ptr_intern, struct_intern, nodes), 0, 0, 0],
            Node::App(a, b) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                [15, 0, c0, c1, 0, 0]
            }
            Node::Sum(a, b) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                [16, 0, c0, c1, 0, 0]
            }
            Node::Refl(t, a) => {
                let c0 = emit(t, ptr_intern, struct_intern, nodes);
                let c1 = emit(a, ptr_intern, struct_intern, nodes);
                [17, 0, c0, c1, 0, 0]
            }
            Node::SRefl(t, a) => {
                let c0 = emit(t, ptr_intern, struct_intern, nodes);
                let c1 = emit(a, ptr_intern, struct_intern, nodes);
                [18, 0, c0, c1, 0, 0]
            }
            Node::MkSquash(t, a) => {
                let c0 = emit(t, ptr_intern, struct_intern, nodes);
                let c1 = emit(a, ptr_intern, struct_intern, nodes);
                [19, 0, c0, c1, 0, 0]
            }
            Node::Pi(a, b) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                [20, 0, c0, c1, 0, 0]
            }
            Node::Lam(a, b) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                [21, 0, c0, c1, 0, 0]
            }
            Node::Sigma(a, b) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                [22, 0, c0, c1, 0, 0]
            }
            Node::W(s, p) => {
                let c0 = emit(s, ptr_intern, struct_intern, nodes);
                let c1 = emit(p, ptr_intern, struct_intern, nodes);
                [23, 0, c0, c1, 0, 0]
            }
            Node::Wf(l, s, n) => {
                let c0 = emit(s, ptr_intern, struct_intern, nodes);
                let c1 = emit(n, ptr_intern, struct_intern, nodes);
                [24, *l, c0, c1, 0, 0]
            }
            Node::ElimEmpty(m, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(s, ptr_intern, struct_intern, nodes);
                [25, 0, c0, c1, 0, 0]
            }
            Node::ElimSEmpty(m, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(s, ptr_intern, struct_intern, nodes);
                [26, 0, c0, c1, 0, 0]
            }
            Node::Inl(a, b, x) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                let c2 = emit(x, ptr_intern, struct_intern, nodes);
                [27, 0, c0, c1, c2, 0]
            }
            Node::Inr(a, b, y) => {
                let c0 = emit(a, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                let c2 = emit(y, ptr_intern, struct_intern, nodes);
                [28, 0, c0, c1, c2, 0]
            }
            Node::Id(t, a, b) => {
                let c0 = emit(t, ptr_intern, struct_intern, nodes);
                let c1 = emit(a, ptr_intern, struct_intern, nodes);
                let c2 = emit(b, ptr_intern, struct_intern, nodes);
                [29, 0, c0, c1, c2, 0]
            }
            Node::SEq(t, a, b) => {
                let c0 = emit(t, ptr_intern, struct_intern, nodes);
                let c1 = emit(a, ptr_intern, struct_intern, nodes);
                let c2 = emit(b, ptr_intern, struct_intern, nodes);
                [30, 0, c0, c1, c2, 0]
            }
            Node::J(m, b, eq) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                let c2 = emit(eq, ptr_intern, struct_intern, nodes);
                [31, 0, c0, c1, c2, 0]
            }
            Node::ElimSquash(m, c, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(c, ptr_intern, struct_intern, nodes);
                let c2 = emit(s, ptr_intern, struct_intern, nodes);
                [32, 0, c0, c1, c2, 0]
            }
            Node::ElimW(m, st, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(st, ptr_intern, struct_intern, nodes);
                let c2 = emit(s, ptr_intern, struct_intern, nodes);
                [33, 0, c0, c1, c2, 0]
            }
            Node::ElimWf(m, st, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(st, ptr_intern, struct_intern, nodes);
                let c2 = emit(s, ptr_intern, struct_intern, nodes);
                [34, 0, c0, c1, c2, 0]
            }
            Node::Pair(at, bt, a, b) => {
                let c0 = emit(at, ptr_intern, struct_intern, nodes);
                let c1 = emit(bt, ptr_intern, struct_intern, nodes);
                let c2 = emit(a, ptr_intern, struct_intern, nodes);
                let c3 = emit(b, ptr_intern, struct_intern, nodes);
                [35, 0, c0, c1, c2, c3]
            }
            Node::Sup(s, p, a, f) => {
                let c0 = emit(s, ptr_intern, struct_intern, nodes);
                let c1 = emit(p, ptr_intern, struct_intern, nodes);
                let c2 = emit(a, ptr_intern, struct_intern, nodes);
                let c3 = emit(f, ptr_intern, struct_intern, nodes);
                [36, 0, c0, c1, c2, c3]
            }
            Node::Supf(l, s, n, a, cs) => {
                let c0 = emit(s, ptr_intern, struct_intern, nodes);
                let c1 = emit(n, ptr_intern, struct_intern, nodes);
                let c2 = emit(a, ptr_intern, struct_intern, nodes);
                let c3 = emit(cs, ptr_intern, struct_intern, nodes);
                [37, *l, c0, c1, c2, c3]
            }
            Node::Case(m, cl, cr, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(cl, ptr_intern, struct_intern, nodes);
                let c2 = emit(cr, ptr_intern, struct_intern, nodes);
                let c3 = emit(s, ptr_intern, struct_intern, nodes);
                [38, 0, c0, c1, c2, c3]
            }
            Node::ElimNat(m, b, st, s) => {
                let c0 = emit(m, ptr_intern, struct_intern, nodes);
                let c1 = emit(b, ptr_intern, struct_intern, nodes);
                let c2 = emit(st, ptr_intern, struct_intern, nodes);
                let c3 = emit(s, ptr_intern, struct_intern, nodes);
                [39, 0, c0, c1, c2, c3]
            }
        };
        let id = if let Some(&existing) = struct_intern.get(&raw) {
            existing
        } else {
            let id = nodes.len() as u64;
            nodes.push(raw);
            struct_intern.insert(raw, id);
            id
        };
        ptr_intern.insert(key, id);
        id
    }

    let mut decl_pairs: Vec<(u64, u64)> = Vec::with_capacity(decls.len());
    for d in decls {
        let ty_id = emit(&d.ty, &mut ptr_intern, &mut struct_intern, &mut nodes);
        let body_id = match &d.body {
            Some(b) => emit(b, &mut ptr_intern, &mut struct_intern, &mut nodes),
            None => u64::MAX,
        };
        decl_pairs.push((ty_id, body_id));
    }

    let total_bytes = 40 + nodes.len() * 64 + decl_pairs.len() * 24;
    let mut out = Vec::with_capacity(total_bytes);
    let mode: u64 = if allow_axioms { 3 } else { 0 };
    for w in [
        nodes.len() as u64,
        u64::from(MAX_WIRE_DEPTH),
        decl_pairs.len() as u64,
        fuel_per_decl,
        mode,
    ] {
        out.extend_from_slice(&w.to_le_bytes());
    }
    for raw in &nodes {
        for w in raw {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    }
    for (ty_id, body_id) in decl_pairs {
        out.extend_from_slice(&ty_id.to_le_bytes());
        out.extend_from_slice(&body_id.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    }
    out
}

/// Untrusted helper: prune `decls` to the exact transitive dependency cone of
/// `roots`, renumbering `Const` indices densely in topological order.
///
/// The pruned slice is still checked from scratch by `check_env`.
pub fn prune(decls: &[Decl], roots: &[usize]) -> Vec<Decl> {
    fn collect(e: &Expr, seen: &mut FastSet<usize>, out: &mut Vec<usize>) {
        if !seen.insert(e.ptr_id()) {
            return;
        }
        if let Node::Const(id) = &**e {
            out.push(*id as usize);
            return;
        }
        for_each_child(e, |c, _| collect(c, seen, out));
    }

    fn remap_expr(e: &Expr, remap: &[Option<u32>], memo: &mut FastMap<usize, Expr>) -> Expr {
        let ptr = e.ptr_id();
        if let Some(hit) = memo.get(&ptr) {
            return hit.clone();
        }
        let out = match &**e {
            Node::Const(id) => rc(Node::Const(
                remap[*id as usize].expect("reachable const must be remapped"),
            )),
            other => rc(map_children(other, |c, _| remap_expr(c, remap, memo))),
        };
        memo.insert(ptr, out.clone());
        out
    }

    let mut needed = vec![false; decls.len()];
    let mut stack: Vec<usize> = roots.iter().copied().filter(|&i| i < decls.len()).collect();
    while let Some(i) = stack.pop() {
        if needed[i] {
            continue;
        }
        needed[i] = true;
        let mut seen = FastSet::default();
        let mut deps = Vec::new();
        collect(&decls[i].ty, &mut seen, &mut deps);
        if let Some(body) = &decls[i].body {
            collect(body, &mut seen, &mut deps);
        }
        for d in deps {
            if d < i && !needed[d] {
                stack.push(d);
            }
        }
    }

    let mut remap: Vec<Option<u32>> = vec![None; decls.len()];
    let mut out = Vec::new();
    let mut memo = FastMap::default();
    for (old, d) in decls.iter().enumerate() {
        if !needed[old] {
            continue;
        }
        let new_id = out.len() as u32;
        let ty = remap_expr(&d.ty, &remap, &mut memo);
        let body = d.body.as_ref().map(|b| remap_expr(b, &remap, &mut memo));
        remap[old] = Some(new_id);
        out.push(Decl {
            name: d.name.clone(),
            ty,
            body,
        });
    }
    out
}

/// Flat `Send + Sync` DAG node parsed from a `.k0` wire file.
///
/// Every child index is strictly less than the node's own index in
/// `WireProgram::nodes`, guaranteeing acyclicity and O(N) non-recursive
/// materialization into thread-local `Rc`-backed `Expr` graphs with zero
/// atomic reference-counting overhead.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireNode {
    Var(u32),
    Const(u32),
    Sort(u64),
    Pi(u32, u32),
    Lam(u32, u32),
    App(u32, u32),
    Sigma(u32, u32),
    Pair(u32, u32, u32, u32),
    Fst(u32),
    Snd(u32),
    Unit(u64),
    Triv(u64),
    Empty(u64),
    ElimEmpty(u32, u32),
    Sum(u32, u32),
    Inl(u32, u32, u32),
    Inr(u32, u32, u32),
    Case(u32, u32, u32, u32),
    Nat,
    Zero,
    NatLit(u64),
    Succ(u32),
    ElimNat(u32, u32, u32, u32),
    Id(u32, u32, u32),
    Refl(u32, u32),
    J(u32, u32, u32),
    SEq(u32, u32, u32),
    SRefl(u32, u32),
    SEmpty(u64),
    ElimSEmpty(u32, u32),
    Squash(u32),
    MkSquash(u32, u32),
    ElimSquash(u32, u32, u32),
    UnsquashEmpty(u32),
    W(u32, u32),
    Sup(u32, u32, u32, u32),
    ElimW(u32, u32, u32),
    Wf(u64, u32, u32),
    Supf(u64, u32, u32, u32, u32),
    ElimWf(u32, u32, u32),
}

/// Flat `Send + Sync` declaration entry referencing indices in `WireProgram::nodes`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireDecl {
    pub name: String,
    pub ty: u32,
    pub body: Option<u32>,
}

/// Parsed `.k0` DAG document ready to share read-only across worker threads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireProgram {
    pub nodes: Vec<WireNode>,
    pub decls: Vec<WireDecl>,
}

impl WireProgram {
    /// Materialize this acyclic DAG into thread-local `Rc`-shared `Decl`s in O(|nodes|).
    pub fn materialize(&self) -> Vec<Decl> {
        let mut exprs: Vec<Expr> = Vec::with_capacity(self.nodes.len());
        for &wn in &self.nodes {
            let g = |id: u32| exprs[id as usize].clone();
            let node = match wn {
                WireNode::Var(i) => Node::Var(i),
                WireNode::Const(c) => Node::Const(c),
                WireNode::Sort(l) => Node::Sort(l),
                WireNode::Pi(a, b) => Node::Pi(g(a), g(b)),
                WireNode::Lam(a, b) => Node::Lam(g(a), g(b)),
                WireNode::App(a, b) => Node::App(g(a), g(b)),
                WireNode::Sigma(a, b) => Node::Sigma(g(a), g(b)),
                WireNode::Pair(a, b, c, d) => Node::Pair(g(a), g(b), g(c), g(d)),
                WireNode::Fst(p) => Node::Fst(g(p)),
                WireNode::Snd(p) => Node::Snd(g(p)),
                WireNode::Unit(l) => Node::Unit(l),
                WireNode::Triv(l) => Node::Triv(l),
                WireNode::Empty(l) => Node::Empty(l),
                WireNode::ElimEmpty(m, s) => Node::ElimEmpty(g(m), g(s)),
                WireNode::Sum(a, b) => Node::Sum(g(a), g(b)),
                WireNode::Inl(a, b, x) => Node::Inl(g(a), g(b), g(x)),
                WireNode::Inr(a, b, y) => Node::Inr(g(a), g(b), g(y)),
                WireNode::Case(m, cl, cr, s) => Node::Case(g(m), g(cl), g(cr), g(s)),
                WireNode::Nat => Node::Nat,
                WireNode::Zero => Node::Zero,
                WireNode::NatLit(n) => Node::NatLit(n),
                WireNode::Succ(n) => Node::Succ(g(n)),
                WireNode::ElimNat(m, b, st, s) => Node::ElimNat(g(m), g(b), g(st), g(s)),
                WireNode::Id(t, a, b) => Node::Id(g(t), g(a), g(b)),
                WireNode::Refl(t, a) => Node::Refl(g(t), g(a)),
                WireNode::J(m, b, eq) => Node::J(g(m), g(b), g(eq)),
                WireNode::SEq(t, a, b) => Node::SEq(g(t), g(a), g(b)),
                WireNode::SRefl(t, a) => Node::SRefl(g(t), g(a)),
                WireNode::SEmpty(l) => Node::SEmpty(l),
                WireNode::ElimSEmpty(m, s) => Node::ElimSEmpty(g(m), g(s)),
                WireNode::Squash(a) => Node::Squash(g(a)),
                WireNode::MkSquash(t, a) => Node::MkSquash(g(t), g(a)),
                WireNode::ElimSquash(m, c, s) => Node::ElimSquash(g(m), g(c), g(s)),
                WireNode::UnsquashEmpty(s) => Node::UnsquashEmpty(g(s)),
                WireNode::W(s, p) => Node::W(g(s), g(p)),
                WireNode::Sup(s, p, a, f) => Node::Sup(g(s), g(p), g(a), g(f)),
                WireNode::ElimW(m, st, s) => Node::ElimW(g(m), g(st), g(s)),
                WireNode::Wf(l, s, n) => Node::Wf(l, g(s), g(n)),
                WireNode::Supf(l, s, n, a, cs) => Node::Supf(l, g(s), g(n), g(a), g(cs)),
                WireNode::ElimWf(m, st, s) => Node::ElimWf(g(m), g(st), g(s)),
            };
            exprs.push(rc(node));
        }
        self.decls
            .iter()
            .map(|d| Decl {
                name: d.name.clone(),
                ty: exprs[d.ty as usize].clone(),
                body: d.body.map(|b| exprs[b as usize].clone()),
            })
            .collect()
    }

    /// Format a declaration's type statement with human-readable global names
    /// (bounded to `max_depth` and `max_chars` so DAG-shared types stay readable).
    pub fn format_decl_type(&self, idx: usize, max_depth: usize, max_chars: usize) -> String {
        let Some(d) = self.decls.get(idx) else {
            return "<out-of-range>".to_string();
        };
        let mut out = String::new();
        self.fmt_node(d.ty, 0, max_depth, max_chars, &mut out);
        out
    }

    fn fmt_node(
        &self,
        id: u32,
        depth: usize,
        max_depth: usize,
        max_chars: usize,
        out: &mut String,
    ) {
        if out.len() >= max_chars {
            return;
        }
        if depth >= max_depth {
            out.push_str("...");
            return;
        }
        let Some(&wn) = self.nodes.get(id as usize) else {
            let _ = write!(out, "<?>");
            return;
        };
        match wn {
            WireNode::Var(i) => {
                let _ = write!(out, "#{i}");
            }
            WireNode::Const(c) => {
                if let Some(d) = self.decls.get(c as usize) {
                    out.push_str(&d.name);
                } else {
                    let _ = write!(out, "@{c}");
                }
            }
            WireNode::Sort(l) => {
                let _ = write!(out, "Type({l})");
            }
            WireNode::Pi(a, b) => {
                out.push_str("(Pi ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(" -> ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Lam(a, b) => {
                out.push_str("(lam ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(" => ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::App(f, a) => {
                out.push('(');
                self.fmt_node(f, depth + 1, max_depth, max_chars, out);
                out.push(' ');
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Sigma(a, b) => {
                out.push_str("(Sigma ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(", ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Pair(_, _, a, b) => {
                out.push('<');
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(", ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push('>');
            }
            WireNode::Fst(p) => {
                out.push_str("(fst ");
                self.fmt_node(p, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Snd(p) => {
                out.push_str("(snd ");
                self.fmt_node(p, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Unit(l) => {
                let _ = write!(out, "Unit({l})");
            }
            WireNode::Triv(l) => {
                let _ = write!(out, "triv({l})");
            }
            WireNode::Empty(l) => {
                let _ = write!(out, "Empty({l})");
            }
            WireNode::ElimEmpty(_, s) => {
                out.push_str("(elim_Empty ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Sum(a, b) => {
                out.push('(');
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(" + ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Inl(_, _, x) => {
                out.push_str("(inl ");
                self.fmt_node(x, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Inr(_, _, y) => {
                out.push_str("(inr ");
                self.fmt_node(y, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Case(_, _, _, s) => {
                out.push_str("(case ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Nat => out.push_str("Nat"),
            WireNode::Zero => out.push('0'),
            WireNode::NatLit(n) => {
                let _ = write!(out, "{n}");
            }
            WireNode::Succ(n) => {
                out.push_str("(S ");
                self.fmt_node(n, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::ElimNat(_, _, _, s) => {
                out.push_str("(elim_Nat ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Id(_, a, b) => {
                out.push('(');
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(" = ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Refl(_, a) => {
                out.push_str("(refl ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::J(_, _, eq) => {
                out.push_str("(J ");
                self.fmt_node(eq, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::SEq(_, a, b) => {
                out.push('(');
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str(" == ");
                self.fmt_node(b, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::SRefl(_, a) => {
                out.push_str("(srefl ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::SEmpty(l) => {
                let _ = write!(out, "SEmpty({l})");
            }
            WireNode::ElimSEmpty(_, s) => {
                out.push_str("(elim_SEmpty ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Squash(a) => {
                out.push_str("||");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push_str("||");
            }
            WireNode::MkSquash(_, a) => {
                out.push_str("(squash ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::ElimSquash(_, _, s) => {
                out.push_str("(elim_Squash ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::UnsquashEmpty(s) => {
                out.push_str("(unsquash_empty ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::W(s, p) => {
                out.push_str("(W ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(' ');
                self.fmt_node(p, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Sup(_, _, a, f) => {
                out.push_str("(sup ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push(' ');
                self.fmt_node(f, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::ElimW(_, _, s) => {
                out.push_str("(elim_W ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Wf(l, s, n) => {
                let _ = write!(out, "(Wf({l}) ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(' ');
                self.fmt_node(n, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::Supf(l, _, _, a, cs) => {
                let _ = write!(out, "(supf({l}) ");
                self.fmt_node(a, depth + 1, max_depth, max_chars, out);
                out.push(' ');
                self.fmt_node(cs, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
            WireNode::ElimWf(_, _, s) => {
                out.push_str("(elim_Wf ");
                self.fmt_node(s, depth + 1, max_depth, max_chars, out);
                out.push(')');
            }
        }
        if out.len() >= max_chars {
            out.truncate(max_chars);
            out.push_str("...");
        }
    }
}

/// The fields of one line: maximal runs of bytes other than space and tab,
/// after one trailing `\r` is dropped.
fn wire_tokens(line: &str) -> impl Iterator<Item = &str> {
    line.strip_suffix('\r')
        .unwrap_or(line)
        .split([' ', '\t'])
        .filter(|t| !t.is_empty())
}

/// Whether `line` is the header: the bytes `k0 1`, then spaces and tabs only,
/// then at most one `\r`.
fn wire_header(line: &str) -> bool {
    line.strip_suffix('\r')
        .unwrap_or(line)
        .strip_prefix("k0 1")
        .is_some_and(|rest| rest.bytes().all(|b| b == b' ' || b == b'\t'))
}

/// A number as the wire spells it: ASCII digits only, within `u64`.
fn wire_u64(tok: &str) -> Option<u64> {
    if tok.is_empty() || !tok.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    tok.parse().ok()
}

/// Parse a `.k0` DAG document into a flat `Send + Sync` `WireProgram`.
pub fn decode_wire(input: &str) -> Result<WireProgram, WireError> {
    let mut lines = input.split('\n').enumerate();
    let Some((_, header)) = lines.next() else {
        return Err(WireError::BadHeader);
    };
    if !wire_header(header) {
        return Err(WireError::BadHeader);
    }

    let mut nodes: Vec<WireNode> = Vec::new();
    let mut depths: Vec<u32> = Vec::new();
    let mut decls: Vec<WireDecl> = Vec::new();
    let mut names: FastSet<String> = FastSet::default();

    for (idx, raw) in lines {
        let line_no = idx + 1;
        let err = |msg: &str| WireError::Line {
            line: line_no,
            msg: msg.to_string(),
        };
        // One carriage return may close a line; anywhere else it would be a
        // separator to one reader and part of a token to another.
        if raw.strip_suffix('\r').unwrap_or(raw).contains('\r') {
            return Err(err("carriage return inside a line"));
        }
        let toks: Vec<&str> = wire_tokens(raw).collect();
        if toks.is_empty() || toks[0].starts_with('#') {
            continue;
        }
        // The fields a line's tag reads, counted so that a token past the
        // last one is an error and not ignored.
        let used = std::cell::Cell::new(2usize);
        let field = |i: usize, missing: &str| -> Result<&str, WireError> {
            used.set(used.get().max(i + 1));
            toks.get(i).copied().ok_or_else(|| err(missing))
        };
        let get_u32 = |i: usize| -> Result<u32, WireError> {
            wire_u64(field(i, "missing u32")?)
                .and_then(|v| u32::try_from(v).ok())
                .ok_or_else(|| err("invalid u32"))
        };
        let get_u64 = |i: usize| -> Result<u64, WireError> {
            wire_u64(field(i, "missing u64")?).ok_or_else(|| err("invalid u64"))
        };
        let mut max_child_depth: u32 = 0;
        let mut get_node = |i: usize, depths: &[u32]| -> Result<u32, WireError> {
            let id = get_u32(i)?;
            let d = *depths
                .get(id as usize)
                .ok_or_else(|| err("node index out of range"))?;
            max_child_depth = max_child_depth.max(d);
            Ok(id)
        };

        match toks[0] {
            "n" => {
                let tag = field(1, "missing node tag")?;
                let node = match tag {
                    "var" => WireNode::Var(get_u32(2)?),
                    "const" => WireNode::Const(get_u32(2)?),
                    "sort" => WireNode::Sort(get_u64(2)?),
                    "pi" => WireNode::Pi(get_node(2, &depths)?, get_node(3, &depths)?),
                    "lam" => WireNode::Lam(get_node(2, &depths)?, get_node(3, &depths)?),
                    "app" => WireNode::App(get_node(2, &depths)?, get_node(3, &depths)?),
                    "sigma" => WireNode::Sigma(get_node(2, &depths)?, get_node(3, &depths)?),
                    "pair" => WireNode::Pair(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                        get_node(5, &depths)?,
                    ),
                    "fst" => WireNode::Fst(get_node(2, &depths)?),
                    "snd" => WireNode::Snd(get_node(2, &depths)?),
                    "unit" => WireNode::Unit(get_u64(2)?),
                    "triv" => WireNode::Triv(get_u64(2)?),
                    "empty" => WireNode::Empty(get_u64(2)?),
                    "elim_empty" => {
                        WireNode::ElimEmpty(get_node(2, &depths)?, get_node(3, &depths)?)
                    }
                    "sum" => WireNode::Sum(get_node(2, &depths)?, get_node(3, &depths)?),
                    "inl" => WireNode::Inl(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "inr" => WireNode::Inr(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "case" => WireNode::Case(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                        get_node(5, &depths)?,
                    ),
                    "nat" => WireNode::Nat,
                    "zero" => WireNode::Zero,
                    "nat_lit" => WireNode::NatLit(get_u64(2)?),
                    "succ" => WireNode::Succ(get_node(2, &depths)?),
                    "elim_nat" => WireNode::ElimNat(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                        get_node(5, &depths)?,
                    ),
                    "id" => WireNode::Id(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "refl" => WireNode::Refl(get_node(2, &depths)?, get_node(3, &depths)?),
                    "j" => WireNode::J(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "seq" => WireNode::SEq(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "srefl" => WireNode::SRefl(get_node(2, &depths)?, get_node(3, &depths)?),
                    "sempty" => WireNode::SEmpty(get_u64(2)?),
                    "elim_sempty" => {
                        WireNode::ElimSEmpty(get_node(2, &depths)?, get_node(3, &depths)?)
                    }
                    "squash" => WireNode::Squash(get_node(2, &depths)?),
                    "mk_squash" => WireNode::MkSquash(get_node(2, &depths)?, get_node(3, &depths)?),
                    "elim_squash" => WireNode::ElimSquash(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "unsquash_empty" => WireNode::UnsquashEmpty(get_node(2, &depths)?),
                    "w" => WireNode::W(get_node(2, &depths)?, get_node(3, &depths)?),
                    "sup" => WireNode::Sup(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                        get_node(5, &depths)?,
                    ),
                    "elim_w" => WireNode::ElimW(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    "wf" => WireNode::Wf(get_u64(2)?, get_node(3, &depths)?, get_node(4, &depths)?),
                    "supf" => WireNode::Supf(
                        get_u64(2)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                        get_node(5, &depths)?,
                        get_node(6, &depths)?,
                    ),
                    "elim_wf" => WireNode::ElimWf(
                        get_node(2, &depths)?,
                        get_node(3, &depths)?,
                        get_node(4, &depths)?,
                    ),
                    other => {
                        return Err(WireError::Line {
                            line: line_no,
                            msg: format!("unknown node tag `{other}`"),
                        });
                    }
                };
                if toks.len() != used.get() {
                    return Err(err("unexpected token after the node's last field"));
                }
                let depth = max_child_depth + 1;
                if depth > MAX_WIRE_DEPTH {
                    return Err(WireError::DepthLimit {
                        line: line_no,
                        max: MAX_WIRE_DEPTH,
                    });
                }
                nodes.push(node);
                depths.push(depth);
            }
            "d" => {
                let name = field(1, "missing decl name")?.to_string();
                let ty = get_node(2, &depths)?;
                let body_tok = field(3, "missing decl body")?;
                let body = if body_tok == "-" {
                    None
                } else {
                    Some(get_node(3, &depths)?)
                };
                if toks.len() != 4 {
                    return Err(err("unexpected token after the declaration's body"));
                }
                if !names.insert(name.clone()) {
                    return Err(WireError::Line {
                        line: line_no,
                        msg: format!("duplicate declaration name `{name}`"),
                    });
                }
                decls.push(WireDecl { name, ty, body });
            }
            other => {
                return Err(WireError::Line {
                    line: line_no,
                    msg: format!("expected `n` or `d`, got `{other}`"),
                });
            }
        }
    }

    Ok(WireProgram { nodes, decls })
}

/// Decode a `.k0` DAG document into declarations.
pub fn decode(input: &str) -> Result<Vec<Decl>, WireError> {
    decode_wire(input).map(|prog| prog.materialize())
}
