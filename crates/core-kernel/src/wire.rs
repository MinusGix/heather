//! Line-oriented DAG wire format (`.k0`) shared between Rust `K0`, Lean `K0`,
//! and future native checkers.
//!
//! Grammar:
//! ```text
//! k0 1
//! n <tag> <args...>           # defines node 0, 1, 2, ... (acyclic DAG)
//! ...
//! d <name> <ty_id> <body_id|->
//! ```
//!
//! Every child index in `n` line `i` must be `< i`, guaranteeing acyclicity
//! and O(N) non-recursive decoding with full DAG sharing preserved.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::expr::{Decl, Expr, Node, rc};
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
            WireError::BadHeader => write!(f, "expected header `k0 1`"),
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
    let mut ptr_intern: HashMap<usize, u32> = HashMap::new();
    let mut struct_intern: HashMap<String, u32> = HashMap::new();
    let mut next_id: u32 = 0;

    fn emit(
        e: &Expr,
        ptr_intern: &mut HashMap<usize, u32>,
        struct_intern: &mut HashMap<String, u32>,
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
    let mut ptr_intern: HashMap<usize, u64> = HashMap::new();
    let mut struct_intern: HashMap<RawNode, u64> = HashMap::new();
    let mut nodes: Vec<RawNode> = Vec::new();

    fn emit(
        e: &Expr,
        ptr_intern: &mut HashMap<usize, u64>,
        struct_intern: &mut HashMap<RawNode, u64>,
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
    fn collect(e: &Expr, seen: &mut HashSet<usize>, out: &mut Vec<usize>) {
        if !seen.insert(e.ptr_id()) {
            return;
        }
        if let Node::Const(id) = &**e {
            out.push(*id as usize);
            return;
        }
        for_each_child(e, |c, _| collect(c, seen, out));
    }

    fn remap_expr(e: &Expr, remap: &[Option<u32>], memo: &mut HashMap<usize, Expr>) -> Expr {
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
        let mut seen = HashSet::new();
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
    let mut memo = HashMap::new();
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

/// Decode a `.k0` DAG document into declarations.
pub fn decode(input: &str) -> Result<Vec<Decl>, WireError> {
    let mut lines = input.lines().enumerate();
    let Some((_, header)) = lines.next() else {
        return Err(WireError::BadHeader);
    };
    if header.trim() != "k0 1" {
        return Err(WireError::BadHeader);
    }

    let mut nodes: Vec<Expr> = Vec::new();
    let mut depths: Vec<u32> = Vec::new();
    let mut decls: Vec<Decl> = Vec::new();

    for (idx, raw) in lines {
        let line_no = idx + 1;
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let toks: Vec<&str> = line.split_whitespace().collect();
        let err = |msg: &str| WireError::Line {
            line: line_no,
            msg: msg.to_string(),
        };
        let get_u32 = |i: usize| -> Result<u32, WireError> {
            toks.get(i)
                .ok_or_else(|| err("missing u32"))?
                .parse()
                .map_err(|_| err("invalid u32"))
        };
        let get_u64 = |i: usize| -> Result<u64, WireError> {
            toks.get(i)
                .ok_or_else(|| err("missing u64"))?
                .parse()
                .map_err(|_| err("invalid u64"))
        };
        let mut max_child_depth: u32 = 0;
        let mut get_node = |i: usize, nodes: &[Expr], depths: &[u32]| -> Result<Expr, WireError> {
            let id = get_u32(i)? as usize;
            let e = nodes.get(id).cloned().ok_or_else(|| err("node index out of range"))?;
            max_child_depth = max_child_depth.max(depths[id]);
            Ok(e)
        };

        match toks[0] {
            "n" => {
                let tag = *toks.get(1).ok_or_else(|| err("missing node tag"))?;
                let node = match tag {
                    "var" => Node::Var(get_u32(2)?),
                    "const" => Node::Const(get_u32(2)?),
                    "sort" => Node::Sort(get_u64(2)?),
                    "pi" => Node::Pi(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?),
                    "lam" => Node::Lam(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?),
                    "app" => Node::App(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?),
                    "sigma" => {
                        Node::Sigma(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?)
                    }
                    "pair" => Node::Pair(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                        get_node(5, &nodes, &depths)?,
                    ),
                    "fst" => Node::Fst(get_node(2, &nodes, &depths)?),
                    "snd" => Node::Snd(get_node(2, &nodes, &depths)?),
                    "unit" => Node::Unit(get_u64(2)?),
                    "triv" => Node::Triv(get_u64(2)?),
                    "empty" => Node::Empty(get_u64(2)?),
                    "elim_empty" => Node::ElimEmpty(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                    ),
                    "sum" => Node::Sum(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?),
                    "inl" => Node::Inl(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "inr" => Node::Inr(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "case" => Node::Case(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                        get_node(5, &nodes, &depths)?,
                    ),
                    "nat" => Node::Nat,
                    "zero" => Node::Zero,
                    "nat_lit" => Node::NatLit(get_u64(2)?),
                    "succ" => Node::Succ(get_node(2, &nodes, &depths)?),
                    "elim_nat" => Node::ElimNat(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                        get_node(5, &nodes, &depths)?,
                    ),
                    "id" => Node::Id(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "refl" => {
                        Node::Refl(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?)
                    }
                    "j" => Node::J(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "seq" => Node::SEq(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "srefl" => {
                        Node::SRefl(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?)
                    }
                    "sempty" => Node::SEmpty(get_u64(2)?),
                    "elim_sempty" => Node::ElimSEmpty(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                    ),
                    "squash" => Node::Squash(get_node(2, &nodes, &depths)?),
                    "mk_squash" => Node::MkSquash(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                    ),
                    "elim_squash" => Node::ElimSquash(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "unsquash_empty" => Node::UnsquashEmpty(get_node(2, &nodes, &depths)?),
                    "w" => Node::W(get_node(2, &nodes, &depths)?, get_node(3, &nodes, &depths)?),
                    "sup" => Node::Sup(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                        get_node(5, &nodes, &depths)?,
                    ),
                    "elim_w" => Node::ElimW(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "wf" => Node::Wf(
                        get_u64(2)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    "supf" => Node::Supf(
                        get_u64(2)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                        get_node(5, &nodes, &depths)?,
                        get_node(6, &nodes, &depths)?,
                    ),
                    "elim_wf" => Node::ElimWf(
                        get_node(2, &nodes, &depths)?,
                        get_node(3, &nodes, &depths)?,
                        get_node(4, &nodes, &depths)?,
                    ),
                    other => return Err(WireError::Line {
                        line: line_no,
                        msg: format!("unknown node tag `{other}`"),
                    }),
                };
                let depth = max_child_depth + 1;
                if depth > MAX_WIRE_DEPTH {
                    return Err(WireError::DepthLimit {
                        line: line_no,
                        max: MAX_WIRE_DEPTH,
                    });
                }
                nodes.push(rc(node));
                depths.push(depth);
            }
            "d" => {
                let name = (*toks.get(1).ok_or_else(|| err("missing decl name"))?).to_string();
                let ty = get_node(2, &nodes, &depths)?;
                let body_tok = *toks.get(3).ok_or_else(|| err("missing decl body"))?;
                let body = if body_tok == "-" {
                    None
                } else {
                    Some(get_node(3, &nodes, &depths)?)
                };
                decls.push(Decl { name, ty, body });
            }
            other => {
                return Err(WireError::Line {
                    line: line_no,
                    msg: format!("expected `n` or `d`, got `{other}`"),
                });
            }
        }
    }

    Ok(decls)
}
