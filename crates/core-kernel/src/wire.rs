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

use std::collections::HashMap;
use std::fmt::Write as _;
use std::rc::Rc;

use crate::expr::{Decl, Expr, Node, rc};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    BadHeader,
    Line { line: usize, msg: String },
}

impl std::fmt::Display for WireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WireError::BadHeader => write!(f, "expected header `k0 1`"),
            WireError::Line { line, msg } => write!(f, "line {line}: {msg}"),
        }
    }
}

/// Encode declarations as a self-contained `.k0` DAG document.
pub fn encode(decls: &[Decl]) -> String {
    let mut out = String::from("k0 1\n");
    let mut intern: HashMap<usize, u32> = HashMap::new();
    let mut next_id: u32 = 0;

    fn emit(
        e: &Expr,
        intern: &mut HashMap<usize, u32>,
        next_id: &mut u32,
        out: &mut String,
    ) -> u32 {
        let key = Rc::as_ptr(e) as usize;
        if let Some(&id) = intern.get(&key) {
            return id;
        }
        let line = match &**e {
            Node::Var(i) => format!("var {i}"),
            Node::Const(c) => format!("const {c}"),
            Node::Sort(l) => format!("sort {l}"),
            Node::Pi(a, b) => {
                let (ia, ib) = (emit(a, intern, next_id, out), emit(b, intern, next_id, out));
                format!("pi {ia} {ib}")
            }
            Node::Lam(a, b) => {
                let (ia, ib) = (emit(a, intern, next_id, out), emit(b, intern, next_id, out));
                format!("lam {ia} {ib}")
            }
            Node::App(a, b) => {
                let (ia, ib) = (emit(a, intern, next_id, out), emit(b, intern, next_id, out));
                format!("app {ia} {ib}")
            }
            Node::Sigma(a, b) => {
                let (ia, ib) = (emit(a, intern, next_id, out), emit(b, intern, next_id, out));
                format!("sigma {ia} {ib}")
            }
            Node::Pair(at, bt, a, b) => {
                let (iat, ibt, ia, ib) = (
                    emit(at, intern, next_id, out),
                    emit(bt, intern, next_id, out),
                    emit(a, intern, next_id, out),
                    emit(b, intern, next_id, out),
                );
                format!("pair {iat} {ibt} {ia} {ib}")
            }
            Node::Fst(p) => format!("fst {}", emit(p, intern, next_id, out)),
            Node::Snd(p) => format!("snd {}", emit(p, intern, next_id, out)),
            Node::Unit(l) => format!("unit {l}"),
            Node::Triv(l) => format!("triv {l}"),
            Node::Empty(l) => format!("empty {l}"),
            Node::ElimEmpty(m, s) => {
                let (im, is) = (emit(m, intern, next_id, out), emit(s, intern, next_id, out));
                format!("elim_empty {im} {is}")
            }
            Node::Sum(a, b) => {
                let (ia, ib) = (emit(a, intern, next_id, out), emit(b, intern, next_id, out));
                format!("sum {ia} {ib}")
            }
            Node::Inl(a, b, x) => {
                let (ia, ib, ix) = (
                    emit(a, intern, next_id, out),
                    emit(b, intern, next_id, out),
                    emit(x, intern, next_id, out),
                );
                format!("inl {ia} {ib} {ix}")
            }
            Node::Inr(a, b, y) => {
                let (ia, ib, iy) = (
                    emit(a, intern, next_id, out),
                    emit(b, intern, next_id, out),
                    emit(y, intern, next_id, out),
                );
                format!("inr {ia} {ib} {iy}")
            }
            Node::Case(m, cl, cr, s) => {
                let (im, il, ir, is) = (
                    emit(m, intern, next_id, out),
                    emit(cl, intern, next_id, out),
                    emit(cr, intern, next_id, out),
                    emit(s, intern, next_id, out),
                );
                format!("case {im} {il} {ir} {is}")
            }
            Node::Nat => "nat".to_string(),
            Node::Zero => "zero".to_string(),
            Node::NatLit(n) => format!("nat_lit {n}"),
            Node::Succ(n) => format!("succ {}", emit(n, intern, next_id, out)),
            Node::ElimNat(m, b, st, s) => {
                let (im, ib, ist, is) = (
                    emit(m, intern, next_id, out),
                    emit(b, intern, next_id, out),
                    emit(st, intern, next_id, out),
                    emit(s, intern, next_id, out),
                );
                format!("elim_nat {im} {ib} {ist} {is}")
            }
            Node::Id(t, a, b) => {
                let (it, ia, ib) = (
                    emit(t, intern, next_id, out),
                    emit(a, intern, next_id, out),
                    emit(b, intern, next_id, out),
                );
                format!("id {it} {ia} {ib}")
            }
            Node::Refl(t, a) => {
                let (it, ia) = (emit(t, intern, next_id, out), emit(a, intern, next_id, out));
                format!("refl {it} {ia}")
            }
            Node::J(m, b, eq) => {
                let (im, ib, ie) = (
                    emit(m, intern, next_id, out),
                    emit(b, intern, next_id, out),
                    emit(eq, intern, next_id, out),
                );
                format!("j {im} {ib} {ie}")
            }
            Node::SEq(t, a, b) => {
                let (it, ia, ib) = (
                    emit(t, intern, next_id, out),
                    emit(a, intern, next_id, out),
                    emit(b, intern, next_id, out),
                );
                format!("seq {it} {ia} {ib}")
            }
            Node::SRefl(t, a) => {
                let (it, ia) = (emit(t, intern, next_id, out), emit(a, intern, next_id, out));
                format!("srefl {it} {ia}")
            }
            Node::SEmpty(l) => format!("sempty {l}"),
            Node::ElimSEmpty(m, s) => {
                let (im, is) = (emit(m, intern, next_id, out), emit(s, intern, next_id, out));
                format!("elim_sempty {im} {is}")
            }
            Node::Squash(a) => format!("squash {}", emit(a, intern, next_id, out)),
            Node::MkSquash(t, a) => {
                let (it, ia) = (emit(t, intern, next_id, out), emit(a, intern, next_id, out));
                format!("mk_squash {it} {ia}")
            }
            Node::ElimSquash(m, c, s) => {
                let (im, ic, is) = (
                    emit(m, intern, next_id, out),
                    emit(c, intern, next_id, out),
                    emit(s, intern, next_id, out),
                );
                format!("elim_squash {im} {ic} {is}")
            }
            Node::UnsquashEmpty(s) => format!("unsquash_empty {}", emit(s, intern, next_id, out)),
            Node::W(s, p) => {
                let (is, ip) = (emit(s, intern, next_id, out), emit(p, intern, next_id, out));
                format!("w {is} {ip}")
            }
            Node::Sup(s, p, a, f) => {
                let (is, ip, ia, if_) = (
                    emit(s, intern, next_id, out),
                    emit(p, intern, next_id, out),
                    emit(a, intern, next_id, out),
                    emit(f, intern, next_id, out),
                );
                format!("sup {is} {ip} {ia} {if_}")
            }
            Node::ElimW(m, st, s) => {
                let (im, ist, is) = (
                    emit(m, intern, next_id, out),
                    emit(st, intern, next_id, out),
                    emit(s, intern, next_id, out),
                );
                format!("elim_w {im} {ist} {is}")
            }
            Node::Wf(l, s, n) => {
                let (is, in_) = (emit(s, intern, next_id, out), emit(n, intern, next_id, out));
                format!("wf {l} {is} {in_}")
            }
            Node::Supf(l, s, n, a, cs) => {
                let (is, in_, ia, ics) = (
                    emit(s, intern, next_id, out),
                    emit(n, intern, next_id, out),
                    emit(a, intern, next_id, out),
                    emit(cs, intern, next_id, out),
                );
                format!("supf {l} {is} {in_} {ia} {ics}")
            }
            Node::ElimWf(m, st, s) => {
                let (im, ist, is) = (
                    emit(m, intern, next_id, out),
                    emit(st, intern, next_id, out),
                    emit(s, intern, next_id, out),
                );
                format!("elim_wf {im} {ist} {is}")
            }
        };
        let id = *next_id;
        *next_id += 1;
        let _ = writeln!(out, "n {line}");
        intern.insert(key, id);
        id
    }

    let mut decl_lines = Vec::with_capacity(decls.len());
    for d in decls {
        let ty_id = emit(&d.ty, &mut intern, &mut next_id, &mut out);
        let body_id = d.body.as_ref().map(|b| emit(b, &mut intern, &mut next_id, &mut out));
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
        let get_node = |i: usize, nodes: &[Expr]| -> Result<Expr, WireError> {
            let id = get_u32(i)? as usize;
            nodes.get(id).cloned().ok_or_else(|| err("node index out of range"))
        };

        match toks[0] {
            "n" => {
                let tag = *toks.get(1).ok_or_else(|| err("missing node tag"))?;
                let node = match tag {
                    "var" => Node::Var(get_u32(2)?),
                    "const" => Node::Const(get_u32(2)?),
                    "sort" => Node::Sort(get_u64(2)?),
                    "pi" => Node::Pi(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "lam" => Node::Lam(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "app" => Node::App(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "sigma" => Node::Sigma(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "pair" => Node::Pair(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                        get_node(5, &nodes)?,
                    ),
                    "fst" => Node::Fst(get_node(2, &nodes)?),
                    "snd" => Node::Snd(get_node(2, &nodes)?),
                    "unit" => Node::Unit(get_u64(2)?),
                    "triv" => Node::Triv(get_u64(2)?),
                    "empty" => Node::Empty(get_u64(2)?),
                    "elim_empty" => Node::ElimEmpty(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "sum" => Node::Sum(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "inl" => Node::Inl(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "inr" => Node::Inr(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "case" => Node::Case(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                        get_node(5, &nodes)?,
                    ),
                    "nat" => Node::Nat,
                    "zero" => Node::Zero,
                    "nat_lit" => Node::NatLit(get_u64(2)?),
                    "succ" => Node::Succ(get_node(2, &nodes)?),
                    "elim_nat" => Node::ElimNat(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                        get_node(5, &nodes)?,
                    ),
                    "id" => Node::Id(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "refl" => Node::Refl(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "j" => Node::J(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "seq" => Node::SEq(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "srefl" => Node::SRefl(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "sempty" => Node::SEmpty(get_u64(2)?),
                    "elim_sempty" => Node::ElimSEmpty(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "squash" => Node::Squash(get_node(2, &nodes)?),
                    "mk_squash" => Node::MkSquash(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "elim_squash" => Node::ElimSquash(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "unsquash_empty" => Node::UnsquashEmpty(get_node(2, &nodes)?),
                    "w" => Node::W(get_node(2, &nodes)?, get_node(3, &nodes)?),
                    "sup" => Node::Sup(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                        get_node(5, &nodes)?,
                    ),
                    "elim_w" => Node::ElimW(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    "wf" => Node::Wf(get_u64(2)?, get_node(3, &nodes)?, get_node(4, &nodes)?),
                    "supf" => Node::Supf(
                        get_u64(2)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                        get_node(5, &nodes)?,
                        get_node(6, &nodes)?,
                    ),
                    "elim_wf" => Node::ElimWf(
                        get_node(2, &nodes)?,
                        get_node(3, &nodes)?,
                        get_node(4, &nodes)?,
                    ),
                    other => return Err(WireError::Line {
                        line: line_no,
                        msg: format!("unknown node tag `{other}`"),
                    }),
                };
                nodes.push(rc(node));
            }
            "d" => {
                let name = (*toks.get(1).ok_or_else(|| err("missing decl name"))?).to_string();
                let ty = get_node(2, &nodes)?;
                let body_tok = *toks.get(3).ok_or_else(|| err("missing decl body"))?;
                let body = if body_tok == "-" {
                    None
                } else {
                    Some(get_node(3, &nodes)?)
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
