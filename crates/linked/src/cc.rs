//! Native x86-64 proof-producing Congruence Closure (`cc_solve`), compiled from
//! `lib/native/solver/cc_native.hthr` by `heather compile-x86`.
//!
//! Every step of union-find, signature-table congruence propagation, constructor
//! injectivity/disjointness, proof-forest re-rooting, and Nieuwenhuis–Oliveras
//! LCA proof extraction runs inside the zero-axiom certified x86-64 program
//! (`crate::exports::cc_solve`) over a caller-owned `&mut [u8]` little-endian
//! buffer of `u64` words. Nothing here is `unsafe`.

use crate::exports;

pub const NONE: u64 = u64::MAX;

/// A node in the binary-curried CC DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CCNode {
    /// `0` = atom, `1` = binary `App(left, right)`.
    pub kind: u64,
    pub left: u64,
    pub right: u64,
    /// `0` = not a constructor root; otherwise `ty_id + 1`.
    pub ctor_ty: u64,
    pub ctor_tag: u64,
    pub ctor_arity: u64,
}

impl CCNode {
    pub const fn atom() -> Self {
        Self { kind: 0, left: 0, right: 0, ctor_ty: 0, ctor_tag: 0, ctor_arity: 0 }
    }

    pub const fn app(left: u64, right: u64) -> Self {
        Self { kind: 1, left, right, ctor_ty: 0, ctor_tag: 0, ctor_arity: 0 }
    }

    pub const fn ctor_atom(ty_id: u64, tag: u64) -> Self {
        Self { kind: 0, left: 0, right: 0, ctor_ty: ty_id + 1, ctor_tag: tag, ctor_arity: 0 }
    }

    pub const fn ctor_app(left: u64, right: u64, ty_id: u64, tag: u64, arity: u64) -> Self {
        Self { kind: 1, left, right, ctor_ty: ty_id + 1, ctor_tag: tag, ctor_arity: arity }
    }
}

/// A single primitive justification edge returned by `explain(u, v)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CCProofEdge {
    pub edge_u: u64,
    pub edge_v: u64,
    /// `1` = Given(eq_idx), `2` = Cong(n1, n2), `3` = CtorInj(c1, c2, field_idx).
    pub kind: u64,
    pub arg_a: u64,
    pub arg_b: u64,
    /// `0` = justifies `edge_u = edge_v`, `1` = justifies `edge_v = edge_u`.
    pub dir: u64,
}

/// Verdict returned by [`solve`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CCVerdict {
    /// Target `target_lhs = target_rhs` proved; `edges` is the minimal justification subgraph.
    Proved { edges: Vec<CCProofEdge> },
    /// Contradiction found:
    /// - `conflict_kind == 1`: disequation `conflict_a` clashed (`lhs == rhs`).
    /// - `conflict_kind == 2`: distinct constructors `conflict_a` and `conflict_b` merged.
    Conflict {
        conflict_kind: u64,
        conflict_a: u64,
        conflict_b: u64,
        edges: Vec<CCProofEdge>,
    },
    /// Saturated without proving target or finding a conflict; `reps[i]` is node `i`'s class rep.
    Sat { reps: Vec<u64> },
    /// Buffer capacity exceeded (caller can fall back).
    Overflow,
}

/// Live saturated CC buffer, supporting on-demand `mode = 1` `explain_pair` calls.
pub struct CCState {
    bytes: Vec<u8>,
    n_nodes: usize,
    proof_base: usize,
}

fn put_word(bytes: &mut [u8], idx: usize, v: u64) {
    let off = idx * 8;
    bytes[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn get_word(bytes: &[u8], idx: usize) -> u64 {
    let off = idx * 8;
    u64::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
        bytes[off + 4],
        bytes[off + 5],
        bytes[off + 6],
        bytes[off + 7],
    ])
}

/// Run the certified x86-64 `cc_solve` entry point directly on a raw little-endian buffer.
#[inline]
pub fn solve_bytes(buf: &mut [u8], mode: u64) -> u64 {
    exports::cc_solve(buf, mode)
}

impl CCState {
    /// Build a buffer and run full congruence closure (`mode = 0`).
    pub fn run(
        nodes: &[CCNode],
        eqs: &[(u64, u64)],
        neqs: &[(u64, u64)],
        target: Option<(u64, u64)>,
    ) -> Option<(Self, CCVerdict)> {
        let n_nodes = nodes.len();
        let n_eqs = eqs.len();
        let n_neqs = neqs.len();
        if n_nodes > 4096 || n_eqs > 4096 || n_neqs > 4096 {
            return None;
        }
        let sig_cap = (n_nodes.saturating_mul(4)).max(16).next_power_of_two();
        let sig_mask = (sig_cap - 1) as u64;
        let max_work = (n_eqs + n_nodes.saturating_mul(4) + 64).min(16384);
        let max_proof = (n_nodes.saturating_mul(4) + 64).min(8192);

        let aux_base = 24usize.checked_add(n_nodes.checked_mul(12)?)?;
        let sig_base = aux_base.checked_add(n_nodes.checked_mul(6)?)?;
        let work_base = sig_base.checked_add(sig_cap.checked_mul(3)?)?;
        let proof_base = work_base.checked_add(max_work.checked_mul(5)?)?;
        let eqs_base = proof_base.checked_add(max_proof.checked_mul(6)?)?;
        let total_words = eqs_base
            .checked_add(n_eqs.checked_mul(2)?)?
            .checked_add(n_neqs.checked_mul(2)?)?;

        let mut bytes = vec![0u8; total_words.checked_mul(8)?];

        // Header
        put_word(&mut bytes, 0, 0);
        put_word(&mut bytes, 1, n_nodes as u64);
        put_word(&mut bytes, 2, n_eqs as u64);
        put_word(&mut bytes, 3, n_neqs as u64);
        let (tl, tr) = target.unwrap_or((NONE, NONE));
        put_word(&mut bytes, 4, tl);
        put_word(&mut bytes, 5, tr);
        put_word(&mut bytes, 10, sig_mask);
        put_word(&mut bytes, 11, aux_base as u64);
        put_word(&mut bytes, 12, sig_base as u64);
        put_word(&mut bytes, 13, work_base as u64);
        put_word(&mut bytes, 14, proof_base as u64);
        put_word(&mut bytes, 15, eqs_base as u64);
        put_word(&mut bytes, 16, max_work as u64);
        put_word(&mut bytes, 17, max_proof as u64);

        // Nodes + Aux
        for (i, n) in nodes.iter().enumerate() {
            let b = 24 + i * 12;
            put_word(&mut bytes, b, n.kind);
            put_word(&mut bytes, b + 1, n.left);
            put_word(&mut bytes, b + 2, n.right);
            put_word(&mut bytes, b + 3, n.ctor_ty);
            put_word(&mut bytes, b + 4, n.ctor_tag);
            put_word(&mut bytes, b + 5, i as u64);
            put_word(&mut bytes, b + 6, 1);
            put_word(&mut bytes, b + 7, NONE);

            let a = aux_base + i * 6;
            put_word(&mut bytes, a, NONE);
            put_word(&mut bytes, a + 1, NONE);
            put_word(&mut bytes, a + 2, NONE);
            put_word(&mut bytes, a + 3, NONE);
            put_word(&mut bytes, a + 4, NONE);
            put_word(&mut bytes, a + 5, n.ctor_arity);
        }

        // Eqs + Neqs
        for (k, &(l, r)) in eqs.iter().enumerate() {
            let eb = eqs_base + k * 2;
            put_word(&mut bytes, eb, l);
            put_word(&mut bytes, eb + 1, r);
        }
        let neqs_base = eqs_base + n_eqs * 2;
        for (k, &(l, r)) in neqs.iter().enumerate() {
            let nb = neqs_base + k * 2;
            put_word(&mut bytes, nb, l);
            put_word(&mut bytes, nb + 1, r);
        }

        let status = exports::cc_solve(&mut bytes, 0);
        let state = Self { bytes, n_nodes, proof_base };
        let verdict = match status {
            1 => CCVerdict::Proved { edges: state.read_edges() },
            2 => CCVerdict::Conflict {
                conflict_kind: get_word(&state.bytes, 6),
                conflict_a: get_word(&state.bytes, 7),
                conflict_b: get_word(&state.bytes, 8),
                edges: state.read_edges(),
            },
            0 => CCVerdict::Sat { reps: state.read_reps() },
            _ => CCVerdict::Overflow,
        };
        Some((state, verdict))
    }

    fn read_edges(&self) -> Vec<CCProofEdge> {
        let n = get_word(&self.bytes, 9) as usize;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let p = self.proof_base + i * 6;
            out.push(CCProofEdge {
                edge_u: get_word(&self.bytes, p),
                edge_v: get_word(&self.bytes, p + 1),
                kind: get_word(&self.bytes, p + 2),
                arg_a: get_word(&self.bytes, p + 3),
                arg_b: get_word(&self.bytes, p + 4),
                dir: get_word(&self.bytes, p + 5),
            });
        }
        out
    }

    /// Compressed union-find representatives after saturation.
    pub fn read_reps(&self) -> Vec<u64> {
        (0..self.n_nodes)
            .map(|i| get_word(&self.bytes, 24 + i * 12 + 5))
            .collect()
    }

    /// Extract a minimal proof subgraph for `u = v` on an already-saturated CC state (`mode = 1`).
    /// Returns `None` if `u` and `v` are not in the same equivalence class or on overflow.
    pub fn explain_pair(&mut self, u: u64, v: u64) -> Option<Vec<CCProofEdge>> {
        if (u as usize) >= self.n_nodes || (v as usize) >= self.n_nodes {
            return None;
        }
        if get_word(&self.bytes, 24 + (u as usize) * 12 + 5)
            != get_word(&self.bytes, 24 + (v as usize) * 12 + 5)
        {
            return None;
        }
        put_word(&mut self.bytes, 0, 1);
        put_word(&mut self.bytes, 4, u);
        put_word(&mut self.bytes, 5, v);
        let st = exports::cc_solve(&mut self.bytes, 1);
        if st == 3 {
            return None;
        }
        Some(self.read_edges())
    }
}

/// Convenience one-shot solver wrapper.
pub fn solve(
    nodes: &[CCNode],
    eqs: &[(u64, u64)],
    neqs: &[(u64, u64)],
    target: Option<(u64, u64)>,
) -> Option<CCVerdict> {
    CCState::run(nodes, eqs, neqs, target).map(|(_, v)| v)
}

/// Flat-word entry point called by the elaborator's `CCSolve` host request (`crates/elab/src/host.rs`).
///
/// Input word layout:
///   `[n_nodes, n_eqs, n_neqs, target_lhs, target_rhs,`
///   ` node0 (6 words: kind, left, right, ctor_ty, ctor_tag, ctor_arity)...,`
///   ` eq0 (2 words: lhs, rhs)...,`
///   ` neq0 (2 words: lhs, rhs)...]`
pub fn solve_flat(words: &[u64]) -> Option<CCVerdict> {
    if words.len() < 5 {
        return None;
    }
    let n_nodes = words[0] as usize;
    let n_eqs = words[1] as usize;
    let n_neqs = words[2] as usize;
    let tl = words[3];
    let tr = words[4];
    let expected = 5usize
        .checked_add(n_nodes.checked_mul(6)?)?
        .checked_add(n_eqs.checked_mul(2)?)?
        .checked_add(n_neqs.checked_mul(2)?)?;
    if words.len() < expected {
        return None;
    }
    let mut off = 5;
    let mut nodes = Vec::with_capacity(n_nodes);
    for _ in 0..n_nodes {
        nodes.push(CCNode {
            kind: words[off],
            left: words[off + 1],
            right: words[off + 2],
            ctor_ty: words[off + 3],
            ctor_tag: words[off + 4],
            ctor_arity: words[off + 5],
        });
        off += 6;
    }
    let mut eqs = Vec::with_capacity(n_eqs);
    for _ in 0..n_eqs {
        eqs.push((words[off], words[off + 1]));
        off += 2;
    }
    let mut neqs = Vec::with_capacity(n_neqs);
    for _ in 0..n_neqs {
        neqs.push((words[off], words[off + 1]));
        off += 2;
    }
    let target = if tl == NONE || tl >= (n_nodes as u64) || tr >= (n_nodes as u64) {
        None
    } else {
        Some((tl, tr))
    };
    solve(&nodes, &eqs, &neqs, target)
}
