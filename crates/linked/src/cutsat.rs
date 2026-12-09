//! Native x86-64 CutSat linear-integer + divisibility solver, compiled from
//! `lib/native/solver/cutsat_native.hthr` by `heather compile-x86`.
//!
//! Every step of the flat-array solver runs inside the zero-axiom certified
//! x86-64 program (`crate::exports::cutsat_solve`), over a caller-owned
//! `&mut [u8]` little-endian buffer of `u64` words. Nothing here is `unsafe`:
//! the certificate's `_native_returns` theorem guarantees memory safety and
//! semantic agreement with the Heather source, and the returned proof steps
//! are independently checked in the kernel by `cutsat_cert::check_proof`.

use crate::exports;

/// Unsatisfiability witness returned by [`solve_buffer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutSatOut {
    pub leaf_kind: u64,
    pub leaf_a: u64,
    pub leaf_b: u64,
    /// Flat sequence of 6-word proof steps `[tag, out, a1, a2, a3, a4, ...]`.
    pub steps: Vec<u64>,
}

/// Run the certified x86-64 CutSat solver directly on a raw little-endian
/// byte buffer of `u64` words. Returns `1` on UNSAT, `0` on unknown/SAT,
/// or `3` on overflow/capacity limit.
#[inline]
pub fn solve_bytes(buf: &mut [u8], n_vars: u64, max_rows: u64, max_rounds: u64) -> u64 {
    exports::cutsat_solve(buf, n_vars, max_rows, max_rounds)
}

/// Run the certified x86-64 CutSat solver on a slice of `u64` words.
pub fn solve_words(words: &mut [u64], n_vars: u64, max_rows: u64, max_rounds: u64) -> u64 {
    let mut bytes = Vec::with_capacity(words.len() * 8);
    for &w in words.iter() {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    let status = exports::cutsat_solve(&mut bytes, n_vars, max_rows, max_rounds);
    for (dst, chunk) in words.iter_mut().zip(bytes.chunks_exact(8)) {
        let arr: [u8; 8] = [
            chunk[0], chunk[1], chunk[2], chunk[3],
            chunk[4], chunk[5], chunk[6], chunk[7],
        ];
        *dst = u64::from_le_bytes(arr);
    }
    status
}

/// High-level entry point called by the elaborator's `CutSatSolve` host
/// request (`crates/elab/src/host.rs`): takes the serialized header + initial
/// rows (`[0, 0, 0, 0, 0, next_id, n_rows, 0, row0..., rowN...]`), allocates
/// scratch space for derived FM rows and 6-word proof steps, invokes the
/// certified x86-64 `cutsat_solve` kernel, and returns `Some(CutSatOut)` on
/// UNSAT (or `None` to fall back to Stage-0).
pub fn solve_buffer(n_vars: u64, input_words: &[u64]) -> Option<CutSatOut> {
    if input_words.len() < 8 {
        return None;
    }
    let n_rows = input_words[6];
    let stride = n_vars.checked_add(5)?;
    let init_words = 8u64.checked_add(n_rows.checked_mul(stride)?)?;
    if (input_words.len() as u64) < init_words {
        return None;
    }
    // Cap workspace size so pathological inputs stay fast and bounded.
    if n_vars > 512 || n_rows > 512 {
        return None;
    }
    let max_rows = (n_rows.saturating_mul(4)).max(128).min(512);
    let max_steps: u64 = 1024;
    let proof_base = 8u64.checked_add(max_rows.checked_mul(stride)?)?;
    let total_words = proof_base.checked_add(max_steps.checked_mul(6)?)? as usize;

    let mut buf = vec![0u64; total_words];
    buf[..init_words as usize].copy_from_slice(&input_words[..init_words as usize]);
    buf[7] = proof_base;

    let status = solve_words(&mut buf, n_vars, max_rows, 64);
    if status != 1 || buf[0] != 1 {
        return None;
    }
    let leaf_kind = buf[1];
    let leaf_a = buf[2];
    let leaf_b = buf[3];
    let n_steps = buf[4] as usize;
    let step_start = proof_base as usize;
    let step_end = step_start.checked_add(n_steps.checked_mul(6)?)?;
    if step_end > buf.len() {
        return None;
    }
    Some(CutSatOut {
        leaf_kind,
        leaf_a,
        leaf_b,
        steps: buf[step_start..step_end].to_vec(),
    })
}
