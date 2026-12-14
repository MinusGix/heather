---
title: Verify bytes_level_whole optimizing compiler under K0 and Lean 4 k0_lean --max-level 3
status: closed
labels: [kernel,native,metatheory]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-14
---

Follow-up to [[core-kernel-bootstrap]] (Gap A4 / Gap B1 in `docs/kernel/trust-and-bootstrap-status.md`).

## Resolution (2026-12-14)

The full `bytes_level` optimizing native compiler, proved plan-replayer optimizer, arena allocator, and Linux `_start` driver now verify strictly under **both Rust `k0_check` and Lean 4 `k0_lean` `FastCheck` (`--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections)**:

- **Unified 13-root certificate (`scripts/k0-bytes-level-verify`):**
  - `bytes_level_whole`: `Site::{linux_runs_of,linux_runs_suffix,linux_runs_as,reached_ends,tracked_runs_as,tracks_runs_as}`
  - `bytes_level_arena`: `Spans::prophesy_arena_consistent`, `Loan::arena_alloc`
  - `bytes_level_replay`: `replay_sound`, `replay_with_sound`
  - `bytes_level_start`: `lower_started_runs`, `lower_started_runs_at`, `lower_started_arena_runs`
  - **Result:** **6,507 / 6,507** declarations verified (`15,235,061` wire bytes, SHA-256 `502a4fe774b7c7fb1c5684e927261bc45a47d54418a263e32f2290854ddd61ab`), `0` refused, `0` axioms, `0` skipped-fuel, `0` skipped-dep, `0` rejected, Rust ↔ Lean 4 **`diff = 0`** (**13.2s** Lean 4 `FastCheck`).
- **Key enablers:**
  1. Parallel per-declaration spelling in `crates/cli/src/export_k0.rs` (`translate_psi_filtered`, 8-worker cap).
  2. Fixed pre-existing recursive-method spurious demand cycle on same-named top-level functions (`crates/elab/src/{recursion.rs,lib.rs,name_lookup.rs,dispatch/member.rs}`).
  3. Symbolic-first large-power/large-numeral pass in `crates/elab/src/omega_cert.rs` (falls back to eager evaluation only if symbolic refutation fails), avoiding unary `2^64` / `2^47` / `2^32` / `2^20` unfolding in `K0`.
  4. Algebraic factoring of `word_top()` (`Nat::pow(2, 64) - 1`), `guard_most()` (`Nat::pow(2, 31) - 1`), `low{1,2,4}_ext` (`BitVec::concat_split` / `split_concat_high` replacing 64-bit `bv_decide()`), `pow2_lt_pow2` / `repeat_true_doubled` replacing `Nat::leb_sound(2^47 + 1, 2^64, trivial)` and `refl`, and `16+16` / `15+16` splits for 64-bit shifts in `bitvec.hthr`.
- **Regression coverage:** `crates/core-kernel/tests/bytes_level_sweep.rs` (10 roots across `bytes_level_whole`, `bytes_level_arena`, `bytes_level_replay` in ~6s under `scripts/test`) and `scripts/k0-bytes-level-verify` (full 13-root Rust + Lean 4 parity replay).
