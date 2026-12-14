---
title: K0 lazy-delta and syntactic head-congruence before full WHNF (Rust + Lean parity)
status: closed
labels: [kernel,perf,metatheory]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-14
---

Follow-up to [[core-kernel-bootstrap]] after closing Horizon 1 (`a6f8b0549`).

## Problem

In `crates/core-kernel/src/conv.rs` and `crates/core-kernel/lean/CoreKernel/Check.lean`:

1. `same_leaf` / `sameLeaf` only short-circuits atomic leaves (`Var`/`Const`/`Sort`/`NatLit`), not general structurally identical terms (`a == b`) — forcing `reduce_for_eq` to walk or unfold identical compound subterms that are not pointer-equal.
2. When `reduce_for_eq` encounters `(Some(_), None)` or `(None, Some(_))` — or when comparing a record projection (`core.arena_cap`) against a closed constant (`bss_arena_cap()`) — it falls straight into full `whnf(..., true)` instead of stepping δ lazily one head at a time and re-checking structural equality / neutral heads, causing 440M-step unary reductions on `BitVec::ofNat(500 MiB)` or `64 * 6,900,000`.
3. Across the full 4,289-decl `k0_5_elf_binary_complete` cone (`0` refused, `0` axioms, `0` rejected) and `bytes_level_whole` (~16 high-fuel decls), this accounts for the remaining decls that exceed `K0`'s 20M–40M per-decl fuel cap.

## Goal

- Upgrade `conv.rs` (Rust `K0`) and `CoreKernel/Check.lean` (Lean 4 `k0_lean`) in lockstep with bounded syntactic equality / structural congruence and stepwise δ-unfolding before full WHNF, preserving exact Rust↔Lean parity (`scripts/k0-crosscheck --max-level 3`, `diff = 0`).
- Extend `CoreKernel/Spec/Soundness.lean` so `checkEnv_sound` and `checkEnv_le3_consistent` remain 100% unconditional (zero `sorry`, zero custom axioms).
- Measure fuel reduction on `k0_5_elf_complete.k0`, `k0_5_elf_bridge.k0`, and `k0_alg.k0`.

## Log

- 2026-12-12: Implemented head comparison and lazy unfolding in Rust and Lean. Both checkers agreed at level 3 on the batched beta proof (318), algorithm (613) and ELF bridge (1,554). The Lean soundness and consistency audit reported only propext, Classical.choice and Quot.sound. With a 32M substitution visit cap per declaration, Rust completed the older 4,065-declaration certificate with 3,831 verified, 12 fuel skips, 222 dependency skips and no rejections. Full parity on the large certificate remains open.
- 2026-12-12: Full K0.5 parity now passes. Rust and Lean verified all 4,721 declarations from scripts/k0-5-verify at level 3, with identical indices and names, no axioms and no skips. Before function and pair eta, both checkers expose blocked eliminations first. Keeping the original order for other types preserves k05_lbl4_eq. Rust passed with 10M steps and a 128M substitution limit. Lean checkEnvParallel_eq proves the parallel and serial reports equal. The native self-check is tracked in [[k0-5-whnf-conv-cache-and-fuel]].
- 2026-12-14: Closed — lazy delta, head congruence, and pure arena-backed `FastCheck` parity are complete and strictly verified across the 9,006-decl unconditional K0.5 + `_start` closure (`scripts/k0-5-verify`), the 6,507-decl `bytes_level` closure (`scripts/k0-bytes-level-verify`), and the 14,808-decl full `owned_optimized` closure (`scripts/k0-owned-optimized-verify`: 31.4s Rust / 1m25.5s Lean `--parallel --jobs 4`, `diff = 0`, 0 axioms, 0 skips, 0 rejections, commit `3ab693b6e`).
