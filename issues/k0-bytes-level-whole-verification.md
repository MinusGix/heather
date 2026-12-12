---
title: Verify bytes_level_whole optimizing compiler under K0 and Lean 4 k0_lean --max-level 3
status: open
labels: [kernel,native,metatheory]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-10
---

Follow-up to [[core-kernel-bootstrap]] (Gap A4 / Gap B1 in `docs/kernel/trust-and-bootstrap-status.md`).

## Context

The `export-k0` audit across the 15,020-decl `bytes_level` native compiler stack found:
- **0 `IWf` refusals, 0 `ULam`/`UApp` refusals, 0 modal DeLaM refusals, 0 `k0_check` rejections, 0 `--max-level 3` rejections.**
- `bytes_level_whole::Site::tracks_runs_as` already passes Rust + Lean 4 `k0-crosscheck --max-level 3` (`1,117/1,117`, `diff = 0`).
- Only ~16 decls in `bytes_level_whole.hthr` exceeded 50M K0 fuel (0 refused, 0 rejected).

## Goal

- Re-run `export-k0` + `k0_check --max-level 3` on `bytes_level_whole.hthr` after [[k0-lazy-delta-and-head-congruence]] lands.
- Factor any remaining high-fuel declarations so the full `bytes_level_whole` optimizing native compiler verifies strictly under `K0` + Lean 4 `k0_lean --max-level 3` (`diff = 0`, 0 axioms), enabling `bytes_level` to compile future verified checkers (`K1` / `K_full`) and retiring `C0` as a bootstrap-only artifact.
