---
title: Minimal core kernel (K0) and iterative verified bootstrap
status: open
labels: [kernel,metatheory,design]
area: kernel
milestone: [none]
created: 2026-12-05
updated: 2026-12-05
---

## Log

- 2026-12-05: Implemented standalone Rust `K0` (`crates/core-kernel`, ~2,620 LOC, zero
  dependencies, `#![forbid(unsafe_code)]`) with a Russell-style `Expr` sort,
  `Vec`/`Fin`/`nth` derived from `ElimNat`, `.k0` line-oriented DAG wire format,
  and sound fuel-skipping (`CheckConfig::allow_axioms = false`).

  Sweeps (round-tripped through `.k0` wire encode/decode):
  - `lib/std/data/list.hthr`: 870/870 verified, 0 axioms, 0 skipped, 0 rejected.
  - `lib/kernel_model/kernel_runs.hthr`: 4,401/4,441 verified, 0 axioms, 24
    skipped-fuel + 16 skipped-dep (unrelated tactic/mono defs), 0 rejected; all
    five headline theorems (`whnf_inst`, `whnf_inst_settled`, `fold_affine`,
    `fold_affine_peeled`, `fold_sync`) verified.

  Also caught and fixed an `elab` gap (`crates/elab/src/declarations.rs`
  `lift_proved`): anonymous lifted opaque sub-proofs (`aux`) were not recorded
  in `export_proofs`, causing 39 bindings in `kernel_runs`'s closure to appear as
  bodyless axioms to both `K0` and `crates/export`.
