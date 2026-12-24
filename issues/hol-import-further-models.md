---
title: Import further HOL4 models through the exporter
status: closed
labels: [native,generator,riscv,arm64]
area: heather-in-heather
created: 2026-12-10
updated: 2026-12-24
---

`scripts/hol-import` was written against Sequent's x86-64 theories and
needed six more library mappings to translate all of their A64 model. The
exporter reads any HOL4 theory and the translator handles any definition
built from the library constants it knows, so other executable HOL4
developments are within reach. This is definitions only; HOL proofs are
not imported ([[hol-generated-isa-models]], Out of scope).

Minus (2026-12-10): may want to extend and import further models soon.

## Candidates

- **Other instruction sets.** HOL4's `examples/l3-machine-code/` carries
  L3-generated models of RISC-V, ARMv7, ARMv8, Cortex-M0, MIPS and x86-64,
  the ones CakeML's backend is proved against. A second, independently
  written model of ARMv8 or x86-64 would be a cross-check on Sequent's.
- **HOL4's IEEE theory**, wherever it does not go through the reals.
- **Sequent's future theories**, as they publish them.

## What to settle first

- How well the translator generalises. Its coverage of Sequent's style
  says little about L3's output, which is monadic and much larger; run it
  with `--report` on one L3 model and read the failures before planning.
- Each source needs its own evidence that the Heather text is right. For
  Sequent's models that is the hardware corpus; a model without a corpus
  has only HOL `EVAL` vectors.
- Licences per source (HOL4 is BSD-style; check each), with a
  directory under `vendor/` and a row in `THIRD-PARTY-NOTICES.md` for each.

## Log

- 2026-12-24: Closed: merged into [[arm64-hol-observation-replay]]. Another source for the same ARM model, and for later ones
