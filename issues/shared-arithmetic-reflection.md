---
title: Expose shared arithmetic reflection for future solvers
status: closed
labels: [proofs,elaboration,arithmetic,design]
area: tactics
created: 2026-08-27
updated: 2026-12-24
---

Finish separating canonical arithmetic reflection and certificate plumbing
from Omega-specific interval reconstruction. Future `linarith`, nonlinear
preprocessing, and arithmetic theory propagation should consume the same typed
atoms, source evidence, relations, and checked coefficients without inheriting
integer-specific Cooper search.

This is an extraction from two real consumers—Omega and CutSat—not a generic
solver framework designed in advance.

## Acceptance

- Reflection exposes typed Nat/Int embeddings, canonical affine expressions,
  opaque-atom sharing, source/display spellings, and evidence for supported
  relations through a solver-neutral API.
- Omega and CutSat consume that API without changing existing diagnostics or
  certificates.
- A small second-domain prototype (the initial ordered-ring/`linarith` input
  boundary) demonstrates that no Presburger-specific state leaked into it.
- Unsupported nonlinear terms remain shareable opaque atoms unless a later
  preprocessing pass deliberately interprets them.

## What it assumes from elsewhere

- **[[cutsat-linear-integer-arithmetic]]** supplies the second production
  consumer that makes the extraction concrete.
- **[[grind-port]]** owns whole-solver orchestration, not this representation.

## Log

- 2026-12-24: Closed: this can't come up any more. It split a Rust file that is gone; every arithmetic tactic today reads kernel terms through one shared carrier module. crates/elab-v2-arena/src/tactics/carrier.rs
- 2026-12-24: Closed: this can't come up any more. It split a Rust file that is gone; linarith and omega have separate readers now, so neither gets the other's search. crates/k1-tactics/src/farkas.rs and crates/k1-omega/src/lower.rs
