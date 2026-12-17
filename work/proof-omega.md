---
title: Have Heather solve ordinary integer arithmetic itself
reviewed: 2026-12-17
milestone: tac-arith
---
## Done when
You can use omega on a proof about integers or array bounds and get a checked answer from Heather’s own solver. When a bound is false, you still get numbers that show why.

## Evidence
The tactic for fixed-width numbers already uses Heather’s solver. The ordinary integer tactic still does part of the same work again in Rust.

## Remaining
Handle the cases where the proof splits and the cases where the solver finds an answer that contradicts the claim. Find the smallest piece Rust still needs to build Heather.

## Resume
Compare a library bounds proof and a deliberately false variant through both routes. Trace certificate generation and model extraction in `crates/elab/src/omega_cert.rs`, `crates/elab/src/cutsat.rs` and `crates/elab/src/counterexample.rs`.

## Handoff
See [[omega-bv-omega-cutsat-subsumption]]. Confirm the bootstrap import boundary before retiring the duplicate solver. Preserve the overflow explanations from bv_omega.
