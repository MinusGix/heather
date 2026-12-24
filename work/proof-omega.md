---
title: Have Heather solve ordinary integer arithmetic itself
reviewed: 2026-12-23
milestone: tac-arith
---
## Done when
You can use omega on a proof about integers or array bounds and get a checked answer from Heather’s own solver. When a bound is false, you still get numbers that show why.

## Evidence
`omega` is one solver in Rust, `crates/k1-omega`, for `Nat` and `Int`. The kernel checks each answer, and a false claim gets numbers that show why. `bv_omega` is gone: `bv_decide` handles words, and `omega` sees words through `toNat`. A solver written and proved in Heather is in `lib/std/tactic/arith/cutsat`, and no tactic calls it.

## Remaining
Decide what the solver in Heather is for. It could answer goals that `omega` gives up on, or replace part of the Rust one. Handle the cases where the proof splits.

## Resume
Take three goals from `crates/k1-omega/src/tests.rs`: one that needs a split, one false, one large. Run the solver in `lib/std/tactic/arith/cutsat/solver.hthr` on the same three with `by decide` or `Refl()`, and compare the kernel's work with the certificate from Rust.

## Handoff
See [[omega-bv-omega-cutsat-subsumption]]. `cert.hthr` beside the solver checks a certificate, and `diag.hthr` makes the counterexample. The compiler written in Heather ([plan](../docs/kernel/k1-self-hosting-plan.md)) will want this solver, since it can't call Rust.
