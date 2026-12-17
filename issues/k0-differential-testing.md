---
title: Differential and negative testing for the K0 checkers
status: closed
labels: [kernel,k0,testing]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-17
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 8).

## Problem

`scripts/k0-crosscheck` runs both checkers with `--strict --print-verified`
and diffs the `ok` lines. Under `--strict`, exit status 0 already means every
declaration was accepted, so on a passing certificate the diff adds nothing,
and on a failing one the script fails whether or not the checkers agree.
Agreement on what is rejected is never tested.

- No fuzzing, property testing or mutation testing of either checker.
- Negative tests: seven typing cases and one wire error
  (`crates/core-kernel/tests/core_tests.rs`). Nothing for an ill-typed `App`,
  `J` motive, `ElimNat` step, `Case` branch, `ElimW`, `ElimWf`, or for a
  malformed wire file.
- No test on the Lean side at all.

## Done when

- A corpus of small `.k0` files with expected verdicts (accepted, rejected,
  decode error) is checked in and both checkers are run over it.
- A mutation harness perturbs exported certificates (swap a child, change a
  level, drop a body) and asserts that the two checkers agree on every
  declaration's verdict class.
- `k0-crosscheck` compares verdict classes for every declaration, not the
  accepted list.

## Log

- 2026-12-17: Done. The corpus and the mutation harness landed in 2a77263 (60 files now,
  7,189 mutants, Rust and Lean agree on every one), and `scripts/k0-crosscheck`
  compares the two checkers' `--verdicts` lines, one per declaration, instead of
  the lists of accepted names. The K0.5 executable runs on the same corpus
  (`crates/cli/tests/k0_5_elf.rs`). Closing.
