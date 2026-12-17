---
title: k0_check and k0_lean are lenient: opt-in strict mode, empty certificates, duplicate names, trailing tokens
status: closed
labels: [kernel,k0]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-17
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 7).

## Problem

`k0_check` (`crates/core-kernel/src/bin/k0_check.rs`, `wire.rs`, `subst.rs`):

- Strict mode is opt-in. With the default, `--fuel 0` skips every declaration
  and exits 0.
- A certificate with no declarations passes `--strict`.
- Two declarations may share a name; the verify scripts compensate with an
  `awk` count of root names.
- Tokens after the last field of an `n` or `d` line are ignored, and numbers
  go through `str::parse`, which accepts `+0`.
- `--print-roots` prints a rendering bounded at depth 12 and 240 characters
  that drops motives and annotations. The status document calls it a
  "human-readable root statement audit".
- `lift` computes `Var(i + by)` in unchecked `u32` arithmetic; the cached
  loose-variable bound saturates.

The same leniencies are in `k0_lean` (`Main.lean`, `Wire.lean`,
`FastArena.lean`).

## Done when

- Exit status 0 means every declaration was verified unless a flag says
  otherwise, in both checkers.
- Empty certificates, duplicate names, trailing tokens and non-canonical
  numbers are decode errors in both checkers.
- The index arithmetic is checked.
- A root's statement can be printed in full.

## Log

- 2026-12-17: All four items are done. `k0_check --print-statement NAME` prints the whole
  type a certificate gives a declaration, with its verdict
  (`a_statement_can_be_printed_in_full` in `tests/conformance.rs`); the other
  three landed in 353457e, and the Lean side in 65ff860. The header rule was
  tightened afterwards to the exact bytes `k0 1` (c8f15c8). Closing.
