---
title: k0_lean replays run an unproved IO driver and unproved wire decoders
status: open
labels: [kernel,k0,lean,claims]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 5).

## Problem

`checkEnvFast_sound` and `checkEnvFast_le3_consistent` are theorems about the
pure function `checkEnvFast`. The executable reaches it only on a bare
default run. What `crates/core-kernel/lean/Main.lean` runs otherwise has no
theorem:

- `--parallel` (which every `scripts/k0-*-verify` passed) ran
  `runFastParallelIO`, a mutex-driven `IO` worker pool. `checkEnvFastParallel`
  and `checkEnvFastParallel_eq` (`FastParallel.lean`) had no caller; the link
  from the pool to `checkEnvFast_of_all_verified` was a comment.
- `--progress` and `--print-slow` switch the serial paths to `IO` loops.
- `decodeWire` and `decodeWireFast` have no theorem, and none relates them to
  each other or to the Rust decoder.
- On the fast path no theorem relates the reported `statuses` to the
  environment the soundness theorem describes (the legacy path has
  `checkEnv_inv` and its companions).
- The consistency theorems need `maxLevel = some 3` and `allowAxioms = false`;
  the command-line default was no level bound.

## Done when

- The run the documents quote calls a function a theorem names, or the driver
  re-checks its result with one (run the pool for speed, then confirm with
  the pure function's preconditions).
- The fast path has the `statuses`-to-`env` bridge the legacy path has.
- The decoders share a conformance corpus with the Rust decoder
  ([[k0-differential-testing]]), and the wire grammar is specified once.
