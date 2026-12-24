---
title: Check a drop-in replacement independently in Rust and Lean
reviewed: 2026-12-23
needs: [linux-replacement]
---
## Done when
Someone with the two object files can check the proof that one replaces the other without trusting the Heather compiler that produced it.

## Evidence
Two checkers in this repository can replay a proof from a file: `heather replay` with the reference kernel, and with `--arena`. The third, in Lean, reads only the small core K0. The six examples of compiled code that all of them agreed on were made by the old compiler.

## Remaining
A proof about the original C object and the step that connects the two, see [linux-replacement](linux-replacement.md). A translation from today's declaration files to the small core for theorems of this size. Changing a byte of either file must invalidate the claim.

## Resume
Take `sum_right`, the theorem about the 92 bytes of `sum`, write it with `heather wire` and run both modes of `heather replay` on it. Record the size and the time. Then try the translation in `crates/k1-k0-check` on it and report the first declaration it refuses.

## Handoff
See `crates/k1-k0-check/README.md` and Gap A4 in `docs/kernel/trust-and-bootstrap-status.md`. `scripts/k0-owned-concrete-verify` ran the old examples and doesn't work now. Watch for certificates about 64-bit arithmetic outside the small core.
