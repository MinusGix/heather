---
title: Get the standalone checker through its entire self-check
reviewed: 2026-12-17
---
## Done when
The tiny standalone checker can check the whole proof of its own correctness in one run, without skipping anything.

## Evidence
Rust and Lean checked all 9,466 declarations in the recorded run. The standalone checker got through 8,912. It ran out of space and skipped 50. Another 504 depended on those.

## Remaining
Let the checker reuse scratch space after each declaration. Prove that nothing it needs later points into the space it just reused.

## Resume
Reproduce the nine-root run from `scripts/k0-5-verify`. Prove the arena reset to `n_nodes` preserves parsed nodes and invalidates temporary cache entries. Compare skips, rejections and exit status on the same input.

## Handoff
See [[k0-5-whnf-conv-cache-and-fuel]] and Gap A5 in `docs/kernel/trust-and-bootstrap-status.md`. The smaller 847-declaration run already passes. Keep the proof through process exit.
