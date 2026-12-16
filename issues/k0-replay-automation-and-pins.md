---
title: Pin the Lean toolchain, guard the axiom set, and run the K0 replays from automation
status: open
labels: [kernel,k0,lean,infrastructure]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 6).

## Problem

- No `lean-toolchain` file; `lake-manifest.json` is ignored by git. The
  documents said "the repository's pinned Lean toolchain".
- The axiom audit (`propext`, `Classical.choice`, `Quot.sound`) is a sentence
  in a document. No `#print axioms` is in the sources and nothing fails if
  the set grows.
- No workflow, `scripts/test` lane or sentinel builds Lean or runs
  `scripts/k0-5-verify`, `k0-bytes-level-verify`, `k0-owned-optimized-verify`
  or `k0-owned-concrete-verify`.
- The Rust sweep tests cover part of the headline closures: `k0_5_sweep` omits
  the `k0_5_elf_sound` and `k0_5_start_sound` roots, `bytes_level_sweep` runs
  10 of 13 roots, nothing covers the `owned_optimized` roots.
- No declaration count or digest quoted in a document is asserted anywhere,
  and the certificate is deleted when the script exits.

## Done when

- The Lean version is pinned in the repository and the build fails if a
  headline theorem depends on an axiom outside the three.
- One command reproduces each quoted replay and writes a record (commit,
  toolchain versions, counts, certificate digest) that the status document
  links instead of restating.
- A scheduled or `--long` lane runs it.
