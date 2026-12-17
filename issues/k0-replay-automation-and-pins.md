---
title: Pin the Lean toolchain, guard the axiom set, and run the K0 replays from automation
status: open
labels: [kernel,k0,lean,infrastructure]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-17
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

## Log

- 2026-12-17: Added `.github/workflows/k0.yml`: on a change to `crates/core-kernel/`, the
  two scripts or the workflow, and on request, it installs Lean through elan at
  the version `lean-toolchain` names, builds `k0_lean` (the proofs and the axiom
  guard), and runs `scripts/k0-conformance`. It has not run yet: written
  against the steps of `web.yml` and the commands that pass locally, and the
  first pull request that touches `crates/core-kernel/` is its first test.

  Still by hand: the large replays (`scripts/k0-5-verify` and the three
  `k0-owned-*`/`k0-bytes-level` scripts). The K0.5 export alone wants about
  36 GiB, more than a hosted runner has.
