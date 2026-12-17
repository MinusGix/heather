---
title: Trust and bootstrap claims drifted from the code and from each other
status: open
labels: [kernel,k0,docs,claims]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-17
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 9).

## Problem

The claims documents disagreed with the code, with each other and with
themselves: `docs/kernel/trust-and-bootstrap-status.md`,
`docs/how-heather-earns-trust.md`, `README.md`, `PRINCIPLES.md`,
`docs/kernel/k0-metatheory.md`, `docs/kernel/core-kernel-bootstrap-design.md`,
`docs/research-tree-map.md`, and header comments in `lib/c0/k0_5_elf.hthr`,
`k0_5_start_sound.hthr`, `k0_5_elf_sound.hthr` and `k0_alg.hthr`. The audit
document has the table.

The cause is that figures and statuses are restated in many places and
nothing checks them.

## Done when

- Each claim names its theorem, hypotheses, checker, commit and command
  (`docs/kernel/trust-audit-2026-12.md`, "How to state a claim").
- Counts, sizes and digests live in one place that a command writes
  ([[k0-replay-automation-and-pins]]); other documents link to it.
- Superseded snapshots are deleted, not kept beside current ones.

## Log

- 2026-12-17: Corrected: `docs/kernel/trust-and-bootstrap-status.md` (summary, trust
  boundary, replay table, sizes, wire depth, CLI flags, gap A1 reopened),
  `docs/how-heather-earns-trust.md` §2 and §4 (rewritten), `README.md`,
  `PRINCIPLES.md`, `docs/kernel/k0-metatheory.md` (opening), the two K0 entries
  of `docs/research-tree-map.md`, and the replay wording in
  `crates/cache/src/module_image.rs`,
  `docs/infrastructure/semantic-module-images-design.md` and
  `crates/kernel/DESIGN.md`.

  New: `docs/kernel/trust-claims.md`, the one page where the claims are stated,
  each with theorem, hypotheses, checker, commit and command. The status page
  and the design log now point to it and say how to read their older entries
  ("unconditional" there means "no `K0AlgMeta` argument").

  Not done: the header comments of `lib/c0/k0_5_elf.hthr` (says about 91 KB
  and a 512 MiB BSS; the file is 198,628 bytes with 2 GiB), of
  `lib/c0/k0_5_elf_sound.hthr` and of `lib/c0/k0_alg.hthr`. Editing them
  re-checks every module above them, so they wait for a change that touches
  those files anyway. The older entries of
  `docs/kernel/core-kernel-bootstrap-design.md` are left as a log under a
  banner, not rewritten.
