---
title: Trust and bootstrap claims drifted from the code and from each other
status: open
labels: [kernel,k0,docs,claims]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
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
