---
title: Arguments that travel together become a struct
status: open
labels: [stdlib,refactor]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

Candidates, by how often the same parameters open a declaration:

- `lib/std/data/hash/swiss_table.hthr`: `m, p, c, s, n, e`, 42 declarations.
- `lib/std/algebra/pcm.hthr`: `same, op, valid, d`, 19.
- `lib/c0`, the fundamental theorem: `env, wf, m, laws`, 18.
- `lib/std/float/p3109` operations: `F, hn, m, sat`, 16.
- `lib/std/algebra/hurwitz.hthr`: done. It uses the class bound `K: CommRing`.

Each needs a look first. The rule in
`docs/library/program-and-proof-style.md` §1 is that several theorems should be
stated over the struct and helpers should live on it.

Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-23: Each candidate was read for
  `docs/language/calls-and-bundles-design.md` §3. It recommends a struct for
  the step in `Nearby`, for P3109 and, after a design of its own, for the Swiss
  table. `pcm` should be a class that owns its operations, and `c0` a section.
  Decisions 8 to 10 there are open.
