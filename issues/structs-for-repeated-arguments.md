---
title: Arguments that travel together become a struct
status: open
labels: [stdlib,refactor]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

Candidates, by how often the same parameters open a declaration:

- `lib/std/data/hash/swiss_table.hthr`: `m, p, c, s, n, e`, 42 declarations.
- `lib/std/algebra/pcm.hthr`: `same, op, valid, d`, 19.
- `lib/c0`, the fundamental theorem: `env, wf, m, laws`, 18.
- `lib/std/float/p3109` operations: `F, hn, m, sat`, 16.
- `lib/std/algebra/hurwitz.hthr`: `r, rel, l`, 79. A class bound may fit better.

Done: `Step` in `lib/std/analysis/nearby.hthr`, for `dx, dy, hxy`. The points `x, y` and the distance
`h` stay arguments, so `P(x, y, h)` can speak about them.

Each of the others needs a look first. The rule in
`docs/library/program-and-proof-style.md` §1 is that several theorems should be
stated over the struct and helpers should live on it.

Tracked in `docs/library/surface-plan.md`.
