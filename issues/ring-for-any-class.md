---
title: ring and linarith for any class with the laws
status: open
labels: [k1,tactics]
area: tactics
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`by ring` works for `Nat`, `Int` and carriers of the `Algebra` classes, with
`=`. `lib/std/analysis` works over `≈` and an ordered field given as a class,
and there a step such as `(a * b) * x ≈ b` is a page of `join`, `respect` and
`swap`. `calculus_sub_respects` in `lib/std/analysis/real/limit.hthr` is a small
example.

- [x] `ring` proves `a ≈ b` for a class with the ring laws up to `≈`, and
  `ring(h, g)` uses equations. It needs an instance of `RingLaws`.
- [ ] `linarith` proves `<` and `<=` for an ordered field.

Depends on [[operators-for-any-class]] for how a class names its operations.
Tracked in `docs/library/surface-plan.md`.
