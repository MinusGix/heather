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
`swap`. See `calculus_recip_error` in
`lib/std/analysis/calculus/derivative.hthr`.

- [ ] `ring` proves `a ≈ b` for a class with the ring laws up to `≈`.
- [ ] `linarith` proves `<` and `<=` for an ordered field.

Depends on [[operators-for-any-class]] for how a class names its operations.
Tracked in `docs/library/surface-plan.md`.
