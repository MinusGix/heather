---
title: ring and linarith for any class with the laws
status: open
labels: [k1,tactics]
area: tactics
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

`by ring` works for `Nat`, `Int` and carriers of the `Algebra` classes, with
`=`. `lib/std/analysis` works over `≈` and an ordered field given as a class,
and there a step such as `(a * b) * x ≈ b` is a page of `join`, `respect` and
`swap`.

- [x] `ring` proves `a ≈ b` for a class with the ring laws up to `≈`, and
  `ring(h, g)` uses equations. It needs a `CommRing`.
- [x] `linarith` proves `<`, `<=` and `≈` for any `OrderedRing`, from what is in scope
  and from `linarith(h, g)`.
- [ ] A tactic for a plain `Order`, which has no `+` to add facts with.
- [ ] `linarith` multiplies pairs of facts, so that `by linarith` alone proves
  `x * y <= a * b` from bounds.

Depends on [[operators-for-any-class]] for how a class names its operations.
Tracked in `docs/library/surface-plan.md`.

Design, with a prototype on `claude/design-goals`:
`docs/language/working-on-goals-design.md`. It proposes that `linarith`
itself finds chains in a plain `Order`.
