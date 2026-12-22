---
title: Write P ∧ Q, P ∨ Q and P ↔ Q for propositions
status: open
labels: [k1,syntax,ergonomics]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`∧` and `&&` are one token, and it means the `Bool` operation. A conjunction
has to be written `And<P, Q>`, about 1,200 times in `lib/std`. The library
before K1 wrote `∧` and `∨` about 3,300 times.

- [x] `P ∧ Q` is `And<P, Q>` and `P ∨ Q` is `Or<P, Q>`. `&&` and `||` stay on
  `Bool`.
- [x] Goals print that way, and the result reads back.
- [x] `P ↔ Q` is the library's `Iff<P, Q>`, with `.mp` and `.mpr`. It was a pair
  of functions, and only one statement in `lib/` used it.
- [ ] `∃ x, P(x)` finds the type of `x` from `P`.

Tracked in `docs/library/surface-plan.md`.
