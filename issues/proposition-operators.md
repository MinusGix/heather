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

- [ ] `P ∧ Q` is `And<P, Q>` and `P ∨ Q` is `Or<P, Q>`. `&&` and `||` stay on
  `Bool`.
- [ ] Goals print that way, and the result reads back.
- [ ] `↔` builds a pair of functions, while the library states `Iff<P, Q>` with
  `.mp` and `.mpr`. They should be one type. Changing what `↔` means affects
  the proofs that use it, so look at those first.
- [ ] `∃ x, P(x)` finds the type of `x` from `P`.

Tracked in `docs/library/surface-plan.md`.
