---
title: Powers, sums, division, numerals and absolute value for any class
status: open
labels: [k1,elaborator,notation]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

- [ ] Numerals from 2 up. `x + x ≈ 2 * x` fails, because `2` is a `Nat`.
- [ ] `x / y`, where the proof that `y` is apart from zero is found, and is
  automatic for a numeral. Then `e / 2` replaces `half(e)`. A default such as
  `h: Apart(y) := by apart` can do it now ([[proofs-from-the-context]]).
- [ ] `x ^ n`. It says `unknown name`.
- [ ] `∑ i < n, f(i)` and `∏`. They parse, and need `MonoidRel::range`, which the
  library no longer has. The previous library used them 366 times.
- [ ] `|x|`. This reads as a lambda until `|x| e` is gone, so it comes after
  the formatter pass. `|x| <= e` can mean `-e <= x ∧ x <= e`, as `Bound` does, so
  a class needs no absolute value of its own.

Design: [docs/language/class-notation-design.md](../docs/language/class-notation-design.md),
for all of these but division. A prototype is on the branch `claude/design-notation`.
`|x| <= e` turns out not to need the formatter pass, since no lambda has `<=` there. Only
`|x|` alone does. Nothing here is ticked until Minus has decided and it is on master.

Tracked in `docs/library/surface-plan.md`.
