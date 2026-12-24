---
title: Powers, sums, division, numerals and absolute value for any class
status: open
labels: [k1,elaborator,notation]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

Design: [class-notation-design.md](../docs/language/class-notation-design.md).

- [x] Numerals from 2 up. `x + x ≈ 2 * x`, with `of_nat as 2` in `Semiring`.
- [x] `x / y` and `x⁻¹`, where `positivity` finds the proof that `y` is apart from zero
  ([design](../docs/language/division-design.md)).
- [ ] Division in a field without an order, and `CReal` as an ordered field.
- [x] `x ^ n`, as `fn pow as ^(…)` says.
- [x] `∑ i < n, f(i)` and `∏`.
- [x] `|x| <= e`, which is `Bound(x, e)`. No lambda has `<=` there, so it didn't have to wait.
- [x] `m + 1` as a pattern, and `ℕ` for `Nat`.
- [ ] `|x|` alone and `|x| < e`. They read as lambdas until `|x| e` is gone ([[one-spelling-pass]]).
- [ ] `m + 1` as an expression is `Succ(m)`. Decided, as a round of its own: about eleven old proofs
  spell out the steps of a sum.
- [ ] `ring` with exponents that are sums of unknowns, `x ^ 5000`, `(x ^ m) ^ n` and `(x * y) ^ n`.
- [ ] Use it in `lib/std/algebra` and `lib/std/analysis`, together with division, `rw` and method calls. Then `e / 2` replaces `half(e)`.

Tracked in `docs/library/surface-plan.md`.
