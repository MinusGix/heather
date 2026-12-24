---
title: Powers, sums, division, numerals and absolute value for any class
status: open
labels: [k1, elaborator, notation, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

Design: [class-notation-design.md](../docs/language/class-notation-design.md).

- [x] Numerals from 2 up. `x + x ≈ 2 * x`, with `of_nat as 2` in `Semiring`.
- [ ] `x⁻¹` and `x / y`, where the proof that `y` is apart from zero is found, and is
  automatic for a numeral. Then `e / 2` replaces `half(e)`. Decided on 2026-12-23
  ([division-design.md](../docs/language/division-design.md)). The old checker had both, and today
  `/` has no meaning on `Rat`.
- [x] `x ^ n`, as `fn pow as ^(…)` says.
- [x] `∑ i < n, f(i)` and `∏`.
- [x] `|x| <= e`, which is `Bound(x, e)`. No lambda has `<=` there, so it didn't have to wait.
- [x] `m + 1` as a pattern, and `ℕ` for `Nat`.
- [ ] `|x|` alone and `|x| < e`. They read as lambdas until `|x| e` is gone ([[one-spelling-pass]]).
- [ ] `m + 1` as an expression is `Succ(m)`. Decided, as a round of its own: about eleven old proofs
  spell out the steps of a sum.
- [ ] `ring` with exponents that are sums of unknowns, `x ^ 5000`, `(x ^ m) ^ n` and `(x * y) ^ n`.
- [ ] `by ring` proves `2 * x = x + x` in `Int`. With `≈` it does. With `=` it says "normal forms
  differ", though `x * x + x = x * (x + 1)` works (tried 2026-12-24).
- [ ] Use it in `lib/std/algebra` and `lib/std/analysis`, together with division, `rw` and method calls.

`1.5` and other ways to write a number are [[decimals-suffixes-and-word-patterns]].

Tracked in `docs/library/surface-plan.md`.
