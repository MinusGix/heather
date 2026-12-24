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
- [ ] `by ring` proves `2 * x = x + x` in `Int`. With `≈` it does. With `=` it says "normal forms
  differ", though `x * x + x = x * (x + 1)` works (tried 2026-12-24).
- [x] Use it in `lib/std/algebra` and `lib/std/analysis`, together with division, `rw` and method calls. `half` is gone.

`1.5` and other ways to write a number are [[decimals-suffixes-and-word-patterns]].

Tracked in `docs/library/surface-plan.md`.

## From merged issues

- [[carrier-division-through-class]]: `Rat` keeps a division of its own (`rdiv`, `div_mul_cancel`, `apart_div`, … in `lib/std/num/rat.hthr`) and `CReal` another (`cdiv`). With `/` stated once for `OrderedField`, they should become the class's at their instance. Two things belong to `Rat` alone: a closed divisor such as in `1 / 2` is decided by computing, and `¬(b ≈ 0)` is enough to divide.
- [[inverse-power-notation]]: The previous library had `x⁻¹`, `x / y` and `x ^ n` with an integer `n` at `Rat` and `CReal`, where a negative power asks for a proof that `x` is apart from 0 and `x ^ (-1)` agrees with `x⁻¹`. No junk value `0⁻¹ = 0`. Laws for integer exponents were never written: `x ^ (m + n)`, `(x * y) ^ n`, `(x ^ m) ^ n`. Today `rpow` in `lib/std/num/rat.hthr` has the integer power, without notation.

## Log

- 2026-12-24: `m + 1` as `Succ(m)` also matters in types: `Matrix<K, m + 1, 2>` is refused where `Matrix<K, Succ(m), 2>` is expected, and `Matrix<K, 1 + m, 2>` fits. With the change, all three are one type.
