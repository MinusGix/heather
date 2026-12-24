---
title: Settle the float library's two equalities (IEEE vs datum)
status: open
labels: [mathematics,floating-point,design]
area: mathematics
milestone: [math-float]
created: 2026-11-26
updated: 2026-12-23
---

The float library has two equalities on `Float(F)`, and neither their names nor the theorems
say which one is meant:

- `float_Same` (`lib/std/float/round/core.hthr`) is IEEE comparison. NaN is unequal to
  itself, and the two zeros are equal. The uniqueness of rounding uses it.
- `SameDatum` (`lib/std/float/p3109/codes.hthr`) is identity of data: the same value, the
  same infinity, or both NaN. The round trips of the P3109 codes use it.

Both are right for their uses. Decide a convention: probably `SameDatum` as the default for
round trips and specifications, moved out of the P3109 folder, and `float_Same` renamed to
say that it is IEEE's. State the first as an equivalence and the second as symmetric and
transitive, prove that they agree when nothing is NaN, and update
`docs/library/floating-point-design.md` §4.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-datum-equality.md`.
