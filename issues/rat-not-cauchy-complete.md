---
title: Prove the rationals are not Cauchy complete
status: open
labels: [stdlib,mathematics,reals,number-theory]
area: mathematics
milestone: [math-reals]
created: 2026-11-06
updated: 2026-12-24
---

`CauchyComplete` (`lib/std/analysis/sequence.hthr`) is a class with a consumer,
`Contraction::fixed_point`. To show that it asks for something, prove that the rationals
don't have it: no function sends every Cauchy sequence of rationals to a limit.

Plan (`docs/library/sequences-and-completeness.md` §3):

1. `root_floor(2, n + 1)` is a Cauchy sequence, from `root_floor_regular`
   (`lib/std/num/rat.hthr`).
2. A limit `l` has `l·l ≈ 2`: the squares converge to `l·l`, and `root_floor_spec` pins that
   limit at 2 from both sides.
3. `l·l ≈ 2` means `num² = 2·den²` with `den > 0`. Over the natural numbers that has no
   solution, by descent: `a² = 2b²` makes `a` even, then `b` even, with a smaller `b`. That √2 is
   irrational is worth a theorem of its own in `nat.hthr` or `int.hthr`; today's facts about
   `half`, `low_bit` and `Even` are there.

[[real-completeness-interfaces]] owns the instance at the reals.

The text before the move to K1: `git show legacy-final-2026-12:issues/rat-not-cauchy-complete.md`.
