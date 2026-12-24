---
title: "ring: use the fast normal form on Nat, and keep products short"
status: open
labels: [proofs,arithmetic,performance]
area: tactics
created: 2026-10-12
updated: 2026-12-24
milestone: [tac-arith]
---

Two ways in which `ring` gets expensive today:

- **On `Nat`** it rewrites with the laws one step at a time and stops early: `(a0 + … + a11) * (a0 + … + a11)` multiplied out
  gives "ring exhausted its rewrite or kernel budget". The same claim in any `CommRing` passes at once, because there one
  program in Heather puts both sides in normal form (`lib/std/tactic/arith/ring.hthr`) and the kernel runs it. `Nat` should
  go the same way, which also gives it function calls as unknowns ([[k1-ring-opaque-atoms]]).
- **With many unknowns** a product is a list of exponents for all of them, so `x * y` among twelve unknowns has twelve
  entries, and each comparison walks the list. Pairs of unknown and exponent would keep it short. The old `ring` ran out of
  steps on an identity between terms of the exponential series with six reciprocals, and it had to be split by hand.

  The smallest example: on `Nat`, `(k + 5) * (k + 5) = k * k + 10 * k + 25` fails with this message, and `(k + 2) * (k + 3)
  = k * k + 5 * k + 6` passes. `sin_den::eq` in `lib/std/analysis/functions/rational_points.hthr` proves an identity on
  `Nat` through its image in a field for this reason.

Measure with `scripts/perf`. The case `ring` in `crates/k1-bench` has only one square on `Nat`; add one in a class with many unknowns.

The text before the move to K1: `git show legacy-final-2026-12:issues/ring-certificate-kernel-cost.md`.
