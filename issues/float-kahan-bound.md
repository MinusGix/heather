---
title: Error bounds for plain and compensated summation
status: open
labels: [mathematics, floating-point, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-11-01
updated: 2026-12-23
---

Someone who sums a list of floats wants a bound on the error, and a better one if they use
compensated summation. `lib/std/float/summation.hthr` defines what a recursive sum is
(`RecSum`), and proves nothing about its error.

## What the previous library proved and today's doesn't

- `Finite::add_rel_error`: the error of one addition, with no underflow term.
- `Format::rec_sum_error`: the plain sum of `n` floats is off by at most
  `γ(n-1)·∑|xᵢ|`.
- `Finite::kahan_step`: in Fast2Sum's order, one step of Kahan's loop loses nothing.

Old file: `git show legacy-final-2026-12:lib/std/num/float/summation.hthr`. They need the
error model first ([[float-error-sharper-model]]). `fast_two_sum`, which `kahan_step`
used, is in `lib/std/float/eft.hthr`.

## Never written: the bound for the whole loop

Kahan's sum is off by at most `(2u + O(n·u²))·∑|xᵢ|` (Higham, Theorem 4.8). Neumaier's
variant, which branches on `|s| >= |x|`, has the cleaner
`|ŝ - ∑| <= 2u·|∑| + O(n·u²)·∑|xᵢ|`.

Kahan's step is exact only in Fast2Sum's order, and the algorithm doesn't ensure that
order. So Higham's proof uses the standard model on all four operations of every step and
follows the `(1 + d)` factors through the compensation. The statement needs the trace of
`s`, `c`, `y` and `t` as a relation, like `RecSum`, and the `O(n·u²)` term written out.
Neumaier's variant is the smaller first target: each step is `kahan_step` in one order or
the other.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-kahan-bound.md`.
