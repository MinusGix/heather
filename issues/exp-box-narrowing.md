---
title: Round exp and log with a search that is proved to end
status: open
labels: [mathematics, reals, float, lost-in-cutover]
area: mathematics
milestone: [float-transcendental]
created: 2026-10-31
updated: 2026-12-23
---

`float_exp` and `float_log` (`lib/std/float/elementary/transcendental.hthr`) return an
`Option`: they enclose the real value more and more tightly until only one float is left,
and give up after a number of tries. A caller wants the plain function, with a proof that
the search ends and that the result is correctly rounded. Today there is neither.

## What the previous library had for `exp`

- **The result is right:** `Float::exp_correct`, `Float::log_correct`. Today only the
  step for `exp` at a finite argument is there (`exp_fin_box`).
- **The gap:** `Format::exp_off_grid`. `exp` of a float other than 0 stays a computable
  distance away from every number where the rounding changes. The proof goes through
  Padé approximants of `exp` (`CReal::exp_apart_lattice`).
- **The search ends:** `CReal::enclosed_narrows`, `Format::round_real_ends`, and
  `Float::exp_total`, a function with no `Option`, with `exp_total_correct`.

Old files: `git show legacy-final-2026-12:lib/std/num/float/pade.hthr`,
`round_real.hthr` and `transcendental.hthr` in the same folder. `lib/std/float/pade.hthr`
has part of the first one. The closed [[exp-log-grid-gap]] tells how it was found.

## Never written

- **The same for `log`.** For a boundary `g ≠ 0`, `exp(g)` stays a fixed distance from
  every float `q`. If `log q` were within `ε` of `g`, then `q = exp(log q)` would be
  within `exp(|g| + 1)·ε` of `exp(g)`. So the gap for `log` follows from the gap for
  `exp`, `exp(log q) ≈ q` and the growth of `exp` ([[real-functions-and-derivatives]]).
  `g = 0` is `q = 1`, which is answered before the search. flean's `LogTermination.lean`
  does it this way. One distance per point is enough, not one for the whole grid.
- **The cheap boxes narrow too.** `exp_total` searched over the slower boxes
  `x.at(n) ± 2^-n`. `exp_box` sums the series in dyadics, and nobody has proved that its
  width goes to zero. That takes the width of `interval_add`, `interval_mul` and of
  rounding at precision `p`.

The text before the move to K1: `git show legacy-final-2026-12:issues/exp-box-narrowing.md`.

## From merged issues

- [[log-grid-gap]]: For log, flean reads the distance through exp, and only at the two ends of the cell that holds a rational approximation. The old law for reading log at a rational was `CReal::exp_log_rat` in `lib/std/analysis/real/real_log.hthr`.
