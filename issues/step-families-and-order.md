---
title: Step families: a program in a step, its limit and its order of convergence
status: open
labels: [stdlib,mathematics,analysis,reals,continuous-time]
area: mathematics
milestone: [math-reals]
created: 2026-11-10
updated: 2026-12-24
---

A vocabulary for a program that is written against a step size, and for what its limit says
about any one run (`docs/surveys/continuous-time-survey.md` §3 and §5.2). Riemann sums and
Euler's method are the first customers. Today a limit is a `SeqConverges`
(`lib/std/analysis/sequence.hthr`), which has no rate that one can read off.

Scope, for every ordered field:

- a family indexed by the resolution, with a limit and an *order*: a record with `l`, `C`, `p`
  and the bound `|xs(k) - l| <= C·dt(k)ᵖ`. `SeqConverges` follows, with a modulus that is read
  and not searched for;
- transfer: `<=`, `≈` and images under uniformly continuous maps pass from every step to the
  limit. This is the constructive form of Imada and Hsu's Transfer rule (arXiv 2611.12761);
- Richardson's combination: a family with error `c·dt + O(dt²)` gives one of order 2 from two
  runs, and the general step from order `p` to `p + 1`;
- for a Lipschitz `f`, the Riemann sum at step `dt` is within `L·(b - a)·dt/2` of the integral.
  The integral exists (`uniform_integral`, `lib/std/analysis/calculus/integral.hthr`), without
  this rate;
- as a check, `∫₀ᵀ 2t dt ≈ T²` from `integral_derivative`, and the same value from two runs by
  Richardson.

Some of it was proved for examples at `Rat`: the error is linear in the step, `<=` transfers,
and Richardson is exact for the falling body (`dt_linear_error`, `dt_transfer_le`,
`fall_richardson`). See
`git show legacy-final-2026-12:lib/_tests/std/analysis/continuous_time_tests.hthr`.

When [[certified-expansions]] exists, an error expansion in the step is an instance of its
record, and the Richardson theorem should be restated over it.

The text before the move to K1: `git show legacy-final-2026-12:issues/step-families-and-order.md`.
