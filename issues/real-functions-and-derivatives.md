---
title: exp, log, sin and cos of real arguments, with their laws and derivatives
status: open
labels: [stdlib, mathematics, constructive, lost-in-cutover]
area: mathematics
milestone: [math-reals, ml-descent]
created: 2026-10-21
updated: 2026-12-24
---

Someone who proves something about softmax, about gradient descent or about an error
bound with `exp` in it needs `exp`, `log`, `sin` and `cos` as functions on the reals,
with their laws and derivatives. Today there is only `exp_rat`, `sin_rat` and `cos_rat`:
real numbers made from a *rational* argument, with almost no laws
(`lib/std/float/elementary/`). `exp(x + y) ≈ exp(x) * exp(y)` can't be said at real `x`.

The general calculus is there, for every ordered field: `Deriv` with sum, product, chain,
quotient, powers and polynomials, the mean value theorem, Taylor's theorem, integrals and
both directions of the fundamental theorem (`lib/std/analysis/calculus/`).

## What the previous library had and today's doesn't

- **The functions at real arguments:** `CReal::exp`, `sin`, `cos`, `log`, with
  `*_respects`.
- **Laws of exp:** `exp_zero`, `exp_add`, `exp_neg_mul`, `exp_pos`, `exp_lt`, `exp_le`,
  `exp_inj`, `exp_dev` (how far `exp` moves), and the same at rationals (`exp_rat_add`, …).
- **Laws of log:** `exp_log`, `log_exp`, `log_mul`, `log_one`, `log_le`, `log_respects`,
  `exp_ln2`, `exp_atanh`.
- **Laws of sin and cos:** `sin_add`, `cos_add`, `sin_neg`, `cos_neg`,
  `sin² + cos² ≈ 1`, bounds and Lipschitz bounds.
- **Derivatives:** `exp_deriv`, `atanh_deriv`, and the rule they came from,
  `DerivOn::of_approx`: a uniform limit of functions whose derivatives converge
  uniformly has the limit as its derivative.

Old files: `git show legacy-final-2026-12:lib/std/num/float/exp_law.hthr`, `trig_law.hthr`
and `elementary_real.hthr` in the same folder, and
`lib/std/analysis/real/{real_exp,real_atanh,real_log,real_log_law,real_fn_limit}.hthr`.
[[elementary-functions-at-reals]] (closed) tells how the proofs went: the laws first at
rationals, from the product of two series, then at reals by continuity.

Eight files of the old library and its tests used `CReal::exp`, and six each mention `real_exp` and `real_log`.
The old proofs are about 5,300 lines in nine files, and `exp` with its derivative can come before `log`, `sin` and `cos`.

Today's `lib/std/analysis/real/{exp,log,log_law}.hthr` has part of the way: slopes and
strict growth of `exp_series` at rational arguments.

## Never written

- Derivatives of `log`, `sin`, `cos`, `sqrt` and `tanh`, and an inverse function rule.
- That a derivative is unique.

It comes after the reals have their class instances ([[real-completeness-interfaces]]);
without them no statement here can use `+` or `Deriv`.

Done when the lists above are theorems at `CReal`, stated with operators.

The text before the move to K1: `git show legacy-final-2026-12:issues/real-functions-and-derivatives.md`.
