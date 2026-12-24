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
with their laws and derivatives.

They are in [lib/std/analysis/functions](../lib/std/analysis/functions/README.md), for every
complete Archimedean ordered field: `exp`, `log`, `power(x, r)`, `sqrt`, `sin`, `cos` and
`pi`, each with its laws, its order and its derivative, and that a derivative is unique.
`approx(x, n)` computes them ([[interval-log-and-reduction]]).

`exp`, `sin` and `cos` are sums of `c(n) * x^n / n!`, and the derivative of such a sum is the
sum with the coefficients moved by one. The laws follow from the derivatives: `f(x) * f(-x)`
or `sin(x) * cos(y - x) + …` has derivative `0`, so it is the same everywhere. That
replaces the products of series in the previous library.

## What the previous library had and today's doesn't

- `atanh` with its derivative, and `exp_atanh`: `exp(2 * atanh(x)) ≈ (1 + x) / (1 - x)`. Old file:
  `git show legacy-final-2026-12:lib/std/analysis/real/real_atanh.hthr`.

## Never written

- `tan` and `tanh`, `asin`, `acos` and `atan`.
- **A rule for the derivative of an inverse function.** `log::deriv` and `sqrt::deriv` each
  have their own estimate (`log_error`, `root_error`), and one rule could replace both.
- **Fewer intervals in the calculus.** `Deriv(Interval(a, b), f, p)` is what the mean value
  theorem and the integrals use, and `HasDeriv(f, p)` is the same on the whole line. A
  function with a condition, such as `log`, has `DerivOn` as a third form. One notion with a
  domain does all of it, and Minus agreed on 2026-12-24:

  ```heather
  theorem exp::deriv: HasDeriv(exp, exp)                                            // on the whole line, if nothing is said
  theorem log::deriv: HasDeriv(λ x => log(x), λ x => 1 / x, on = λ x => 0 < x)
  ```

  What the elaborator needs for this is in [[functions-on-a-domain]].
  `positivity` finds the proofs of `0 < x`, as it does in `log(x)`. The rules for sums, products and compositions are then proved once. An interval
  is worth a short way to write it, such as `on = Interval(a, b)`.
- The older `lib/std/analysis/real/{exp,log,log_law}.hthr` prove a part of this for `exp_series`
  at rational numbers. They can go when nothing uses them.

## Done when

The rule for inverse functions is there and `log` and `sqrt` use it, and the older files are gone.

The text before the move to K1: `git show legacy-final-2026-12:issues/real-functions-and-derivatives.md`.
