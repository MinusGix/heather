---
title: "Formal power series: composition, Newton for roots, dual numbers"
status: open
labels: [stdlib, mathematics, analysis, lost-in-cutover]
area: mathematics
milestone: [math-reals, ml-layers]
created: 2026-10-27
updated: 2026-12-24
---

A formal power series is a list of all derivatives at a point, with no question of
convergence. That is enough for a derivative of a program, for Newton's method on series, and
for expansions in a small number. The design is `docs/library/analysis-foundations-design.md` §5
and §3.4: `coeff(n)` stands for the `n`-th derivative, with no factorial, so everything computes
at `Int` and `Rat`.

`lib/std/algebra/hurwitz.hthr` has the first part: `Hurwitz<K>` with its ring laws, the shift `d`
and the product rule, `exp`, `sin` and `cos` with their laws, uniqueness for `F' = c·F`, orders of
vanishing, and Newton's inverse (`newton_inverse_error`: `k` steps are right to order `2^k`).

## Lost in the move

- `Hurwitz::coind`: two series are equal if some relation between them is kept by `d` and gives
  equal heads. `Hurwitz::ext` covers only the case where the derivatives are equal already.
- `Hurwitz::mul_first`, the product rule for the first two coefficients. It is the step on which
  derivatives by dual numbers rest.
- In the file next to it, Vandermonde's identity and the laws of falling powers under the
  difference operator (`Nat::vandermonde`, `Ring::delta_falling`, `Ring::falling_sum`).

Old files: `git show legacy-final-2026-12:lib/std/algebra/hurwitz.hthr` and
`…:lib/std/algebra/difference.hthr`.

## Never written

- Composition when `coeff(0) ≈ 0`.
- Newton's method for a simple root of a polynomial, not only for an inverse.
- The bridge to ordinary power series over a ring that contains the rationals (`a_n / n!`).
- Derivatives by dual numbers: evaluating a polynomial program at `x + ε` gives `(f(x), f'(x))`.
  Machine learning wants this one ([[ml-layers-reverse-mode]]).
- Truncated series as finite vectors to compute with, and what a coefficient costs to check that
  way. Polynomials themselves are [[univariate-polynomials]].

Codata isn't the representation: the product is defined by corecursion up to `+`, which a guard
condition refuses for a series over any ring.

The text before the move to K1: `git show legacy-final-2026-12:issues/formal-power-series.md`.
