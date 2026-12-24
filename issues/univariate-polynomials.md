---
title: "Univariate polynomials over a commutative ring: evaluation, degree, division with remainder"
status: open
labels: [stdlib,mathematics,algebra,polynomial]
area: mathematics
milestone: [math-number-theory]
created: 2026-11-10
updated: 2026-12-24
---

The library has no polynomial type. `ring` normalises polynomial expressions
(`lib/std/tactic/arith`) but keeps the type to itself, and `lib/std/algebra/hurwitz.hthr` has
formal series. Waiting for it: [[power-series-evaluation]], [[taylor-model-enclosures]], the
polynomial algebra of [[ml-gaussian-states]], CRC and GF(2^n).

## Scope

- `Poly(R)` as coefficient lists up to trailing zeros. Decide whether equality is `≈` or lists
  are normalised when `R` can test for zero, and write down why. An instance of `CommRing`,
  evaluation as a ring homomorphism, Horner's rule.
- Degree and leading coefficient where `R` can test for zero; division with remainder by a monic
  polynomial; the factor theorem; a nonzero polynomial over an integral domain has at most
  `degree` roots.
- Truncation to and from [[formal-power-series]].
- `GF(2)[x]`, with multiplication without carries on words as its computation, for CRC and
  GHASH.

`Deriv::poly` (`lib/std/analysis/calculus/derivative.hthr`) differentiates `∑ c(i)·x^i` given as a
function `c`. It should become a statement about `Poly`.

Done when an analysis client cites that evaluation is a homomorphism, and the CRC-32 of a
literal buffer is stated as a polynomial remainder and evaluated.

The text before the move to K1: `git show legacy-final-2026-12:issues/univariate-polynomials.md`.
