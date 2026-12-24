---
title: Error bounds for a rounded result and for each float operation
status: open
labels: [mathematics, floating-point, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-10-25
updated: 2026-12-23
---

The sentence that every error analysis begins with is gone from the library: a correctly
rounded result `r` of `x` satisfies `|r - x| <= u·|x| + η`. `lib/std/float/error.hthr`
still defines `unit_roundoff`, `eta` and `gamma`, but proves only that they aren't
negative. A user can't bound the error of a single addition.

## What the previous library proved and today's doesn't

- `Format::rounding_error` (at most half a unit in the last place, or one in the directed
  modes), `relative_error` in the normal range, `subnormal_error` below it,
  `standard_model` (`r ≈ (1 + d)·x`), and `error_bound`, which joins them.
- One corollary per operation: `Finite::add_model`, `sub_model`, `mul_model`, `fma_model`,
  `div_model`.
- Composition: `gamma_add`, `gamma_mono`, `theta_mul`, `gamma_prod` (a product of `n`
  factors `1 + d` is `1 + θ` with `|θ| <= γ(n)`).
- The same at the reals, for a real of either sign: `Format::real_error`,
  `real_faithful_error`, `Finite::sqrt_real_error`.

Old files: `git show legacy-final-2026-12:lib/std/num/float/error.hthr` (638 lines, today
87), `arith.hthr` and `float_real.hthr` in the same folder.
`docs/library/floating-point-design.md` §13, §17 and §18 describe them.

## When it comes back, state it better

The Coq survey (`docs/surveys/coq-hardware-floats-survey.md` §5.1 and §5.2) found
sharper forms, none of which was ever in Heather:

1. To nearest, `|d| <= u/(1 + u)` in the normal range (Jeannerod and Rump, *On relative
   errors of floating-point operations*, Math. Comp. 2018). The worst case is the
   midpoint just above a power of two.
2. Relative or absolute, never both: `r ≈ (1 + d)·x + e` with `d·e = 0`.
3. A sum that rounds into the subnormal range is exact, since both operands are multiples
   of the smallest subnormal. So `add` and `sub` need no `η`, and neither does summation.
4. The bound relative to the result: `|r - x| <= u·|r|`.
5. Rounding outward from the nearest result: `next_down` of it is at most the result of
   rounding down. Interval code that never changes the rounding mode needs this.

Customers: summation ([[float-kahan-bound]]), dot products for machine learning
([[ml-scalar-refinement]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/float-error-sharper-model.md`.
