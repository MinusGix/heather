---
title: Integrate a function with a proved error bound
reviewed: 2026-12-23
milestone: math-reals
---
## Done when
You can ask how finely to divide an interval to get the accuracy you want. For example, integrating the speed 2t from zero to T gives a distance of T², with a bound on the error of the finite sum.

## Evidence
The main theorem is there. `lib/std/analysis/calculus` has the integral of a uniformly continuous function as a limit of finite sums, that it is unique, and both directions of the fundamental theorem. So integrating the speed 2t gives T² by finding a derivative.

## Remaining
A number for the reader: how many pieces are enough for a given error, and a computed approximation that comes with it. The sums cut the interval in halves, so other sample points are open too.

## Resume
Write the example with the speed 2t from `integral_derivative` in `lib/std/analysis/calculus/ftc.hthr`. Then read a number of pieces out of `riemann_sum_near` for a function with a Lipschitz bound, and compute the sum for an error of 1/100 with rational numbers.

## Handoff
See [[riemann-integration]], [[real-functions-and-derivatives]] and [[euler-lipschitz-ode]]. Include the interval of length zero. Keep a bound that a numerical caller can evaluate.
