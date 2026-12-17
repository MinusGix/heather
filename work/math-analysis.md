---
title: Integrate a function with a proved error bound
reviewed: 2026-12-17
milestone: math-reals
---
## Done when
You can ask how finely to divide an interval to get the accuracy you want. For example, integrating the speed 2t from zero to T gives a distance of T², with a bound on the error of the finite sum.

## Evidence
Heather already has real numbers, limits and derivatives. We can talk about the speed in that example, but still need the general construction that adds it up over time.

## Remaining
Show that finer sums converge and that choosing different sample points gives the same answer. Use the bound to compute an approximation for a specific tolerance.

## Resume
Start with a uniformly continuous function on a closed interval. Derive an explicit mesh bound, use completeness and verify the linear example including the zero-length interval.

## Handoff
See [[riemann-integration]], [[real-functions-and-derivatives]], [[euler-lipschitz-ode]] and `lib/std/analysis/real/real_fn_limit.hthr`. Retain a bound that a numerical caller can evaluate.
