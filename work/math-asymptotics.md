---
title: Say how good an asymptotic approximation is
reviewed: 2026-12-17
milestone: math-reals
---
## Done when
For an approximation to the sum 1 + 1/2 + … + 1/n, you can ask how large n has to be for a given error. The proof supplies an actual threshold.

## Evidence
Heather has limits and finite sums. The analysis design works out how to keep the constants and thresholds that big O notation usually hides.

## Remaining
Make those bounds survive adding, multiplying and composing approximations. Try the rules on harmonic numbers and see which steps would carry over to Stirling’s formula.

## Resume
Start with a simple tail estimate with a computable constant. Then target the remainder after log n, Euler’s constant and 1/(2n). Separate missing logarithm estimates from general asymptotic rules.

## Handoff
See [[asymptotic-relations]], [[harmonic-and-stirling-asymptotics]] and §§6 and 9 of `docs/library/analysis-foundations-design.md`.
