---
title: Say how good an asymptotic approximation is
reviewed: 2026-12-23
milestone: math-reals
---
## Done when
For an approximation to the sum 1 + 1/2 + … + 1/n, you can ask how large n has to be for a given error. The proof supplies an actual threshold.

## Evidence
Heather has limits, finite sums and a logarithm on the reals (`lib/std/analysis`). The [design](../docs/library/analysis-foundations-design.md) works out how to keep the constants and thresholds that big O notation usually hides. None of that is written yet.

## Remaining
Make those bounds survive adding, multiplying and composing approximations. Try the rules on harmonic numbers and see which steps would carry over to Stirling’s formula.

## Resume
Start with a simple tail estimate with a computable constant. Then target the remainder after log n, Euler’s constant and 1/(2n). Separate missing logarithm estimates from general asymptotic rules.

## Handoff
See [[asymptotic-relations]], [[harmonic-and-stirling-asymptotics]] and §§6 and 9 of `docs/library/analysis-foundations-design.md`. The logarithm and its laws are in `lib/std/analysis/real`.
