---
title: "Stochastic rounding: each result is a neighbour, and the bias of each variant"
status: open
labels: [mathematics, floating-point, probability, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-11-25
updated: 2026-12-23
---

Machine learning rounds at random: up with a probability equal to the fraction that is
lost, so that errors cancel over many sums. P3109 has three variants, which differ in how
they use a finite number of random bits.

`round_sr_a`, `round_sr_b` and `round_sr_c` are in `lib/std/float/project.hthr` as
functions of the value and the draw, and no theorem says what they return.

1. **Bring back what was proved.** Every outcome is one of the two neighbours
   (`Format::round_sr_a_faithful`, `_b_`, `_c_`), so every bound for faithful rounding
   holds for each outcome, with no probability in the statement. Old file:
   `git show legacy-final-2026-12:lib/std/num/float/project.hthr`.
2. **In expectation, never written.** FLoPS (after Fitzgibbon and Felix, ARITH 2025)
   proves that the cheapest variant has bias exactly `-2^-(N+1)`, the second is unbiased
   for every exact input, and the third for inputs with finitely many bits. These are sums
   over the `2^N` draws, so [[finite-probability]] is enough, and at a concrete format they
   evaluate. The unbiased variants have `O(√n)` root-mean-square error over `n`
   independent roundings, which needs independence and variance too.

Stochastic rounding is faithful but not monotone. A record of what a rounding satisfies
should therefore keep the two as separate fields
(`docs/library/floating-point-design.md` §5.4).

The text before the move to K1: `git show legacy-final-2026-12:issues/float-stochastic-rounding.md`.
