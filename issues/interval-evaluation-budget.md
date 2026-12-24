---
title: log of a float can't be proved by evaluation
status: open
labels: [mathematics, float, performance, lost-in-cutover]
area: mathematics
milestone: [float-transcendental]
created: 2026-10-31
updated: 2026-12-24
---

A proof that a float is the correctly rounded `log 3` is one `Refl()`: the kernel runs the
search that encloses the value until one float is left
(`lib/std/float/elementary/transcendental.hthr`). So the enclosure has to fit in the kernel's
budget of steps. Tried today:

| value | binary32 | binary64 |
|---|---|---|
| `exp(2)`, `exp(-3)`, `exp(20)` | fits | fits |
| `log 2` | fits | not tried |
| `log 3` | out of steps | out of steps |

`log 3` stops even at binary16, with "the kernel ran out of steps before it could decide this
declaration". `log 2` is easy, because it needs no series besides the constant. The previous
library proved `log 3` at binary32 with less than half of its budget. So today no logarithm that
needs the series can be proved by evaluation. Wanted: `log` fits at binary32 and binary64.

## What is known from the previous kernel

- Rounding the ends of an interval was the largest part: about six roundings for each term of
  the series, each with the width of the mantissa and a shift.
- For `log`, the series runs in `(A - B)²/(A + B)²`. The divisor has about 110 bits at
  binary64, and every step of the division compares numbers of that length. An enclosure of
  the ratio as a point times the inverse of a short number would avoid it.
- For `exp`, `a / (k + 1)` divides by the argument's own denominator. For a dyadic `a`,
  multiply by an enclosure of `1/(k + 1)` instead.
- `exp(-a)` as `1/exp(a)` avoids the alternating series, and reducing the argument
  ([[interval-log-and-reduction]]) shortens every series.
- Finding the width by comparing with powers of two was tried and dropped. It costs more than
  halving, because a comparison is charged for its length.
- Splitting the proof can help: the enclosure equals a literal interval by one `Refl()`, and
  the rounding of that interval is another.

Measure with `scripts/perf why`, not in seconds.

The text before the move to K1: `git show legacy-final-2026-12:issues/interval-evaluation-budget.md`.
