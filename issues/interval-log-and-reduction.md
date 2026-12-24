---
title: Prove closed inequalities about reals by computing enclosures
status: open
labels: [reals, intervals, float, lost-in-cutover]
area: mathematics
created: 2026-10-27
updated: 2026-12-24
---

Someone who needs `exp(1) < 3` or `log 2 > 0.69` in a proof wants to write one word and
have the number computed. That works now:

```heather
import std::analysis::functions;

theorem e: exp<CReal>(1) < 3 { approx::lt(Refl()) }
theorem log_two: 69 / 100 < log<CReal>(2) { approx::lt(Refl()) }
```

`approx(x, n)` ([approx.hthr](../lib/std/analysis/functions/approx.hthr)) finds a rational number
within `1/2^n` of `x` from what `x` is made of: rational numbers, `+ - * /`, `exp`, `log`,
`sin`, `cos`, `sqrt`, `pi`, `power`, `max` and `cabs`. Each has its theorem. `approx::lt`
takes more and more places until the numbers are apart. This is without the tactic and the
interval arithmetic of the previous library, whose list is below.

How far it gets in one proof by `Refl()`:

| Number | Binary places |
| --- | --- |
| `exp(1)`, `pi`, `sqrt(2)` | 1000 |
| `log(3)` | 1000, if the proof of `0 < 3` has a name ([[default-argument-open-while-proving]]) |
| `log(1000)` | 300 |
| `exp(20)` | 300 |
| `exp(100)` | 100 |
| `exp(exp(exp(1)))` | 200 |
| `sin(50)` | 50 |
| `sin(100)` | not 20. The argument should be reduced first, see below |

What is missing for daily use: `<=` where both sides are equal, a relation with a variable in
an interval, and a tactic that finds the inequality to compute inside a larger goal.

## What the previous library had and today's doesn't

- **The tactic** `by intervals()` for `<`, `<=` and apartness between closed expressions
  over the rationals and the reals, with `+`, `-`, `*`, inverse, natural powers, and `exp`,
  `sin` and `cos` of rational or real arguments. Old file:
  `git show legacy-final-2026-12:lib/std/tactic/interval_tactic.hthr`. `RealExpr`, which
  it read goals into, is still in `lib/std/float/creal_interval.hthr`.
- **Enclosures of products, inverses and powers of reals:** `Interval::mul_has_real`,
  `recip_has_real`, `pow_has_real`. Without them `real_expr_enclose` is proved only for a
  single number, not for an expression (`git show
  legacy-final-2026-12:lib/std/num/float/creal_interval.hthr`).
- **Enclosures at real arguments:** `exp_enclose`, `sin_enclose`, `cos_enclose` and the
  argument halving in `trig_reduced` (`lib/std/float/elementary/real.hthr`) are functions
  with no theorem (old: `exp_enclose_has`, `trig_at_has`); so is `log_box`. The old proofs
  are in `lib/std/num/float/elementary_real.hthr` and `transcendental.hthr`.

## Never written

- **Reduce the arguments of `sin` and `cos`,** as `exp(a) = exp(a / 2^k)^(2^k)` does for `exp`
  ([rounded_squares.hthr](../lib/std/analysis/functions/rounded_squares.hthr)). Either by
  multiples of `pi / 2`, since `pi` has digits and `sin::period` is proved, or by
  `cos(2x) = 1 - 2 * sin(x)^2`, with a pair of rounded numbers. The terms of the series for
  `sin(100)` get as large as `2^140`.

The text before the move to K1: `git show legacy-final-2026-12:issues/interval-log-and-reduction.md`.
