---
title: Prove closed inequalities about reals by computing enclosures
status: open
labels: [reals, intervals, float, lost-in-cutover]
area: mathematics
created: 2026-10-27
updated: 2026-12-23
---

Someone who needs `exp(1) < 3` or `log 2 > 0.69` in a proof wants to write one word and
have the number computed. The previous library had `by intervals()` for it. Today it can be
done by hand, and this checks:

```
import std::float::elementary::real;
theorem e_lt_3(): cLt(exp_rat(rone()), ofRat(ofInt(OfNat(3)))) {
    enclosed_lt_of_search(exp_rat_enclosed(interval_mul, checked_mul, rone()),
        real_enclosed(ofRat(ofInt(OfNat(3)))), 8, 16, 3, Refl())
}
```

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

- **`log` in the tactic.**
- **Reduce the argument of `exp`:** `exp(a) = exp(a / 2^k)^(2^k)`. The series starts to
  converge only after `2·|a|` terms, and `exp(100)` has terms near `2^80`.
- **Reduce `sin` and `cos` by multiples of π/2**, with an enclosure of π from Machin's
  formula.

The text before the move to K1: `git show legacy-final-2026-12:issues/interval-log-and-reduction.md`.
