---
title: Prove that each float operation is correctly rounded
status: open
labels: [mathematics, reals, floating-point, design, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-10-20
updated: 2026-12-24
---

Someone who proves an error bound for a float program starts from "`a + b` is the exact
sum, rounded". The library computes that sum, but no longer proves the sentence.

`lib/std/float/arith.hthr` defines `fadd`, `fsub`, `fmul`, `ffma`, `fdiv`, `fsqrt` and
`fconvert`, and evaluates them at binary64. The only theorems about them are the tables of
special values (`float_add_nan`, `float_mul_zero_inf`, …). The rounding core is proved:
`round_at_correct` and `round_signed_correct` (`lib/std/float/round/real.hthr`) say that
rounding by shifts satisfies `RoundsTo` in every mode, and `rounds_unique` says that this
fixes the result. The step from there to the operations is missing. The P3109 operations
have it (`op_add_projects`, … in `lib/std/float/p3109/ops.hthr`).

What we want, for each operation:

```
theorem fadd_correct(F: Format, a, b: Finite(F), m: Mode):
    RoundsTo(F, m, radd(fval(F, a), fval(F, b)), fadd(F, a, b, m))
```

## What the previous library proved and today's doesn't

- **Each operation is correctly rounded:** `Format::round_sum_correct`, then `Finite::add_correct`, `sub_correct`,
  `mul_correct`, `fma_correct`, `div_correct`, `sqrt_correct`, `convert_correct`,
  `convert_exact`. Six files used `add_correct`, four `mul_correct`.
- **Order doesn't matter:** `Finite::add_comm`, `mul_comm`.
- **The sign of the result, zeros included:** `add_sign`, `mul_sign`, `fma_sign`,
  `div_sign`, `sqrt_sign`, `convert_sign`.
- **Neighbours:** `next_up` and `next_down` are the next floats (`next_up_spec`,
  `next_down_spec`), and how far apart floats are (`next_up_spacing`, `next_up_gap`). Today `next_up` and the
  relation `IsNextUp` are defined and nothing connects them.
- **Every mode lies between two:** `rounds_ge_down`, `rounds_le_up`.
- **Rounding with fewer digits:** `Format::window_rounds`: rounding a number of which only the top digits and a
  "something follows" bit are kept gives the same float. `lib/std/float/window.hthr` stops before it.
- **Literals:** the decimal and hex literals are correctly rounded
  (`round_decimal_correct`, `round_hex_correct`).

Old files: `git show legacy-final-2026-12:lib/std/num/float/arith.hthr`, `round.hthr`,
`round_at.hthr`, `literal.hthr` and `window.hthr` in the same folder. The design is
`docs/library/floating-point-design.md`; §10 to §20 tell what was proved and how.

What else went is in issues of its own: the error model ([[float-error-sharper-model]]),
summation ([[float-kahan-bound]]), round to odd ([[float-double-rounding]]), stochastic
rounding ([[float-stochastic-rounding]]), `exp` and `log` ([[exp-box-narrowing]]), and the
check against a processor ([[float-conformance-vectors]]).

Decided earlier: a format is data (precision and exponent range), a float's value is a
dyadic rational, and the reals enter only through a transfer to any ordered field.

The text before the move to K1: `git show legacy-final-2026-12:issues/floating-point-formalization.md`.
