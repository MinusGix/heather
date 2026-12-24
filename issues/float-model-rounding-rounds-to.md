---
title: Prove the generated model's float rounding satisfies RoundsTo
status: closed
labels: [mathematics,floating-point,x86,native]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-23
---

The first concrete step of the bridge in
[[float-ops-agree-with-sse-model]]: the rounding at the bottom of the
generated x86-64 model's SSE arithmetic meets the float library's
specification. Everything above it (which operands, which special case,
which lane) is plumbing by comparison.

## What the model's rounding is

`vendor/sequent-isa/x86isa.hthr` rounds a nonnegative rational `n / d` by
searching the encodings, generically in the number of fraction bits:

- `sq_float_grid_magnitude(fraction_bits, code)`: the value of the
  nonnegative finite pattern `code`, in units of the least subnormal. The
  pattern itself below `2^fraction_bits`, and
  `(2^fraction_bits + code mod 2^fraction_bits) · 2^(exponent − 1)` above.
- `sq_float_grid_bracket(fraction_bits, fuel, n, d, lo, hi)`: bisection for
  the largest pattern whose magnitude times `d` is at most `n`.
- `sq_f32_round_magnitude(n, d)`: an overflow test
  (`(2^25 − 1) · 2^252 · d ≤ n`), the bracket over all finite patterns in 31
  steps, then nearest-even by comparing `n − mag(lo)·d` with
  `mag(lo + 1)·d − n` and taking the even pattern at a tie.
- `sq_f32_round_directed(m, negative, n, d)`: the bracket, then `lo` or
  `lo + 1` according to the mode, the sign, and whether the value is exact;
  overflow gives the infinity or the largest finite value.
- `sq_f64_…` and `sq_f16_…` are the same functions at other widths.

## The lemmas, in order

1. **Patterns are the library's floats.** From
   [[float-ieee-interchange-encoding]]:
   `sq_float_grid_magnitude(F, code) · 2^qmin = of_bits(code).val()` for a
   finite nonnegative pattern, strictly increasing in `code`.
2. **The bracket finds the float below.** If `mag(lo)·d ≤ n < mag(hi)·d` and
   the fuel is at least the number of bits of `hi − lo`, the result `c` has
   `mag(c)·d ≤ n < mag(c + 1)·d`. Induction on the fuel, in `Nat`. With
   lemma 1 this is `Finite::Below(n / d, of_bits(c))`, and `of_bits(c + 1)`
   is `Finite::Above`.
3. **Nearest-even.** The two differences compared are the distances to the
   neighbours scaled by `d`; the even pattern is the even significand. So
   the result satisfies `Finite::NearestEven(n / d, ·)`. The overflow
   constant is the largest finite value plus half a unit in its last place,
   which is the library's `F.ovf()`, so the overflow branch is `F.Over`.
4. **Directed modes.** The same from lemma 2 for `Finite::Above` and
   `Finite::Below`, with `F.Exceeds` and `F.Undercuts` at overflow.
5. **Sign.** The model rounds the magnitude and attaches the sign, turning
   "toward positive" on a negative value into "toward zero on the
   magnitude". `RoundsTo` at a negative real is stated the same way round.

Together:

```
theorem sq_f32_round_mode_rounds_to(m, negative, n, d, positive: 0 < d):
    RoundsTo(binary32(), mode_of(m), signed(negative, n / d),
        Float::of_bits(binary32(), sq_f32_round_mode(m, negative, n, d)))
```

stated once over `fraction_bits` and instantiated at 10, 23 and 52.

## The first instruction

`sq_f32_add_finite(m, a, b)` rounds the integer `units(a) + units(b)` over 1,
and `units(w) · 2^qmin` is `of_bits(w).val()`. So the model's result
satisfies `RoundsTo` at `a.val() + b.val()`. `Finite::add_correct` says the
library's does. `Format::rounds_unique` gives `Float::Same`, and two
canonical floats that are the same and not zeros have the same bits. Exact
zero sums are the remaining case: the model's rule (negative zero only when
rounding toward negative, unless both operands are zeros of one sign) against
`Mode::sum_zero_neg`, a finite check over signs and modes.

Result: for finite operands with DAZ and FTZ clear,
`to_bits(Float::add(of_bits(a), of_bits(b), mode)) = (model's ADDSS lane).snd`.

## Why prove it when it is tested

- The replay cannot reach binary64: 268 of 344 binary64 rounding cases get
  no answer from the evaluator ([[nat-wide-evaluation]]). A proof generic in
  `fraction_bits` covers binary64 without evaluating anything.
- It is evidence about the translated artifact itself, independent of
  whether the translation from HOL is faithful
  ([[hol-generated-isa-models]] item 2).
- After it, a theorem about a float computation in Heather and a theorem
  about compiled SSE code are about the same function.

## Not in this issue

- Infinite and NaN operands (`sq_ss_arithmetic`): a finite case split, each
  case small, once the finite case is done. NaN results agree only as "is a
  NaN" until [[float-nan-payloads]].
- The status flags the model computes beside the result
  (`sq_f32_round_flags`): [[float-exception-flags]].
- DAZ and FTZ: excluded by hypothesis on MXCSR,
  [[x86-mxcsr-entry-assumption]].
- Multiplication (`n = units(a)·units(b)`, `d = 2^149`), division, square
  root, FMA, the conversions, packed lanes: each is the same argument with a
  different `n / d` once the rounding theorem exists.

## Risk

The generated definitions are single lines of nested `let`, written to
evaluate. The proofs unfold them; if unfolding is the cost, state each
generated function's equation once as a lemma in readable form and work from
those.

## Log

- 2026-12-11: Minus: yes to the bridge, after [[float-ops-evaluate-at-binary64]]. That issue replaces the library's rounding function; the bridge's lemmas are stated against `RoundsTo`, `Finite::Below`, `Above` and `NearestEven`, which do not change, so nothing here moves except that the library side becomes computable for checking instances.
- 2026-12-23: Closed: merged into [[float-ops-agree-with-sse-model]]. The generated Sequent model it analyses is gone; its proof plan is now the first half of the bridge issue.
