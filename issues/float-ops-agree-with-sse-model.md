---
title: Prove that the library's float operations are the processor's
status: open
labels: [mathematics,floating-point,x86,native]
area: mathematics
milestone: [math-float]
created: 2026-12-10
updated: 2026-12-23
---

"This compiled code computes the correctly rounded result" needs one chain from the real
numbers down to the instruction. Both ends exist and nothing joins them:

- `lib/std/float` says what a rounded sum is (`RoundsTo`), over any format.
- `lib/x86/Arith` has the floating point of the processor model: `Ieee::unpack`, `round`,
  `add`, `mul`, `div`, `sqrt` and `mulAdd` on bit patterns, with NaN rules, MXCSR and
  flags (`Ieee.hthr`), and the instructions over them (`FloatArith.hthr`,
  `FloatLane.hthr`, `Convert.hthr`). It agrees with recorded runs of real processors
  (`docs/native/rattle-x86-port.md`, the table under "floating-point arithmetic").

No file in either folder imports the other. Without the link, no theorem about a float
program in Heather says anything about its machine code. It is evidence for our
definitions too: the model was checked against chips and written by others.

## The theorem

For finite operands, with DAZ and FTZ clear:

```
Ieee::binary(t, c, add(c.mode), bits(a), bits(b)).value = bits(float_add(F, a, b, mode_of(c.mode)))
```

and the same for the other operations. `bits` is [[float-ieee-interchange-encoding]], and
`t` and `F` are the same format in the two libraries.

## The steps

1. **A pattern's magnitude is the float's value.** The model counts in units of the
   smallest subnormal, which is also the library's grid.
2. **The model's `round` meets `RoundsTo`.** `Ieee::round(t, c, negative, a, b)` rounds the
   magnitude `a / b` and attaches the sign. It finds the shift from
   `Nat::log2(a / b) - fraction`, then `roundDiv` compares twice the remainder with the
   divisor. So nearest-even is a comparison with half a unit, the directed modes are one
   sign test (`away`), and overflow is a test against the pattern of infinity. "Toward
   positive" on a negative value is "toward zero" on its magnitude. State it once over the
   width of the fraction, so that binary64 needs no evaluation.
3. **Uniqueness.** With `fadd_correct` ([[floating-point-formalization]]) both results
   satisfy `RoundsTo` at the same number, and `rounds_unique` says they are the same float.
   Two equal floats that aren't zero have the same bits.
4. **Exact zero sums** are a finite check over signs and modes: the model's rule against
   `sum_zero_neg`.

Start with addition at binary64, to nearest. Multiplication, division, square root, fused
multiply-add and the conversions differ only in `a / b`. The model's square root is a ratio
that no rounding can tell from the root (`Ieee::sqrt`), so it needs that fact as a lemma.

Not here: infinities and NaN operands are a small case split afterwards; NaN results agree
only as "is a NaN" ([[float-nan-payloads]]); flags are [[float-exception-flags]].

Minus (2026-12-10): agreed on the value, not urgent.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-ops-agree-with-sse-model.md`.

## From merged issues

- [[float-model-rounding-rounds-to]]: A proof covers what evaluation cannot: with the earlier model, 268 of 344 recorded binary64 rounding cases got no answer from the evaluator. Overflow: the constant to compare with is the largest finite value plus half a unit in its last place, the library's `ovf`. If unfolding the model's definitions is what costs, state each one's equation once as a readable lemma and work from those.
