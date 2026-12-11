---
title: IEEE interchange encodings for binary16, binary32 and binary64
status: open
labels: [floating-point,mathematics]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-11
---

`lib/std/num/float` has no reading of an IEEE 754 interchange bit pattern.
`Float(F)` is a sign, a significand and an exponent with a canonicity proof,
or an infinity, or the one NaN. What turns `0x3F800000` into the binary32
value 1 today is Python in
`scripts/float-conformance/gen_probes.py`, which is the one thing every
hardware probe trusts beyond the processor. (P3109 codes have an encoding,
[[float-p3109-encoding]]; binary16, binary32 and binary64 do not.)

## Scope

- `Float::of_bits(F, w)` and `Float::to_bits`, generic in the format's
  fraction and exponent widths, for the three IEEE formats: sign bit, biased
  exponent, fraction; exponent zero is zero or a subnormal, all ones is an
  infinity or a NaN.
- The round trip: `of_bits(to_bits(x)) = x`, and `to_bits(of_bits(w)) = w`
  for every `w` that is not a NaN.
- Order: on nonnegative finite patterns, `of_bits` is strictly increasing in
  the pattern read as a number, and consecutive patterns are consecutive
  floats. This is the fact that makes rounding "by encoding" (find the
  largest pattern not above the value, look at the next) the same as
  rounding on the value grid, and it is what
  [[float-model-rounding-rounds-to]] needs first.
- The significand's parity is the pattern's low bit, across a binade
  boundary too.

## NaNs

`to_bits` of the library's NaN has to choose bits, and `of_bits` forgets
which NaN it read. Until [[float-nan-payloads]] decides otherwise: `to_bits`
gives the default quiet NaN of the target as a parameter (x86's has the sign
bit set, A64's does not), and theorems about bits say "is a NaN pattern"
for NaN results.

## Done when

- The probe generator emits `Float::of_bits(binary32(), 0x…)` and no longer
  decodes in Python; `hardware_tests.hthr` shrinks to operands and results
  as the processor printed them.
- The order and parity lemmas are in the library.
