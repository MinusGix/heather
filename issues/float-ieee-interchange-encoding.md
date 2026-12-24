---
title: Read and write the bits of binary16, binary32 and binary64
status: open
labels: [floating-point,mathematics]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-23
---

The float library can't read or write the bits of a binary32 or binary64 number.
`Float(F)` is a sign, a magnitude and an exponent, or an infinity, or the one NaN. So a
program that loads four bytes and adds them as a float can't be specified, and the check
against a processor decodes patterns in Python (`scripts/float-conformance/gen_probes.py`).
P3109 formats do have codes, with proved round trips (`p3109_encode_decode` and
`p3109_decode_encode` in `lib/std/float/p3109/codes.hthr`). The x86 model has its own
decoder, `Ieee::unpack` (`lib/x86/Arith/Ieee.hthr`), with no link to the library.

## Scope

- `of_bits(F, w)` and `to_bits`, generic in the widths of the fraction and the exponent, for
  binary16, bfloat16, binary32 and binary64: exponent zero is zero or a subnormal, all ones
  is an infinity or a NaN.
- The round trips: `of_bits(to_bits(x)) = x`, and `to_bits(of_bits(w)) = w` for every `w`
  that is not a NaN.
- Order: on patterns that aren't negative or NaN, `of_bits` is strictly increasing in the
  pattern read as a number, and consecutive patterns are consecutive floats. The low bit of
  the pattern says whether the magnitude is even, also where the exponent changes.
- That `Ieee::unpack` with DAZ clear gives the same value. This is the first step of
  [[float-ops-agree-with-sse-model]].

## NaN

`to_bits` of the one NaN has to choose bits, and `of_bits` forgets which NaN it read. Until
[[float-nan-payloads]] says otherwise, the default NaN of the target is a parameter (x86's
has the sign bit set, A64's doesn't), and theorems about bits say "is a NaN pattern".

Done when the round trips and the order are proved for all four formats, and
[[float-conformance-vectors]] states its operands and results as the processor printed them.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-ieee-interchange-encoding.md`.
