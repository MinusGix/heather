---
title: Check the float library against a processor's results
status: open
labels: [mathematics, floating-point, testing, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-10-25
updated: 2026-12-23
---

A proof that float addition meets our definition of rounding doesn't show that the
definition is IEEE's. A wrong rule for ties, for the overflow limit or for the sign of zero
could satisfy every law that the library proves. The two mistakes found in Coq's primitive
floats were of that kind (`docs/surveys/coq-hardware-floats-survey.md` §3 and §5.4). Only a
comparison with a processor finds them.

The previous library had that comparison, and today's doesn't. `scripts/float-conformance`
still generates inputs at the edges, runs them on the host and writes theorems, but its
last step can't work: it calls `heather eval` and `--limits`, which are gone, and writes
`lib/_tests/std/num/float/hardware_tests.hthr`, a folder that no longer exists.

What it covered before the change:

- 472 theorems, checked with the library: ties, the overflow limit, the subnormal
  boundary, `x - x`, `fma` with exact zero products, division by signed zeros, NaN and the
  invalid cases, for binary32 and binary64;
- larger runs by evaluation, with no difference found: 12,912 vectors at binary32, 32,288
  at binary64 and the conversions, 15,840 for division and square root, and 452 that
  x86-hol had recorded on another processor;
- apart from the library, 238,256 rows on an Intel Xeon and under QEMU (`run env`), which
  differ only in which of two NaNs comes back and in the denormal flag. This part needs no
  Heather and should still run.

## What to do

- Write the probe file in today's syntax and names (`float_add`, `Finite`, binary32 and
  binary64 formats), with `Refl()` as the proof, in a place that the tests check. A closed
  binary64 addition, product, quotient and root each check in under two seconds.
- For the large runs, compile the library's operations with the new native compiler when it can
  (`docs/native/compiler-design.md`). Until then, many small files with a `Refl()` proof each
  do the same more slowly.

Old file: `git show legacy-final-2026-12:lib/_tests/std/num/float/hardware_tests.hthr`.
Bit patterns are decoded in Python today; [[float-ieee-interchange-encoding]] would replace
that. The x86 model has its own float arithmetic and its own comparison with processors
([[float-ops-agree-with-sse-model]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/float-conformance-vectors.md`.
