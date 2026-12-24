---
title: Connect Heather’s floating-point proofs to x86 results
reviewed: 2026-12-23
milestone: [math-float, float-bits]
---
## Done when
For a floating-point addition, you can start from the bits in two registers and prove which bits the CPU model puts back, even for a halfway rounding case or a tiny result.

## Evidence
The rounding theory is in `lib/std/float`: rounding, error bounds, the operations and the elementary functions. The processor model has its own floating-point arithmetic on bit patterns (`lib/x86/Arith`), which agrees with recorded runs of real processors. Nothing connects the two. The proofs that did this for a few operations used the old model. On an Intel Xeon, all 80,416 results that `scripts/float-conformance` compares agreed with the library.

## Remaining
Reading and writing the bits of a float for the library's formats. Then a proof that the model's addition rounds as the library says. Say which CPU settings matter and what happens to exceptional results.

## Resume
Start with the bits, which need no processor: `encode` and `decode` for binary32, and a proof that one undoes the other on numbers. Include subnormal inputs, both zeros, infinities and what happens to a NaN. `lib/std/float/p3109/codes.hthr` does this for another family of formats. Then compare with the addition in `lib/x86/Arith/Ieee.hthr`.

## Handoff
See [[float-ieee-interchange-encoding]], [[float-ops-agree-with-sse-model]] and [[float-conformance-vectors]]. `scripts/float-conformance/run` compares with real hardware. Keep it as an independent check.
