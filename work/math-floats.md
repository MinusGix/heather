---
title: Connect Heather’s floating-point proofs to x86 results
reviewed: 2026-12-17
milestone: [math-float, float-bits]
---
## Done when
For a floating-point addition, you can start from the bits in two registers and prove which bits the CPU model puts back, even for a halfway rounding case or a tiny result.

## Evidence
Heather has a rounding theory. On an Intel Xeon, all 80,416 results that `scripts/float-conformance` compares (`+`, `-`, `*`, `/`, square root, fused multiply-add and conversions) agreed with the library. That still leaves untested inputs.

## Remaining
Start by adding two finite numbers. Prove how reading the bits, rounding the answer and writing the bits back fit together. Say which CPU settings matter and what happens to exceptional results.

## Resume
Trace one binary32 add from a bit pattern through the SSE model and back. Check subnormal inputs, signed zero and overflow. State MXCSR assumptions, NaN payload and flag coverage explicitly.

## Handoff
See [[float-ops-agree-with-sse-model]], [[float-conformance-vectors]] and [[float-ieee-interchange-encoding]]. Keep `scripts/float-conformance/run` as an independent check against hardware.
