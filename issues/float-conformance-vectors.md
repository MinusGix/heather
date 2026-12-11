---
title: Check the float specification against host binary32 results
status: open
labels: [mathematics,floating-point,testing]
area: mathematics
milestone: [math-float]
created: 2026-10-25
updated: 2026-12-11
---

The library's internal proofs check the executable rounding against
`RoundsTo`, but nothing checks `RoundsTo` and the special-value tables
against an independent IEEE implementation. A wrong tie rule, overflow
threshold or zero-sign clause that still satisfies uniqueness and
monotonicity would pass. The two specification bugs in Coq's primitive
floats were of exactly this kind (a typo in `leb`, inconsistent zero
classification; `docs/surveys/coq-hardware-floats-survey.md` §3, §5.4).

## The check

A small generator (a `scripts/` tool or a Rust bin, never a kernel change)
uses the host's binary32 unit (Rust `f32`, round to nearest even) to write a
probe file under `lib/_tests/std/num/float/`. The file holds theorems of the
form `Finite::add(a, b) = expected` proved by `refl`, with operands and
results written as `Finite(binary32())` values. The operands are chosen at
the edges:

- ties to even, and one ulp either side;
- the overflow threshold `Format::ovf` and the largest finite value;
- the subnormal boundary, gradual underflow, and the least subnormal;
- `x - x`, `fma` with exact-zero products, and `div` by signed zeros, for
  every IEEE §6.3 sign rule;
- NaN propagation and the invalid cases (`∞ - ∞`, `0·∞`, `0/0`).

The generated file is committed, so the suite does not run the generator;
regenerate it when the operations change. The expected values come from
hardware, so the probes are independent of the library's own reasoning.

## Why binary32

Binary32 evaluates by `refl` since [[kernel-wide-run-comparison]] and the
force-cache fixes. Rust's `f16` is not stable, and binary64 values are
larger. If binary64 evaluates within the rails, add a smaller binary64 set.

## Later customer

The native lane's SSE step forms, which must agree with the same vectors
(survey §4).

## Done when

The probe file covers every operation in `arith.hthr` at the edges above,
and the generator is documented beside it.

## Log

- 2026-12-10: 2026-12-10: x86-hol's floating-point corpus is hardware-recorded vectors of the kind this issue wants, MXCSR flags included; [[float-ops-agree-with-sse-model]] describes using it once the replay harness reads MXCSR.
- 2026-12-11: Built, wider than proposed (`scripts/float-conformance/`, README there). The vectors come from a C generator using SSE, FMA and F16C intrinsics rather than Rust's `f32`, so they cover all four rounding modes, binary64 and the binary16 conversions; a second source is x86-hol's recorded hardware runs (a different processor), from which `corpus_vectors.py` takes a vector per arithmetic instruction. Results, all by untrusted evaluation, with not one disagreement: all 452 corpus vectors with a binary32 result agree; of the corpus vectors swept again with binary64 included, 579 agree and 32 got no answer inside the rails; 12,912 host vectors at binary32 agree (the first third of the grid, swept whole); and of every 41st host vector across the whole grid, binary64 included, 1,341 agree and 208 got no answer. The kernel-checked sample is `lib/_tests/std/num/float/hardware_tests.hthr`: 344 `refl` theorems from host vectors only (the corpus is Sequent's BSD-licensed data and stays out of `lib/`), a few per operation, format and kind of outcome (invalid, NaN passed on, overflow, division by zero, zero, subnormal, other), about ten seconds to check; one-ulp and wrong-sign perturbations are refused. Limits: binary64 results are stated through `Format::round_dyadic_win` on the exact sum, product or fused result, which checks binary64 rounding in every mode for add, sub, mul, fma and widening, but not binary64 division, square root or special cases, because the operations do not evaluate there ([[nat-wide-evaluation]]); and the vectors without an answer are the ones whose operands lie hundreds of binary places apart. Exception flags are not compared. Left open for the binary64 operations themselves.
- 2026-12-11: Added `scripts/float-conformance/run env`: `env_vectors.c` prints results and MXCSR status flags for the grid plus MIN, MAX, integer conversions, compares and mixed NaN operands, and `env_diff.py` compares two environments. Intel Xeon against `qemu-x86_64` 8.2.2, 238,256 rows: with default MXCSR they differ only in which of two NaN operands is returned (480 rows) and in the denormal-operand flag (39,064); with DAZ and FTZ set, also in MIN/MAX of a denormal and the binary16 conversions (5,715). Follow-ups: [[execution-environment-differences]], [[float-nan-payloads]], [[float-exception-flags]]. The binary64 operations this issue is still open for are [[float-ops-evaluate-at-binary64]]; the probes' Python decoding of bit patterns goes away with [[float-ieee-interchange-encoding]].
- 2026-12-11: binary64 results now go through the operations themselves for add, sub, mul, fma and the conversions, special values and signed zeros included ([[float-ops-evaluate-at-binary64]] step 2): `gen_probes.py` lost the `round_dyadic_win` detour and the width cap, `hardware_tests.hthr` is regenerated (412 theorems, 166 at binary64), and a sweep of all 32,288 such vectors of the host grid agrees with the processor on every one, in about two minutes. Left out until division moves: binary64 `div` and `sqrt`.
- 2026-12-11: Division and square root at binary64 now go through `Float::div` and `Float::sqrt` like everything else ([[float-ops-evaluate-at-binary64]] step 3): `gen_probes.py` leaves no vector out, `hardware_tests.hthr` has 472 theorems covering every operation at every format, and the sweep's 15,840 division and square-root vectors (binary32 and binary64) all agree with the processor.
