---
title: Check and prove the float library against the generated SSE operations
status: open
labels: [mathematics,floating-point,x86,native]
area: mathematics
milestone: [math-float]
created: 2026-12-10
updated: 2026-12-16
---

Heather's floating point is proved against the reals
([[floating-point-formalization]]). The generated x86-64 model
(`vendor/sequent-isa/x86isa.hthr`) contains Sequent's binary16, binary32
and binary64 kernels, which they prove in HOL against HOL's real-valued
IEEE theory and test on processors. Two things follow, of very different
size.

## The cheap part: hardware vectors

[[float-conformance-vectors]] owns checking the float specification against
an independent IEEE implementation, and proposes generating vectors from
the host's `f32`. x86-hol's floating-point corpus (1,137 cases with the
AVX, FMA and F16C ones, MXCSR flags included) is the same kind of evidence
recorded from processors. It becomes usable once the replay harness reads
MXCSR ([[hol-generated-isa-models]] item 1), and the same run is what the
three hand-written float predicates of the translation need before they
are believed.

Why it is worth more than it looks: the specification bugs found in Coq's
primitive floats (a typo in `leb`, zero classification) satisfied every
internal law. Only an outside implementation catches that kind.

## The larger part: the bridge theorem

For each scalar operation, prove that Heather's operation on
`Finite(binary32())` and `Finite(binary64())` values, with the special
values, agrees with the generated model's `ADDSS`/`ADDSD` family on the
encoded bits, under each rounding mode MXCSR selects. Then "this compiled
code computes the correctly rounded real result" is one chain from the
reals to the instruction, which the error-free-transformation and
summation proofs, and later the GPU and ML areas, can use.

Minus (2026-12-10): agreed on the value, not urgent.

## Open

- Which operation first. Addition in binary64, round to nearest even, is
  the smallest honest instance.
- Exception flags: the model computes them; the library's operations may
  not all state them.

## Log

- 2026-12-11: The cheap part is done in both directions. Model against processor: the replay harness reads MXCSR, the upper YMM halves and FS/GS, and of x86-hol's 957 floating-point observations 583 run on the generated model and all 583 agree (`fp` 387 of 516, `avx_fp` 196 of 441); the rest give no answer, being the instructions that round a binary64 result and some multi-lane binary32 ones ([[nat-wide-evaluation]]). The three hand-written float predicates are exercised by every comparison, minimum, maximum and NaN case, all of which ran. Library against processor: [[float-conformance-vectors]]. What neither gives is the bridge theorem, and binary64 arithmetic of the model has no evidence here beyond Sequent's own.
- 2026-12-11: The bridge is split into pieces that can be picked up one at a time: reading bit patterns as library values ([[float-ieee-interchange-encoding]]); the model's rounding meets `RoundsTo`, generically in the fraction width, with `ADDSS` on finite operands as the first instruction ([[float-model-rounding-rounds-to]]); and the three things the first theorem leaves out, each with a decision proposed: NaN choice ([[float-nan-payloads]]), status flags ([[float-exception-flags]]), MXCSR modes ([[x86-mxcsr-entry-assumption]]). [[float-ops-evaluate-at-binary64]] is independent of the bridge and makes the library side computable at binary64.
- 2026-12-16: The 2026-12-16 bump of the generated models ([[hol-generated-isa-models]]) adds a fourth format to the x86 module, `binary80` with its own rounding theory (`binaryFloatRound`), for x87, and gives the A64 module its own copy of the binary64 kernel (arm64-hol took the theories from x86-hol; the definitions the two dumps share are identical term for term today). So the expensive part of this issue would be proved twice unless the generator emits one module per HOL theory. The cheap part is unaffected: `scripts/float-conformance/corpus_vectors.py` reads the reworked `cases.json` as before (707 vectors from 332 observations, the same 452 with a binary32 result). On the model side the float replay now stands at 434 of 516 SSE and 258 of 441 AVX/FMA/F16C observations agreeing and none disagreeing; binary64 rounding still ends at the memory rail, and binary80 does the same, so x87 arithmetic has almost no evidence here (`vendor/sequent-isa/replay.tsv`).
