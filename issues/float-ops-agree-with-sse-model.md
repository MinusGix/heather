---
title: Check and prove the float library against the generated SSE operations
status: open
labels: [mathematics,floating-point,x86,native]
area: mathematics
milestone: [math-float]
created: 2026-12-10
updated: 2026-12-10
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
