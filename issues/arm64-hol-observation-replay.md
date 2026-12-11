---
title: Replay arm64-hol's hardware observations against the generated A64 model
status: open
labels: [native,arm64,testing]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-11
---

The generated A64 model (`vendor/sequent-isa/arm64isa.hthr`) kernel-checks
and has never been run against anything. The x86-64 model has agreed with
5,902 of Sequent's hardware observations; the A64 one with none, though
arm64-hol carries 13,168 (`tests/arm64NativeCases*Script.sml`, recorded with
`tests/native_a64.c` and `native_a64.S`). [[hol-generated-isa-models]] item
1 names this; it is its own piece of work and the one that decides whether
the A64 model can be leaned on at all.

## Scope

1. **Parse the cases.** `scripts/hol-import/parse_cases.py` reads x86-hol's
   case theories. arm64-hol's are a different record (general registers, SP,
   PC, NZCV, the vector registers, FPCR and FPSR, memory) in a table theory
   (`arm64NativeCaseTableScript.sml`). Read as data, as the x86 ones are.
2. **A harness.** `scripts/hol-import/heather/replay_harness.hthr` builds an
   x86 machine over a functional memory. The A64 one does the same for
   `SqArm64…` state and takes the feature record (`SqArm64Feat`) the model's
   step needs: which extensions the observed processor had.
3. **Run it** as `scripts/hol-import/run replay` does: chunks, resumable,
   per-case agreement, with the cases that get no answer counted apart.
4. **Sort the misses.** On x86 every miss so far was the evaluator (fuel or
   memory on wide numbers) and none a disagreement. A64's first run is
   where a translation mistake in a library entry only A64 uses would show.
5. **NEON and scalar float vectors from a host.** The float library is
   checked against x86 only (`scripts/float-conformance`). A64 differs where
   IEEE lets it: tininess before rounding, the default NaN's sign, which NaN
   propagates, FMA's invalid case, saturating float-to-integer conversion.
   `env_vectors.c` needs an A64 twin (intrinsics from `arm_neon.h`, FPCR and
   FPSR for mode and flags) so that the same `env_diff.py` compares an ARM
   machine with an x86 one row by row. This needs an ARM machine, or
   `qemu-aarch64` as a first approximation that is itself one of the
   environments under test ([[execution-environment-differences]]).

## Done when

- A count like the x86 one: of 13,168 observations, how many agree, how
  many differ, how many get no answer and why.
- The count is in `docs/surveys/sequent-hol-isa-survey.md` and
  `docs/how-heather-earns-trust.md` beside the x86 figures.

## What it assumes from elsewhere

- [[nat-wide-evaluation]] for the cases that will run out of fuel.
- arm64-hol's cases stay out of `lib/`: BSD 3-Clause data, used for sweeps.
