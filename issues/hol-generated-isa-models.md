---
title: Generate the x86-64 and A64 ISA models from Sequent's HOL4 theories
status: open
labels: [native,x86,arm64,generator]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-10
---

Minus wants Heather's machine modelling to grow by a large step with less
risk of getting instructions wrong, using Sequent's HOL4 models
([x86-hol](https://github.com/SequentAI/x86-hol),
[arm64-hol](https://github.com/SequentAI/arm64-hol)) as a trusted source of
data through a "generate from script" method
(`docs/surveys/sequent-hol-isa-survey.md` §9). A spike on 2026-12-10 built
that script as a prototype, `scripts/hol-import/` (survey §10):

- A typed export from HOL4 and a translator produce the whole x86-64 model
  (445 of 446 definitions: decoder, executor, SSE/AVX, AES, the IEEE
  kernels) and the whole A64 model (203 of 203) as Heather modules. The
  kernel accepts them in seconds.
- The generated x86-64 model, evaluated on Sequent's 5,143 hardware
  observations, agrees on 5,139 and disagrees on none; four `idiv` cases
  exhaust the evaluator. Two cases also check as `refl` theorems in the
  kernel.
- The hand-written, trusted part is the table of HOL library meanings
  (`LIB` in `hol2hthr.py`, `heather/hol_prelude.hthr`), three float
  predicates rewritten off the reals and two termination hints
  (`hints.json`).

This issue is the work between that prototype and something Heather relies
on.

## Scope

1. **Replay everything, in the kernel.** Extend the harness to MXCSR, the
   upper YMM halves and FS/GS so the floating-point, AVX, FMA, F16C and
   gather corpora (1,137 cases) run; add x86-hol's decode corpus; write the
   A64 harness and run arm64-hol's 13,168 observations. Emit the cases as
   `refl` theorems over the functional-state harness, measure the kernel
   cost per case, and decide which slice belongs in the suite and which is
   an on-demand sweep. [[x86-hol-observation-replay]] keeps the
   replay against Heather's *own* model.
2. **Audit the hand-written boundary.** Each library entry is a claim that
   a Heather expression means what a HOL constant means. Check the table
   mechanically: have HOL evaluate each library constant on sample inputs
   (`EVAL`), export the values, and state them as Heather theorems. Record
   beside each entry what it does where HOL leaves the function partial.
   The three float overrides need the floating-point corpus before they
   are believed.
3. **Shape of the output.** One module per HOL theory; a naming scheme
   that does not need the `Sq` prefix everywhere; output through
   `scripts/fmt`; no lint warnings; a header in every generated file naming
   the upstream commit and carrying Sequent's BSD 3-Clause notice; stable
   output, so regenerating after an upstream bump gives a readable diff.
4. **Relate it to `lib/std/arch/x86_64/`.** For the instructions both
   models have, prove that Heather's `Execute` step is one the generated
   `step` allows, reading the generated model's undefined-flag oracle
   against Heather's `DefinedFlags` mask. After that a new Heather rule can
   be justified against the generated model, and
   [[x86-flags-vendor-defined]] can read the vendor-defined flags
   off it.
5. **Upstream drift.** A command that bumps the pinned commits, regenerates,
   and reports which definitions changed and whether the replay still
   agrees. Both upstreams change many times a day.

## Decisions for Minus

- **Where generated modules live.** Generated on demand (needs the HOL4
  toolchain, about a quarter of an hour once, or a published copy of the
  typed dump), or checked in (then the repository carries BSD 3-Clause
  files and needs the notices file of survey §6).
- **What the generated model is for.** A reference that Heather's own
  rules are proved against (item 4), or the ISA itself for new territory
  such as SSE/AVX and A64, where Heather has no rules to keep.

## Found along the way

Heather-side limits the spike worked around, each worth its own issue if it
recurs: the evaluator's step budget is fixed per `heather eval` run;
`heather eval` cannot print a numeral past 64 bits; the termination-measure
search does not try `c - i` for a literal `c`; wide division is slow in
both evaluators ([[nat-wide-evaluation]]).

## Out of scope

Importing HOL4 theorems. Sequent's proofs about their definitions (IEEE
kernels against `binary_ieee`, A64 against Arm's ASL) stay HOL theorems
(survey §4.4).
