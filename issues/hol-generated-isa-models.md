---
title: Generate the x86-64 and A64 ISA models from Sequent's HOL4 theories
status: open
labels: [native,x86,arm64,generator]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-16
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

Since then (2026-12-10) the generated modules and the typed dumps they
come from are checked in under `vendor/sequent-isa/`, BSD 3-Clause, and the
driver is split so that only an upstream bump needs HOL4
(`scripts/hol-import/README.md`).

This issue is the work between that and something Heather relies on.
[[isa-model-platform-assumption]] owns what the models are then used for.

## How the translation is to be trusted

The models are to be the platform assumption, so the trusted statement is
"the processor behaves as this Heather text says". The HOL origin is
provenance and evidence for that statement, and the evidence worth most is
evidence about the Heather text itself. In order of value for cost:

- **Hardware replay as kernel theorems** (item 1). It tests the Heather
  text against silicon directly and needs no HOL to re-check.
- **HOL `EVAL` vectors** (item 2). They test the hand-written library
  meanings, and any definition the hardware corpus does not reach, against
  HOL's kernel.
- **A cross-check through `cv`**, optional and untried. Sequent already
  compile the x86-64 model to HOL's `cv` form with an equivalence proved in
  HOL (`x86IsaCv`). That form uses about a dozen primitives over naturals
  and pairs, so a translator for it has a boundary an order of magnitude
  smaller than the library table. Its output is untyped and of no use to
  prove against; it would serve only as a second model to evaluate the
  typed one against.

Not pursued: proving the translator faithful, which would add Sequent's
assurance about their HOL text and not evidence about ours; and importing
HOL proofs (see Out of scope).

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
   mechanically: in the `dump` tier, have HOL evaluate each library
   constant on sample inputs (`EVAL`; width edges, and NaNs, zeros and
   subnormals for the float predicates), write the instances into the dump,
   and have `translate` state them as `refl` theorems in a checked-in
   module. Do the same per translated definition, which covers the decoder
   paths no hardware observation exercises. Record beside each entry what
   it does where HOL leaves the function partial. The three float overrides
   need both this and the floating-point corpus before they are believed.
3. **Shape of the output.** One module per HOL theory; a naming scheme
   that does not need the `Sq` prefix everywhere; output through
   `scripts/fmt`; no lint warnings (656 for x86-64 after the 2026-12-16
   bump, and one line per definition, so a diff after an upstream bump is
   unreadable; `run drift` reads the dumps instead). The header naming the
   upstream commits and carrying the notices is done.
4. **Relate it to `lib/std/arch/x86_64/`.** For the instructions both
   models have, prove that Heather's `Execute` step is one the generated
   `step` allows, reading the generated model's undefined-flag oracle
   against Heather's `DefinedFlags` mask. After that a new Heather rule can
   be justified against the generated model, and
   [[x86-flags-vendor-defined]] can read the vendor-defined flags
   off it.
5. **Upstream drift.** Bumping is `run dump`, `drift`, `translate`,
   `check`, `replay` after editing the pins. `run drift` (2026-12-16)
   reports, per theory, the datatypes, constructors and fields that came
   and went and the definitions added, removed, changed, or only retyped;
   `translate` fails when a definition is left out that `hints.json` does
   not list. Both upstreams change many times a day. Still by hand, and
   found only by something failing: the theory lists in `run` (from the
   ISA theory's `Ancestors`), and the whole replay side. `parse_cases.py`
   reads the case theories by regular expression and
   `replay_harness.hthr` is written after upstream's harness, so a change
   of machine state, case shape or agreement predicate upstream needs both
   edited. The export already gives typed terms for the ISA theories; the
   case theories and `x86TestHarness` could come the same way, which would
   leave only the functional-state instance written by hand.
6. **Keep the checked-in modules honest in the suite.** Nothing runs
   `run translate --check` (seconds of Python, too slow for the
   pre-checks of every `scripts/test`) or `run check` (tens of seconds for
   the two modules with a cold cache) automatically. Decide the lane; a
   `--pr` step that runs when the diff touches `scripts/hol-import/` or
   `vendor/sequent-isa/` would cover both. It has to run on changes under
   `lib/` too: the modules import `logic`, `bitvec`, `list` and the rest,
   and a renamed or retyped library function breaks them with nothing to
   say so until the next bump.

## Decided (Minus, 2026-12-10)

- **Generated modules are checked in**, with the dumps, so ordinary work
  never builds HOL4 or runs the translator, and the repository can point
  at where each definition came from.
- **The generated model is what the compiler is proved against** and what
  tables are generated from ([[isa-model-platform-assumption]]).

Still open: whether the hardware corpus is checked in too. It is 10.9 MB
as JSON for x86-64 (1.9 MB under `xz`) and is fetched from x86-hol at the
dump's commit today, which needs only git. Checking it in removes the last
network dependency of the replay and survives the upstream going away.

## Found along the way

Heather-side limits the spike worked around, each worth its own issue if it
recurs: the evaluator's step budget is fixed per `heather eval` run;
`heather eval` cannot print a numeral past 64 bits; the termination-measure
search does not try `c - i` for a literal `c`; wide division is slow in
both evaluators ([[nat-wide-evaluation]]).

## Out of scope

Importing HOL4 theorems. Sequent's proofs about their definitions (IEEE
kernels against `binary_ieee`, A64 against Arm's ASL) stay HOL theorems
(survey §4.4). HOL is classical with a choice operator, so definitions
imported faithfully would not compute, and the computable versions and
their replay would be needed anyway.

## Log

- 2026-12-10: 2026-12-10: checked in. `vendor/sequent-isa/` holds the typed dumps (xz) and both generated modules under BSD 3-Clause, with `THIRD-PARTY-NOTICES.md` at the root. The driver is three tiers: `dump` (HOL4), `translate [--check]` (Python), `check`/`replay` (Heather). Verified: the export reproduces the earlier dumps byte for byte; `translate --check` passes on repeated runs; both checked-in modules kernel-check from scratch (15 s and 7 s); a forty-case replay slice through the new driver agrees. The body gained the trust plan and Minus's two decisions.
- 2026-12-11: Scope item 1, in part. The replay harness carries MXCSR, the upper YMM halves and the FS and GS bases, and `run replay` takes all four kinds of x86-hol observation under the agreement x86-hol defines for each (`CORPUS`, `LIMITS`). Against the checked-in model: `exec` 5,139 of 5,143 agree (the same four `idivq` cases exhaust the evaluator), `avx` 180 of 180, `fp` 387 of 516 and `avx_fp` 196 of 441, with no disagreement anywhere. The 374 floating-point cases without an answer ran out of memory or budget: the instructions that round a binary64 result and some that round several binary32 lanes ([[nat-wide-evaluation]]). The three float overrides are exercised by every comparison, minimum, maximum and NaN case, all of which ran. One translation change made binary32 arithmetic replayable at all: `DIV` and `MOD` by a syntactic power of two are written as the shifts `h_div_pow2` and `h_mod_pow2`, proved equal to `Nat::div` and `Nat::mod` in the prelude; both models were regenerated from the unchanged dumps. Still open under item 1: binary64 arithmetic, the decode corpus, the A64 harness, and stating cases as kernel theorems. What the model does not cover at all is in [[generated-isa-model-coverage-gaps]].
- 2026-12-11: Scope items now have their own issues. Item 1's A64 half is [[arm64-hol-observation-replay]]. Item 4 starts with one instruction in [[x86-execute-rule-against-generated-step]], which also fixes the direction: the theorem that moves trust is that every generated step is one `Execute` allows, the converse of this item's wording. Item 2 (auditing the translation against HOL by `EVAL` instances) is put behind [[generated-isa-unreached-definitions]]: evidence about the translated artifact (the replay, [[float-model-rounding-rounds-to]], the `Execute` lemmas) holds whatever the translation did, so agreement with HOL is worth buying only where none of those reach, and the first job is to list where that is. What to check in the kernel, and in what order, is [[execution-environment-differences]]: the replay cannot see a model that defines too much, or an environment that is not the recorded processor.
- 2026-12-16: Upstream bump: x86-hol `4f90811` to `3bbead5` (64 commits in six days: x87, binary80, MMX, FXSAVE/FXRSTOR) and arm64-hol `cf4f74c` to `e712d79` (27 commits: scalar floating point, FPCR/FPSR). Translated: 550 of 551 x86-64 definitions and 267 of 267 A64 ones, both modules kernel-check, `translate --check` matches. `run drift` (new) reads the bump: of the definitions the old x86 model had, 9 changed in body and 46 only in type; the state gained a fifth storage parameter and an `x87` field, the processor record went from 5 fields to 19, the instruction type from 137 constructors to 191; A64 gained 2 definitions in `arm64Isa` and changed 5. The hardware replay on the new model, whole (`vendor/sequent-isa/replay.tsv`, new): 6,334 of 6,781 observations agree, none disagrees, 399 give no result and 48 are left out. By kind: scalar and SSE integer 5,139 of 5,143 (the four `idiv`), SSE float 434 of 516, AVX/FMA/F16C float 258 of 441, AVX integer 180 of 180, x87 102 of 227, MMX 181 of 185, the x87 transcendental and save-image slice 40 of 89 with 48 left out because they run under a record of one processor's results that `parse_cases.py` does not carry. Every case without a result is the evaluator: its step budget, or the 8 GiB rail on binary64 and binary80 rounding ([[nat-wide-evaluation]]), so most x87 arithmetic (65 of 79 cases) and most binary64 FMA (102 of 130) have no evidence on this side. What the bump broke, each now guarded: (1) the translator dropped `execute_with`, `step` and `run` without failing, for want of two library entries (`REPLICATE`, `BIT`); `translate` now fails on anything left out that `hints.json` does not list under `left_out`. (2) The replay harness spelled the state type out and stopped checking; it now builds the processor records from `sq_default_cpu` and carries the x87 state. (3) `parse_cases.py`, regular expressions over SML, broke three ways (a `0w` literal, `bytes_of_num`, record literals for processor profiles). (4) Three evaluations in parallel near the memory rail were killed by the kernel and counted as no answer; `run replay` now shares the free memory in a first pass and reruns what stopped there one at a time. (5) One case that exhausts the evaluator hid its file-mate; cases of a file without a result now get a file each, and the comparison counts cases. The float counts rose against the last replay (387 to 434, 196 to 258); (4) and (5) are the likely reason, since the cases still without a result stop where they did, but the two runs were not compared case by case and used different builds of the evaluator. Cost by shape: the x86 module takes about twice as long to check cold as before, and a whole replay is hours on four cores where it was tens of minutes, nearly all of it float cases that end at a rail. Found on the way: [[import-over-warm-declaration-store-elaborates-slowly]]. Still open: the 48 profile cases, the decode and encoding corpora, A64 ([[arm64-hol-observation-replay]], which got a first smoke), and no lane runs any of this (item 6).
