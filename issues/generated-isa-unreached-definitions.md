---
title: Report what of the generated x86-64 model no observation reaches
status: open
labels: [native,x86,generator,testing]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-16
---

The hardware replay says the generated x86-64 model agrees with a processor
on 6,334 cases (`vendor/sequent-isa/replay.tsv`; 5,902 when this was filed). It does not say how much of the model those cases run. A
definition no case reaches has been checked by the kernel for type and by
nothing for meaning: not by hardware, and not against HOL, since the
translation is trusted there ([[hol-generated-isa-models]] item 2).

## Why this and not the full audit

Item 2 of [[hol-generated-isa-models]] proposes having HOL evaluate every
library constant and every translated definition on sample inputs and
restating the instances as `refl` theorems. That buys agreement with
Sequent's HOL text. The things Heather leans on are about the translated
artifact directly: the replay against processors, the float bridge
([[float-model-rounding-rounds-to]]), Heather's own rules proved against the
generated step ([[x86-execute-rule-against-generated-step]]). Each of those
holds or fails whatever the translation did. Agreement with HOL adds to them
only where HOL has more than tests behind it (its float kernels are proved
against HOL's real-number IEEE theory, which the bridge replaces) and where
nothing else reaches. So the useful first question is the cheap one: where
does nothing else reach?

## Scope

1. **Instruction coverage.** For every case in the corpora (four when this
   was filed, seven since the 2026-12-16 bump), evaluate
   `sq_decode` on its bytes and record the constructor of `SqX86Instr` and
   the operand shapes. Report the constructors no case decodes to, and the
   ones only one or two do.
2. **Definition coverage.** Which `sq_…` functions the replay's evaluations
   enter. `HEATHER_READ_PROFILE=1` lists the definitions a kernel read
   references and may be most of the tool; the report is the generated
   module's definitions minus the union over a replay.
3. **Library-entry coverage.** The same for the hand-written table
   (`scripts/hol-import/hol2hthr.py`) and `hol_prelude.hthr`: which entries
   no reached definition uses.
4. **Act on the list**, in this order: more processor cases for the
   unreached instructions (Sequent's capture harness takes new cases, and
   [[execution-environment-differences]] wants its own); a note in
   [[generated-isa-model-coverage-gaps]] for anything unreachable by
   observation (fault paths that need page protection, system state); HOL
   `EVAL` instances only for what is left.

## Kept from the full audit

- A prelude helper is stated and proved equal to the direct spelling it
  replaces, as `h_div_pow2_eq` and `h_mod_pow2_eq` are. That is a rule for
  new helpers and costs a few lines each.
- A table beside the library entries of what each does where HOL leaves the
  function unspecified (`DIV` by zero, `EL` past the end, word operations at
  width zero). It matters the day a Heather proof uses such a value: the
  theorem would be about Heather's choice, not Sequent's model.

## Done when

The three reports exist as a tier of `scripts/hol-import/run` and their
first output is summarised here.

## Log

- 2026-12-16: Item 1's first output, after the bump to x86-hol `3bbead5` (191 constructors of `SqX86Instr`, 6,781 observations in seven corpora). Method: a `tag` function with one arm per constructor, generated from the `SqX86Instr` line of the module, and a linear sweep of each case's code bytes with `sq_decode` by `heather eval` (files of 150 cases; under a minute for everything, since decoding is cheap where executing is not), joined with the replay's verdict per case. Result: 173 constructors are decoded to by at least one case that agrees with the processor. 8 are decoded to only by cases the evaluator does not finish, so nothing has checked them: `SqX87ArithInt`, `SqX87CompareMem`, `SqX87CompareInt`, `SqX87Round`, `SqX87Scale`, `SqX87StoreBCD`, `SqCvtSI2SD`, `SqVFpDot`. `SqX87SaveEnv` is reached only by the 12 cases left out for their processor profile. 9 are decoded to by no execution observation at all: `SqPauseRexB`, `SqX87Store80`, `SqX87StoreStack`, `SqX87Exchange`, `SqX87Free`, `SqX87StoreCW`, `SqX87StoreSW`, `SqMmxStore`, `SqMmxLoadQ` (x86-hol's decode and encoding corpora, which have no harness here, may reach them). So 18 of 191 have no evidence on the Heather side, all but two of them (`SqCvtSI2SD`, `SqVFpDot`) from the last week's work upstream (x87, MMX, `PAUSE`). Thin rather than absent: 39 more constructors rest on one or two agreeing cases (`SqLahf`, `SqSahf`, `SqCallInd`, most of the AVX2 permutes and 128-bit lane moves, `SqVzeroupper`, `SqVzeroall`, the MMX register moves), and for 13 fewer than half of the cases that decode to them give a result (`SqX87Arith` 13 of 65, `SqVFmaPacked` 38 of 144, `SqFxRestore` 4 of 24). Two cases the decoder rejects are meant to be rejected (`lock add` to a register, `vaesimc` with a reserved field set). The other direction, same day: the 17 constructors Heather's compilers emit today ([[isa-model-platform-assumption]] log) have between 6 (`SqCall`) and 261 (`SqBinopC`) observations each, and every one of those agrees. The sweep was a scratch script; as a tier of `run` it is about forty lines beside `gen_replay.py`, and the constructor list wants to come from the dump rather than from the module's text. Items 2 and 3 (definitions and library entries reached) are not started; `heather eval` has no profile of the definitions it enters.
