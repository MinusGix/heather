---
title: Report what of the generated x86-64 model no observation reaches
status: open
labels: [native,x86,generator,testing]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-11
---

The hardware replay says the generated x86-64 model agrees with a processor
on 5,902 cases. It does not say how much of the model those cases run. A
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

1. **Instruction coverage.** For every case in the four corpora, evaluate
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
