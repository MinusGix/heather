---
title: An ARM model that the checker accepts, compared with real processors
status: open
labels: [native, arm64, testing, lost-in-cutover]
area: heather-in-heather
milestone: [none]
created: 2026-12-11
updated: 2026-12-24
---

Heather should also compile for ARM one day (Minus, 2026-12-10: "in view, not immediate"). For that
it needs a model of the processor that has been compared with real ones.

`vendor/sequent-isa/arm64isa.hthr` is one: Sequent's HOL4 model of 64-bit ARM, 203 definitions,
translated by `scripts/hol-import`. The previous kernel accepted all of them. Today the file doesn't
load, because it is in the old syntax and imports a module that is gone:

```
error: cannot import logic (/home/user/heather/lib/logic.hthr): there is no such file
```

It was also never compared with a processor. Sequent recorded steps of real processors for that:
13,336 by 2026-12-23, of which 2,064 are integers, branches, loads and stores.

[The ARM design](../docs/native/arm-design.md) compares the sources. It proposes to write the model
anew in Heather after Sequent's, integers first, instead of repairing the translation. It waits for
Minus (questions 270 and 271).

The random cases for step 2 are ready: `scripts/arm64/cases.py` runs single instructions in QEMU and
compares everything they change ([how, and what it found](../docs/native/arm-design.md#the-random-cases)).
They wait for a model, and for an ARM processor (question 272).

## What should happen

1. **A model that loads.** Change the translator to write today's syntax, and use the types that
   `lib/x86` uses. Or look for a better source first: the x86 model was replaced by a port of
   Rattle's.
2. **A comparison with the recorded cases**, as `scripts/rattle-import/replay.py` does it for x86:
   how many agree, how many differ, how many get no answer and why.
3. **Floating point on a real ARM machine.** ARM differs from x86 where the standard allows it: when
   a result counts as too small, the sign of the default NaN, which NaN is passed on,
   `0 · ∞ + NaN`, and conversions to integers that saturate. `scripts/float-conformance` compares
   x86 environments and needs an ARM version.

## Done when

`docs/surveys/sequent-hol-isa-survey.md` has a count for ARM like the one for x86 in
`docs/native/rattle-x86-port.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/arm64-hol-observation-replay.md`.

## From merged issues

- [[hol-generated-isa-models]]: The translation stands on a table that says what each HOL library constant means in Heather, and that table was never checked by itself. HOL can evaluate each constant on sample values, and the results can be stated as theorems. Decided by Minus (2026-12-10): generated modules and the dumps they come from are checked in, so ordinary work never needs HOL4. HOL proofs are not imported.
- [[hol-import-further-models]]: Other sources: HOL4's examples/l3-machine-code has models of RISC-V, ARMv7, ARMv8, Cortex-M0 and MIPS, which CakeML is proved against. They are written in another style and are much larger, so run the translator with --report on one of them before planning. Each source needs its own licence check and its own evidence. Minus (2026-12-10) may want further models.
