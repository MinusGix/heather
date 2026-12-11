---
title: State the backend contract over a target record before a second backend exists
status: open
labels: [native,compiler,x86,arm64,design]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-10
---

The generated A64 model has the same shape as the x86-64 one: a decode and
a step over an abstract storage record, with faults as results. Heather
has one backend today. If the contract between the compiler's last
intermediate form and the machine is stated over a *target* (a record
holding the ISA's step, its encoder, its registers and calling convention,
and the proofs relating them), then A64 is a second instance and the
compiler's correctness theorem is proved once over the record. Designing
that with one backend is far cheaper than extracting it from two.
CakeML's backend is organised this way.

## Scope

1. Write down what the x86-64 backend's correctness proof actually uses
   from the machine: which facts about steps, encodings, registers, the
   stack and calls.
2. State those as the fields of a target record, with x86-64 as its only
   instance, without changing what is proved.
3. Check the record against the A64 model on paper: what does not fit
   (fixed-width instructions and literal pools, the link register, flag
   setting being optional per instruction, the zero register).

## What it assumes from elsewhere

- **[[isa-model-platform-assumption]]** owns the named assumption per ISA.
  Assumed here: only that each ISA's assumption has the same form.

## Out of scope

Writing the A64 backend. Minus (2026-12-10): ARM is in view, not
immediate.
