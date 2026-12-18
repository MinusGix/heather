---
title: Prove Heather's x86-64 rules from the adopted model
status: open
labels: [native,x86,semantics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-18
updated: 2026-12-18
---

Heather's native theorems today rest on Heather's own x86-64 rules
(`lib/std/arch/x86_64/`, the `Execute` relation and the run lemmas over
it; 458 modules depend on it). With Rattle's model adopted as the Primary
model ([[rattle-x86-model-adoption]]), those rules should stop being
assumed and become theorems about the model, so that what a compiled
program's theorem assumes about the processor is one text that was
measured against processors.

## Shape

The adopted model gives an instruction as a tree of requests to the
machine (`Prog`: return, exit, or ask a request and continue with the
answer). Heather's rules give an instruction as a relation between states
with the undefined parts quantified. The meeting point
(`docs/surveys/rattle-x86-model-survey.md` §10.2) is one statement read
two ways over a request tree:

- **every** answer the machine may give ends in a state satisfying Q, and
  the instruction neither faults nor is stuck. This is what a rule used to
  prove a compiled program needs;
- **some** answer the machine may give ends in Q. This is what an observed
  run, or another model's step, establishes.

`lib/std/itree/` already has this vocabulary (a container of commands and
responses, `interp`, `Contract`, `Sim`); the model's `Prog` is an instance
of it and a scratch check on 2026-12-18 stated and proved both readings
for a small tree.

Work, in order:

1. the two readings over the copied `Prog` and `Sem`, with the rules for
   `bind`;
2. a table from Heather's `Instruction` to the model's instruction type,
   compared through the encoders: both encode to the same bytes, and the
   model's decoder inverts its encoder (the round-trip theorems, proved
   afresh here);
3. each `Execute` rule proved from the model's meaning of the same
   instruction, starting with the forms the compiler emits
   ([[x86-execute-rule-against-generated-step]] did `ADD r64, r64` against
   Sequent's generated step and is the precedent for what is hard);
4. the existing existential `Runs` proofs carried to the universal reading
   where the instruction is deterministic up to the named choices.

## Done when

The compiler's top-level theorem for a compiled program names the adopted
model as its assumption about the processor, and no rule of
`lib/std/arch/x86_64/` used on the way is unproved.

## Related

[[isa-model-platform-assumption]], [[x86-64-machine-model]],
[[x86-flags-vendor-defined]] (the model already defines these per vendor,
so that issue becomes a consequence of the bridge rather than separate
modelling).
