---
title: Compile the generated ISA model natively: an emulator and a dogfooding workload
status: open
labels: [native,compiler,x86,dogfooding]
area: heather-in-heather
milestone: [hih-native-heather]
created: 2026-12-10
updated: 2026-12-10
---

`vendor/sequent-isa/x86isa.hthr` is a 462 KB first-order Heather program:
a decoder and an executor over records, tries and lists. Compiled natively
it is an emulator. Two reasons to want that.

- **The replay needs it.** Evaluating the 5,143 hardware observations in
  the untrusted evaluator takes tens of minutes, runs two cases per
  process because of the step budget, and cannot finish four `IDIV` cases.
- **It is a dogfooding target** (Minus, 2026-12-10). It is larger than
  any program the native compiler has been given, and it has a property
  most workloads lack: the specification is the program itself. An
  optimised data structure (a flat register file for the trie, a byte
  array for memory), an optimisation pass, or a specialised implementation
  of one instruction can each be proved against the original definition
  cheaply, and the hardware corpus then tests the compiled result
  end to end.

## Expected obstacles

It is beyond `compile-owned` today: the state is a record of functions
behind an accessor record, memory is a `NatMap`, operands are wide bit
vectors (128 and 256 bits), and the decoder builds lists. Each obstacle is
a capability other programs want too.

## A first step that is not the whole thing

Compile one leaf, such as the flag computation of the integer ALU
(`sq_binop_result`), and compare it with the evaluator on the corpus's
operands. That measures the gap without committing to the whole model.

## What it assumes from elsewhere

- **[[isa-model-platform-assumption]]**: the compiler that compiles the
  model is proved against the model. Nothing circular follows from that
  (the theorem is about any program), but it is worth saying.
