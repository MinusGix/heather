---
title: Compile the x86 model, to compare it with processors much faster
status: open
labels: [native,compiler,x86,dogfooding]
area: heather-in-heather
milestone: [nc-itself]
created: 2026-12-10
updated: 2026-12-24
---

`lib/x86/Exec/Interp.hthr` runs machine code by evaluating the model. That is slow: comparing 6,280
recorded cases took 1,318 seconds of processor time, and 29 of our own cases need more steps than a
theorem gets. Compiled, the same program would be an emulator.

Two reasons to want it:

- **More comparisons.** A few thousand random cases are few, and rare inputs can still be wrong. A
  compiled model could run millions.
- **It is a good test of the compiler** (Minus, 2026-12-10). It is larger than anything compiled so
  far, and its specification is the program itself. Each faster version, such as registers in a flat
  array and memory in a byte array, can be proved equal to the original.

The compiler can't take it yet: the state is a record with functions in it, instructions are trees,
and vectors are 512 bits wide.

## A first step

Compile one part, such as the arithmetic flags in `lib/x86/Insn/General/Arithmetic.hthr`, and compare
it with the evaluator on the operands of the recorded cases.

The text before the move to K1: `git show legacy-final-2026-12:issues/isa-model-compiled-emulator.md`.
