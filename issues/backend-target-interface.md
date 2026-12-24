---
title: Keep the compiler's last step apart from x86, so that ARM can be second
status: open
labels: [native,compiler,x86,arm64,design]
area: heather-in-heather
milestone: [none]
created: 2026-12-10
updated: 2026-12-24
---

`lib/native` writes code for x86-64 only. ARM is in view, not immediate (Minus, 2026-12-10). It is
much cheaper to keep the two apart now than to separate them later.

Much of it is separate already. The way down works on a tree of instructions (`Flow<Ins, Test>`), and
the calling convention is data (`Convention` in `lib/native/machine/routine.hthr`). But register
numbers, two-operand instructions, the stack's shape and the 15 usable registers are x86's and
appear in many files.

## What should happen

1. A list of what the proof in `lib/native/machine` uses from the processor: which facts about
   steps, encodings, registers, the stack and calls.
2. Those facts as the fields of one record, with x86-64 as the only instance, and nothing else
   changed.
3. A check on paper that ARM fits: instructions of fixed length, constants that don't fit in one,
   the return address in a register, flags that are set only on request, and a register that is
   always zero.

A first answer to 1 and 3 is in [the ARM design](../docs/native/arm-design.md#what-is-the-same-for-both-processors):
`Shown` and `Written` in `lib/native/machine/laid.hthr` are most of that record already. The largest
change for ARM is the return address, which `frame` and `called` expect on the stack.

Writing the ARM backend is not part of this. [[arm64-hol-observation-replay]] is about its model.
CakeML's backend is organised this way.

The text before the move to K1: `git show legacy-final-2026-12:issues/backend-target-interface.md`.
