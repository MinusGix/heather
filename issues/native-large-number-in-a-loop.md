---
title: A number that is too large for an instruction is loaded in every round of a loop
status: open
labels: [native,perf,machine-code]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-12-25
updated: 2026-12-25
---

An address or a sum can have a constant of 32 bits in it. A larger one needs a register, and the compiler puts it there where it is used. This is the loop of [`sum_block`](../lib/native/examples/later_word.hthr), over words that Linux gave:

```text
lea    r10, [rsi + r9]
cmp    r10, rdi
jae    …
movabs r11, 0x1000000000       the same in each round, 10 bytes
mov    r11, [r11 + 8*r10]
add    r9, 1
add    r8, r11
cmp    r9, rdx
jb     …
```

It is the start of the memory from Linux, so each list in such a program has this. A hash that multiplies by a large number has it, too.

## What should happen

If a register is free in the loop, the number is loaded once before it. If none is, it stays as it is: loading it again is cheaper than a slot for something else.

The selection writes such a number into the instruction, so the plan doesn't see a word that lives through the loop. One way is to give it a word of its own in front of the loop, as for a table of constants.

## Done when

The loop above has no `movabs`, and no program of the race gets longer.
