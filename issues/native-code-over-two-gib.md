---
title: The compiler refuses code and stack frames over 2 GiB
status: open
labels: [k1,native,machine-code]
area: heather-in-heather
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

`compile_with` in [`lib/native/machine/compiled.hthr`](../lib/native/machine/compiled.hthr) tests that a
routine's code and its part of the stack are smaller than 2 GiB. If they aren't, `ok` is false.

The limit comes from the processor's instructions. A jump or a call has a signed 32-bit
distance, and so has the place of a slot, counted from the stack pointer.

Minus decided on 2026-12-23 to keep refusing, and to think about it later. It isn't important now.

If it is ever needed: a long jump goes through a register that holds the whole address, and so does
a slot that is far away. Both need a register that is free at that point, so the planner has to
know about them. A program of many small routines only needs the calls to be long, not the jumps.
