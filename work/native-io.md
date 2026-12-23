---
title: Prove what a compiled command actually reads and writes
reviewed: 2026-12-23
milestone: nc-programs
---
## Done when
For a program like cat, Heather can prove which bytes reach the output and what exit status you get, even if the system accepts only part of a write or the disk fills up.

## Evidence
The old filters copied and counted real input, and were tested on a device that refuses writes. The new design states what a program does as a theorem about the things it was lent. `examples/compiler-sketch/world.hthr` has such theorems for `cat`: `cat_does` says what it writes, and `try_cat_beginning` that with a writer that can fail, what arrived and what is missing are together the whole input.

## Remaining
Connect this with Linux's calls: a write that takes only part of the bytes, and the exit status. Then try the same proof on a second filter to see what carries over. The machine code comes last.

## Resume
Write `tr` or `head -c` beside `cat` in `world.hthr` and prove the same two theorems. Count what had to be said again. Then give `Attempt` an instance over the calls in `lib/std/sys/os/linux`, where a write may take only part of the bytes.

## Handoff
See [the design for programs](../docs/language/outside-world-design.md) §9 and §11, and [[owned-io-level2-world]]. The interaction trees are in `lib/std/codata`. The connection to machine code is part G of the [compiler's design](../docs/native/compiler-design.md).
