---
title: Compiled code next to C and Rust
reviewed: 2026-12-24
---
## Done when
Heather's compiler takes about as long as `gcc -O2` on small programs that look different from each other, and refuses none that one would like to write.

## Evidence
- `scripts/race` compiles 23 programs with our compiler, gcc and rustc, compares their answers, counts instructions and takes the time. The [last run](../bench/results/README.md) has a page for each program, with our machine code next to gcc's.
- The full `scripts/test` on `3185c10ae`, with `master` at `68787615b`: 1206 passed, 0 failed, 27 ignored (2026-12-24). `scripts/race --check` is one of these tests.
- `lower_bound` finds a word among 4,096 in 1,130 cycles, and gcc's code in 200. With one loop instead of three, a shift for `/ 2` and two jumps it takes 205. That was tried by hand.

## Remaining
Fourteen programs compile, and take four times as long as gcc's in the middle. [What would help most](../bench/what-would-help.md) has the ten changes in order. They belong to the reader, the optimizer, machine code and object files.

## Decision
How a copy of memory and vectors should come in. The questions are in the list of ten, changes 3 and 4.

## Resume
After a part of the compiler is merged: `scripts/race`, then look at the pages that say "written for older machine code", and write their reasons and the list anew. Delete the folders in `bench/what-if` that the compiler has caught up with.

## Handoff
[bench/README.md](../bench/README.md) says how it measures and how to add a program. Issues for what is refused: [[native-reader-store-after-loop]], [[native-reader-sums-in-tests]], [[native-tables-and-bit-counts]]. For what is slow: [[native-race-for-the-optimizer]], [[native-registers-saved-in-loops]].
