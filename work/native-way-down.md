---
title: Heather functions as proved machine code
reviewed: 2026-12-23
---
## Done when
Every function that `by read` accepts compiles to x86-64 bytes, with a theorem that calling the bytes gives what the function gives. A C program can link the result.

## Evidence
- `sum` over a list of bytes is 92 bytes of machine code, and `sum_right` says that calling them returns `sum(xs)`, wherever the code, the stack and the buffer are.
- 57 of the 69 routines in `lib/native/examples` compile.
- `sum`, `memchr`, `memcmp`, `memcpy`, binary search and division at every width were each called 200,000 times from C, with the same answers and with all registers that C wants back unchanged.
- For the byte loops the code takes 1.5 to 3 times as long as gcc `-O2` without vectors, and for binary search 5.6 times. Most of the difference is in the code that arrives: loops are there two or three times.

## Remaining
- Refused: calls (5 routines), counting bits (3), tables of constants (2), and `sort` and `planned`, which the reader reads twice.
- More than six words of arguments, or eight of results.
- No theorem yet that there is always a plan for the registers. All refusals of the examples have one of the reasons above.
- Object files are in a [note of their own](native-object-files.md).
- Nothing follows the processor model yet.

## Decision
Questions 8 to 13 at the end of the [design](../docs/native/compiler-design.md), each with a recommendation. The one that helps most now is 12: the reader should make one loop for all values of a loop.

## Resume
Calls. "How calls fit in" in section 10 of the [design](../docs/native/compiler-design.md) has the plan. Start with `Frame` and `Home` in `lib/native/machine/frame.hthr` and `called.hthr`: let a routine use room below its frame, and prove `sum_right` again. Then the call as a word instruction.

## Handoff
- `lib/native/machine/`: `select` and `selected` (words), `plan` (guess), `assign` (test and proof), `place` and `laid` (jumps), `encoded` (bytes), `called` (the frame and the return), `finished` and `compiled` (the whole).
- After that: the slot plan that always passes, as theorem. Then tables, object files.
- [[native-reader-one-loop-for-all-values]], [[x86-import-changes-number-operators]] and [[constructor-pattern-depends-on-loaded-modules]] came up on the way.
- To see bytes or listings, write a definition and print it: `scripts/capped target/release/examples/print lib target/k1-cache FILE NAME,NAME` (`crates/k1-bench/examples/print.rs`).
