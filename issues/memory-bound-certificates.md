---
title: A theorem that says how much memory a program asks for
status: open
labels: [design,runtime,compiler,metatheory]
area: heather-in-heather
milestone: [hih-alloc-metering]
created: 2026-08-14
updated: 2026-12-24
---

"This program never asks for more than twice the size of its input, plus 4 KiB." One can't say
that about a compiled program today. It would let a user run it in a small container without fear.

The theorem of a compiled program should count what it asks for. Each request takes from a
budget, and the statement says how large the budget has to be:

```text
if at least  f(length of the input)  bytes can be had, then the run returns what the function says
```

With such a bound, the second half of "the right answer, or no room" goes away
([the design for ownership](../docs/language/ownership-k1-design.md), §7). The bound is about what the
program *asks* for. Linux may promise memory that it doesn't have, and that stays outside.

The stack is the same question. The old toolchain gave a bound for it from the measure of a
recursion ([[runtime-fn-recursion]]).

## Done when

A program that reads its input into a growing buffer has a theorem with a bound such as
`4 * n + 4096` bytes, and the bound for a buffer that doubles is proved once in the library.

## What it assumes from elsewhere

- **[[arena-handles-push-and-new-vec]]** owns memory and what happens when there is none.

The text before the move to K1: `git show legacy-final-2026-12:issues/memory-bound-certificates.md`.
