---
title: Compiling and checking should cost in proportion to the code
status: open
labels: [native,certificates,scaling]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-11-12
updated: 2026-12-24
---

Compiling a function and checking the result should cost in proportion to its code. A program of 20,000 instructions is then a hundred times the
work of one with 200, and not ten thousand times.

Today (`docs/native/compiler-design.md` §11 and §12):

| | Cost | Limit |
| --- | --- | --- |
| `compile` in the kernel | about 40,000 steps for each byte, two thirds of it encoding | 10 million steps for a theorem, so about 250 bytes |
| a proof about machine code without jumps | 0.79, 1.56, 3.11 million steps for 32, 64, 128 instructions | about 400 instructions in a path |

So `theorem lower_bound_compiles: (compile_native(lower_bound::native)).ok = true { Refl() }` can't be checked: it needs 19 million steps for 451 bytes. SHA-256
is several thousand bytes.

## What should happen

- The bytes are encoded once. Today they are encoded again for the test, which `encodePortablyDecodes` can replace.
- Nothing is computed for the whole program at each statement. A long function is checked in parts, and the parts are joined by a
  theorem, so that the limit is on a part.
- `scripts/perf` has a series that compiles functions of growing length, so that a cost that isn't linear is seen.

## Mistakes of the old compiler

Each made it slow, and none was visible on small functions:

- which values are still needed was worked out again at every place where two ways meet. Computing it once for the whole function took a sort from 49.0 to
  44.2 million steps.
- a mark for value number *n* was a list of length *n*. A tree makes it the logarithm.
- "is this value in the list?" was asked for each use. Asking smaller questions took it from 37 to 19 steps for each element.
- the frame's layout was worked out for each statement
- a statement about the whole program was evaluated in each function's proof
- the *search* for optimizations took half of the time for SHA-256. It needs no proof, so it can run outside the kernel, and the
  kernel only follows what was found.

## Done when

`lower_bound_compiles` checks by `Refl()`, and a function with 5,000 instructions costs about ten times as much as one with 500, with the numbers in
`scripts/perf`.

The text before the move to K1: `git show legacy-final-2026-12:issues/native-certificate-whole-program-evaluations.md`.

## From merged issues

- [[native-allocator-cost]]: The allocator is a guess that a test accepts, so it may run anywhere. In the old compiler it ran in the checker at first, and ran out of 8 GiB on `wc`. A version in Rust that suggested the same registers ended that.
- [[native-function-emission-in-parts]]: Parts are joined by a theorem that takes each part's length and its result, and never its code. Then the limit of 10 million steps holds for a part.
- [[native-procedures-write-elf-capacity]]: The same for a program of many functions: each is compiled and checked by itself, and only addresses and lengths are looked at together.
- [[native-slot-allocator-refl-fuel]]: A test whose answer is wanted by `Refl()` should be written with numbers and trees that the kernel computes fast. A test of the old allocator for `tr` ran out of steps, most likely because it worked out what a loop needs again and again.
- [[optimizer-search-compile-cost]]: What helped for the search: running it in a fast evaluator that nobody trusts, and one session for all the questions of one compile. The search walked the whole function again after each change; a value graph that is kept would avoid that.
