---
title: Parsers that read long input in linear time
status: open
labels: [stdlib,parsing,performance,proofs]
area: heather-in-heather
created: 2026-09-14
updated: 2026-12-24
---

A parser in `lib/std/parse` keeps its position as a number and computes the rest
of the input again at each step, with `drop(source, offset)`. So the work grows
with the square of the length. Reading a number of `n` digits by evaluation:

| digits | result |
|---|---|
| 100 | about 0.3 s for the whole file |
| 200 | about 0.5 s |
| 400 | "the kernel ran out of steps before it could decide this declaration" |

`CachedCursor` in `lib/std/parse/core.hthr` keeps the rest beside the position,
with a proof that they belong together. No parser uses it.

## What is needed

- Try it, or another form, in the parsers themselves: going forward, going
  back after a failed branch, and starting a parser at a later position keep
  the pair together.
- Measure long flat input and deep nesting, for both forms, and choose.
- While at it, settle what ties a position to its input. `Cursor` has a field
  `identity: source == source` so that positions in two inputs of the same
  length don't count as the same type. That works and looks odd. Keep it with
  an explanation, or find a better form. A position must never be usable in
  another input.
- The cost of checking proofs about parsers. In the old checker the calculator
  with its proof took over a minute and several gigabytes, because the types
  of the results were written out again at each step. Measure it with
  `scripts/perf why` once a calculator checks again
  ([[sequence-parser-source]]).

## Done when

10,000 digits are read in time that grows with the length, compiled and by
evaluation, and the choice is written down.

The text before the move to K1: `git show legacy-final-2026-12:issues/parser-cached-cursor-cost.md`.

## From merged issues

- [[parser-certified-composition-cost]]: What helped in the old checker: flat result records in place of nested ones, and `Result` folded by a function in place of nested matches. The library still has that shape (`Certified` in `lib/std/parse/contracts.hthr`).
