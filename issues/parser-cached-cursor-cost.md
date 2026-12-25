---
title: Parsers that read long input in linear time
status: open
labels: [stdlib,parsing,performance,proofs]
area: heather-in-heather
created: 2026-09-14
updated: 2026-12-24
---

**By evaluation this is done** (24 December 2026). A place in a text, `Cursor` in [core.hthr](../lib/std/parse/core.hthr), keeps what is left to read beside its offset. A row of letters, read with `many`, in millions of instructions for the whole check:

| letters | 7 | 400 | 800 | 1600 | 3200 | 6400 |
|---|---|---|---|---|---|---|
| | 1136 | 1181 | 1228 | 1319 | 1504 | 1873 |

Before, the kernel ran out of steps at 400 digits. With the offset alone each look walks the list from its start. With the rest alone, `many` counts all that is left after each item, to see whether something was read.

`Cursor` has no field `identity` any more. Two fields tie it to its text: `drop(text, offset) = rest`, and the lengths.

## What is left

- **Compiled.** Parsers are functions that are passed on, and `heather build` doesn't compile those yet. There the rest of a text is a part of a buffer, so a step should cost the same however long the text is.
- **A calculator with its proof,** as a measure for large grammars ([[sequence-parser-source]]).

## Done when

10,000 digits are read in time that grows with the length, compiled.

The text before the move to K1: `git show legacy-final-2026-12:issues/parser-cached-cursor-cost.md`.
