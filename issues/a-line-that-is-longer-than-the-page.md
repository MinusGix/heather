---
title: hgrep must not stop at a long line, since Heather's own repository has them
status: open
labels: [library, native]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

The plan for [hgrep](grep-in-heather.md) keeps a line in one page, and says `line too long`, with status 2, if it doesn't fit. `hgrep` is to search Heather's own repository, and that wouldn't work:

| Text files of 082b5205a | |
| --- | --: |
| lines | 1,515,225 |
| longer than 4,095 bytes | 86 |
| the longest | 72,840 bytes |

Most are in `vendor/sequent-isa` and `lib/x86/Proofs/Encode`, and two in `issues/traits.md`.

`rg` and `grep` have no limit: their room grows. [The frame of the search race](../bench/search/frame.c) does it like this: if there is no newline in a full room, it gets twice as much and goes on reading. A larger page only moves the limit, since one of these lines is longer than 64 KB.

## What should happen

`Blocks` for code lies in a block of the class `Memory`, which can grow. Until a program can have that, a line that is too long could be printed in pieces: whether it fits the pattern is known from the automaton's row, without keeping the line. Only what comes before the match has to be kept or read again.

## Done when

`hgrep theorem` on all text files of the repository prints what `rg` prints.
