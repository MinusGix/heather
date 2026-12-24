---
title: Printers for parsers, with a proved round trip
status: open
labels: [stdlib,parsing,proofs]
area: heather-in-heather
created: 2026-09-15
updated: 2026-12-24
---

A parser accepts many spellings of the same value. For the other direction one
wants a printer that picks one spelling, with the theorem that reading it back
gives the value:

```
run(complete(p), print(a)) = Ok(a)
```

The parser library in `lib/std/parse` has nothing for this.

## What makes it hard

- **What comes after.** Reading `print(a) ++ tail` need not stop where `print(a)`
  ends: a parser of numbers goes on when the tail starts with a digit. Each
  printer needs a condition on what may follow.
- **`map(p, f)`** needs a way back: for each value a choice `c` with `f(c) = b`.
  `f` need not be injective.
- **`choice(p, q)`**: the text for `q` must not be accepted by `p` first.
- **Repetition** needs something between the items, or items that can't run
  together.
- **Several printers** for one parser are normal. The printer is passed or
  named, and never found by a search that could pick a layout.

The reverse, printing what was read, gives a normal form and not the original
text.

## Done when

One theorem of the form above holds for any value, for a single token, a pair,
a mapped value, and a format with its length in front. Four false attempts are
refused: a wrong printer, a wrong way back, a greedy neighbour, and a choice
that takes the wrong branch.

Design: `docs/library/parser-canonical-printers-design.md`. For byte formats
without choices, [[codec-round-trips]] is simpler.

The text before the move to K1: `git show legacy-final-2026-12:issues/parser-canonical-printers.md`.
