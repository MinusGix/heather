---
title: Parser errors a person can read
status: open
labels: [stdlib,parsing,proofs]
area: heather-in-heather
created: 2026-09-15
updated: 2026-12-24
---

When a parser of `lib/std/parse` fails, the caller gets a position and a list of
numbers:

```heather
theorem no(): read("x") = Err(ErrorView::mk(0, [0], Retryable)) { Refl() }
```

The `[0]` stands for "a digit", because the author of the grammar gave digits
the number 0. The user of the program wants "expected a digit at position 0, while
reading a number".

## What is needed

- Labels with a type of the author's choice in place of numbers, and a way to
  add "while reading …" around a parser.
- The rules that exist stay: the failure that got farthest wins, two at the
  same place are joined, and the message has no influence on whether another
  branch is tried. Say what happens to the added context under `attempt`,
  `choice` and lookahead.
- A function that prints an error with the line and a mark under it. The
  position stays available without the text.

**The names `commit` and `attempt`.** `commit(p)` marks a failure of `p` as final,
and an `attempt` around it takes that back. It isn't a cut that holds from then
on, although the name sounds like one. Write a small table of what `choice`,
`attempt`, `commit`, `optional` and lookahead do together, with examples that
check. Then keep the names or change them. Decide separately whether a lasting
cut is worth having.

## Done when

The calculator and the length-prefixed format of [[sequence-parser-source]]
print good messages for five wrong inputs each, and the table is in the file.

The text before the move to K1: `git show legacy-final-2026-12:issues/parser-contextual-diagnostics.md`.
