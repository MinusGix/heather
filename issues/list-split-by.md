---
title: "One List::split_by, with its lemmas"
status: open
labels: [stdlib]
area: heather-in-heather
created: 2026-10-02
updated: 2026-12-24
---

Splitting a list at separators is in the library twice, with the same meaning:
`split_by` in `lib/std/data/list/pointwise.hthr` and `list_split_by` in
`lib/std/data/list/list.hthr`. `n` separators give `n + 1` pieces, some of them empty.

The only theorems say that the answer depends on the values of the test alone
(`split_by_ext`, `split_by_pointwise`).

## What should happen

- One function, `List::split_by`. The other name goes.
- `len(xs.split_by(sep)) = len(xs.filter(sep)) + 1`.
- Splitting `xs ++ [s] ++ ys` at a separator `s` gives the pieces of `xs` followed by
  the pieces of `ys`.
- Joining the pieces with a fixed separator gives the list back, when `sep`
  accepts only that separator.

Counting words is the example: `len(text.split_by(is_space).filter(non_empty))`.

Related: [[names-into-namespaces]].

The text before the move to K1: `git show legacy-final-2026-12:issues/list-split-by.md`.
