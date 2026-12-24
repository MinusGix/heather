---
title: Prove that the compiled sort sorts
status: open
labels: [native, lists, order]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-11-09
updated: 2026-12-24
---

`lib/native/examples/sort.hthr` sorts bytes in place and is compiled to machine code. The compiler proves that
the machine code computes `sort`. Nothing says that `sort` sorts.

The library has everything on the other side, in `lib/std/data/vec/sorting.hthr`:
`SortedPerm(xs, r, ys)` ("`ys` is `xs`, sorted by `r`"), `sorted_perm_unique` (there is only
one), and `insertion_sort_correct` for the clear version.

## What is needed

```heather
theorem sort_sorts(xs: List<u8>, room: …):
    SortedPerm(xs, λ a b => a <= b, sort(xs, u64(len(xs)), room))
```

(The statement is a sketch.) It needs an invariant for a loop inside a loop: after
round `i`, the first `i` places are sorted and the whole is still a permutation.
Look at how much of it one has to write by hand, and file what is awkward
([[pure-imperative-statements]]).

The old tool that sorted the lines of a file had the same hole: its order was
`List::Lex` on bytes, and it agreed with `byte_sorted` only on examples. When such a
tool is built again ([[static-linux-programs]]), it should use this theorem, with
lines in place of bytes.

## Done when

The theorem checks, and with `sort::native` it gives one about the machine code.

The text before the move to K1: `git show legacy-final-2026-12:issues/sort-sorted-out-correct.md`.
