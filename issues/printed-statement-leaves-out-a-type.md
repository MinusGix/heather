---
title: A printed statement leaves out a type that only an empty list has
status: closed
labels: [bug,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`std_reads_back` fails on `claude/next` at `12d29814e`, by itself: 12131 of 12132 statements read back. The one that doesn't is from `std/data/uf/constraints.hthr`:

```
ClassValues::items_empty(A: Type, B: Sort(u0), n: Nat, m: Nat): ClassValues::items(ClassValues::of<A>(replicate(n, Nil)), m) == Nil
```

Nothing in the printed line says that these are lists of `B`, so its universe stays open. The source says it, with `ClassValues::of<R, List<A>>(…)`. The printer writes `<A>` for the first argument, which nothing else tells, and
leaves out the second one, because the values usually tell it. Here they are `replicate(n, Nil)`, and they don't. The kernel checks the right statement. Only what a person sees is short of a type.

## Done when

The printer writes a type argument if the arguments that are shown don't tell it, as in `ClassValues::of<A, List<B>>(…)`, and `std_reads_back` passes.

## Log

- 2026-12-24: `3ce303af8` repairs it: a printed call that has types in brackets shows the others too. `std_reads_back` passes in the full run.
