---
title: generate fintype(T) for a type with a few cases
status: open
labels: [stdlib,derive,generators,finite]
area: tactics
milestone: [none]
created: 2026-11-11
updated: 2026-12-24
---

A type with a few cases is finite, and the library can use that: test a claim on all its values, count them, search them
(`class Fintype` in `lib/std/core/fintype.hthr`). For each own type the instance is written by hand, and it is all routine:

```heather
inductive Color { Red, Green, Blue }
```

needs the list `[Red, Green, Blue]`, a proof that each colour is in it, and a proof that none is there twice.

Wanted: `generate fintype(Color);`. First for cases without fields, then for fields that are finite themselves. An instruction set with
a few dozen cases has to be quick, so the proof that nothing occurs twice should go through the number of each case and not through all pairs.

It could be the third built-in generator in `crates/k1-derive`, or the first in Heather ([[generators-in-the-language]]).
For a proof about one value `match c { _ => by omega }` already goes through all cases without an instance.

The text before the move to K1: `git show legacy-final-2026-12:issues/derive-fintype-for-enums.md`.
