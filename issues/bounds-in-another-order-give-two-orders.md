---
title: The order of two bounds decides whether they share a class
status: open
labels: [elaborator,classes,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A class can need another one: `class JoinSemilattice<A: PartialOrder>`, and `class DecideLe<A: Preorder>`. `PartialOrder` extends `Preorder`. So these two bounds should mean the same:

```heather
theorem a<L: JoinSemilattice + DecideLe>(x, y: L): …      // one `<=`
theorem b<L: DecideLe + JoinSemilattice>(x, y: L): …      // two
```

In `b`, `DecideLe` comes first and needs a `Preorder`. No bound gives one, so the elaborator adds it. Then `JoinSemilattice` needs a `PartialOrder`, and it adds that too, with a `<=` of its own. `x <= y`
now means one of them, and the laws of the other don't fit. The error would be a type mismatch between two things that look alike.

This is from reading `with_needs` in `crates/elab-v2-arena/src/bounds.rs:124`, and hasn't been tried.

## What to do

Before a need is added, look at the needs of the other bounds too. If one of them gives it, such as `PartialOrder` for `Preorder`, add that one.

If two bounds need classes where neither gives the other, and both extend a third, there is no right order. That should be an error that names both.

## Done when

`b` checks with a proof that uses `L.le_decide` and `L.join_le` for the same `<=`.
