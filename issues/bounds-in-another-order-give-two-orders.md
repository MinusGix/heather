---
title: The order of two bounds decides whether they share a class
status: closed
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

## What was done

Three things, on 2026-12-24:

- **`with_needs`** in `crates/elab-v2-arena/src/bounds.rs` looks at all needs before it adds one. If one gives another, only the larger is added: `PartialOrder` and not `Preorder`. So the order
  in which the bounds are written doesn't matter. `bounds_share_what_they_need_in_any_order` in `crates/elab-v2-arena/tests/data_programs.rs` tries five ways to write them.
- **`Order` extends `PartialOrder`**, where an instance led from one to the other at first. Bounds only see what a class extends, so with an instance `<K: Compare + JoinSemilattice>` would have had two
  `<=` still. The rule for the library: a class that has everything of another one *extends* it.

- **Two bounds that can't share are an error** (Minus: "if they conflict that should be an error"): "`<=` would have two meanings on `K`, one from `Other`, and one from `Pre`, which `Low` needs. A
  class that extends both has one." If one bound has all of the other, it says which one to leave out. No file of `lib/` needed a change.

`DecideLe` is `Decidable(<=)` today, and what isn't a class comes after all classes, whichever is written first.

The old checker refused `trap<K: Low + Join>` with "expected: `$bound.low <= x`, found: `$bound.low <= x`". That a goal says `$bound` is [[goals-show-class-operations-as-numbers]].

## Done when

`b` checks with a proof that uses `L.le_decide` and `L.join_le` for the same `<=`.
