---
title: Update a record of facts when the state it speaks of has changed
status: open
labels: [surface-syntax, frontend, ergonomics, lost-in-cutover]
area: language
created: 2026-11-30
updated: 2026-12-24
milestone: [lang-proof-modularity]
---

A record of facts about a state, with the state as a parameter, is how invariants are written. After a step the state is new, most facts are as before, and one or two need a new proof:

```heather
record Inv(n: Nat, s: Nat) { small: s <= 10, pos: 0 <= n, sum: s <= n + s }
theorem step(n, s: Nat, i: Inv(n, s)): Inv(n + 1, s) { i with { pos = by omega, sum = by omega } }
```

    type mismatch
    expected: Inv(n + 1, s)
       found: Inv(n, s)

`small` doesn't mention `n`, so it could be copied. Today every field has to be written: `Inv::mk(i.small, by omega, by omega)`. The old checker accepted this form. Its proofs about ownership had records with 23 such fields, of which a step left 10 to 15 alone.

`i with { … }` works when the type stays the same.

## What should happen

When the expected type is the same record at other parameters, a field that isn't written is copied if its old type is also its new one. If it isn't, the message names the field and both types. With `i with { …, .. := by omega }` a tactic gives the fields that can't be copied.

## Done when

`step` checks, and leaving out `sum` gives a message about `sum`.

The text before the move to K1: `git show legacy-final-2026-12:issues/record-update-indexed-records.md`.

## Log

- 2026-12-24: The ownership sketch has 11 places that build `World` (12 fields) again after a step, by position. `world_weaker` in `examples/compiler-sketch/references/rules_right.hthr` is a short one: 6 fields change and 6 stay. See [[proof-shapes-of-the-ownership-sketch]].
