---
title: Constructors with several fields that have no names
status: open
labels: [syntax, elaboration, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A constructor may leave out the name of its field if it has one. With two it is refused:

```heather
inductive E { P(Nat) }          // checks
inductive T { L, N(T, Nat, T) } // duplicate or excessive fields
```

The mark is on the whole declaration, and the message doesn't say what is wrong or what to write. It is one of the first
things that somebody tries, since every tutorial has a tree. The old checker took it, as in `TNode(TopTree, Nat, TopTree)`
of its test `recursion_at_top_tests.hthr`.

`N(l: T, x: Nat, r: T)` works, and so does the match `N(a, x, b) => …`.

## Wanted

- Fields without names, any number of them. They can only be reached by a match, or get plain names such as `_1`.
- Mixing both in one constructor is an error, or decided otherwise.
- "duplicate or excessive fields" is also printed for a struct with more than 64 fields, and for two fields with one
  name. It should say which of the three it is.

The message is in `crates/elab-v2-arena/src/nominal.rs`.

## Done when

`T` above checks, and `generate decidable_eq(T);` and `match` work on it.
