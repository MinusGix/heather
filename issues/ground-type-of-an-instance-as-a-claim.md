---
title: "`ground` doesn't use `r.Word(u, a)` as a fact, where `r` is an instance"
status: open
labels: [tactics,ground]
area: tactics
created: 2026-12-25
updated: 2026-12-25
---

A type that nothing is known of counts as a claim for `ground` if it is a variable, `P(u, a)`. If it is a field of a variable, `r.Word(u, a)` or `x ≈ y` over a class, it counts as data, so facts of this type are not looked at, and an `∃` over it isn't one that `ground` finds a witness for:

```heather
theorem moved<A, B, T>({ p: Parser<T, A> }, …, inst r: Reader(p, …), S: List<T> → B → Type, { w: List<T> }, { b: B }):
    (∃ a: A, ∃ u, v: List<T>, w = u ++ v ∧ r.Word(u, a) ∧ S(v, b)) ↔ ∃ u, v: List<T>, w = u ++ v ∧ (∃ a: A, r.Word(u, a)) ∧ S(v, b)
```

In [reader.hthr](../lib/std/parse/reader.hthr) this is the last argument of `reworded` for `then`, and it is taken apart by hand.

The change itself is small: `claims` and `may_be_data` in `crates/elab-v2-arena/src/tactics/ground/learn.rs` also say yes for a call of an observation (`module.observations`). With it, the proof above is `by ground`. Two proofs of the library then fail, because `ground` sees more facts and splits in another order: `finite/product.hthr:17` and `RowSum::minor` in `linear/determinant.hthr`. The other 26 files that import them were not checked.

## Done when

The proof in reader.hthr is `by ground`, and the library checks.
