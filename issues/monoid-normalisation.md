---
title: Prove two sides equal that differ only in brackets, units and order
status: open
labels: [tactics,proofs,stdlib,ergonomics]
area: tactics
milestone: [tac-general]
created: 2026-10-07
updated: 2026-12-24
---

Two sides that differ only in brackets and empty parts should be equal in one step:

```heather
theorem t(xs, ys, zs: List<Nat>): append(append(append(xs, ys), zs), Nil) = append(xs, append(ys, zs)) { … }
```

Today `by ground(append_assoc, append_nil)` proves it. Each proof names the laws again, and each new operation has its own
names for them.

## Wanted

- One tactic for any operation that is associative with a unit, found through a `Monoid` instance: `append`, `+`, `*`, joining programs.
- Maps that respect the operation move inwards: `len`, `map`, `filter`, `sum` over `append`. The laws are registered beside the map.
- If the operation also commutes, order doesn't matter either (`abel` does this for `+` in a class).
- What can't be made equal is shown as two short lists of parts, with the first place where they differ.

The old library had 1,175 uses of `trans` and 416 of `cong_fn`, many of them for this.

The text before the move to K1: `git show legacy-final-2026-12:issues/monoid-normalisation.md`.

## From merged issues

- [[relational-algebra-normalization]]: Also up to `≈`, and for unions, where `a ∪ a ≈ a` holds as well. Only laws that the operation has may be used: without `a ∪ a ≈ a` the number of copies counts. The old example was `(a ∪ b) ∪ (c ∪ d) ≈ (a ∪ c) ∪ (b ∪ d)`.
