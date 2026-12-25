---
title: Classes and functions of lib/std that exist twice
status: open
labels: [library,cleanup,names]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24: "If you notice things like that where there's a weird design, formatting, missing things, and whatnot, then raise them please." This was after `lib/std` turned out to have two hierarchies of orders
([[one-order-hierarchy]]). These are the others of that kind.

Minus agreed on 2026-12-24 to delete the old rings, to have one name each for turning and joining, and to unify the sums.

- [x] **Rings.** `Algebra::Ring`, `Algebra::CommRing` and nine more in `algebra/classes.hthr`, over `=` and without operators. They are deleted, with `tactics/algebra.rs`, the part of `ring`, `abel`
  and `linarith` that read them. `ring` and `linarith` work from `CommRing` and `OrderedRing`. `abel` for a type that only has a `+` works with today's
  classes ([[ring-in-a-commutative-monoid]]). `Bool` with `xor` and `and` isn't a ring any more, which nothing used either.
- [x] **Orders.** `Cmp<A>` with `max_of` in `algebra/algebra.hthr`, beside `Compare` and `Max`. Deleted. The rest is [[one-order-hierarchy]].
- [x] **Sums that nobody used.** `mconcat`, `sum_all`, `any_of` and `all_of` in `algebra/algebra.hthr`, and `algebra/finite_fold.hthr`, sums over a finite type. Deleted.
- [x] **`sum_map(xs, f)`** is `xs.sum(f)`, and so was `list_sum_map`. `List::sum` and its laws are in `data/list/sum.hthr` now, below everything that uses lists. `List::sum_update` says what the sum
  is after one item changes.
- [ ] **A fold for other operations.** `MonoidRel::fold(rel, op, m, xs)` and `foldr(xs, op, z)`. *Proposed:* `xs.sum(op)`, as in [the segment tree](../docs/library/seg-tree-after.hthr).
- [ ] **Turning and joining equations.** Eleven names with 13,689 uses in 617 files of `lib/`. The plan is in [the spelling pass](../docs/library/spelling-pass.md#one-name-for-turning-and-joining-equations).
- [ ] **One operation with its laws.** `Monoid<A>(op)` over `=`, and `MonoidRel<A>(rel, op)` over any relation. *Proposed:* one class over the `≈` of the type.
- [ ] **Testing `x = y`.** `DecEq<A>` with `eq_dec` and `eq_bit`, `Decide<x = y>`, and `Decidable<A>(r)`, which is `∀ x, y: A, Decide<r(x, y)>` since 2026-12-24 and took the place of `DecidableRel` and `DecideLe`. Left: `DecEq<A>` is `Decidable<A>(=)` with a second field for the answer. *Proposed:* `Decide<x = y>`, which `if h: x = y` finds. `DecEq` stays for a type
  where every two values can be tested.

`rangeFold(op, u, n, f)` stays. It isn't a second `∑`: the laws of `∑` and `∏` are both proved from it.

Also seen: 247 of 620 files have no comment at the top.

## Done when

Each line has one way left, or a reason next to the second one.
