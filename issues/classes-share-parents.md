---
title: Two parents of a class share what they have in common
status: closed
labels: [k1,classes,elaborator]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

`Ring` and `Order` both extend `Setoid`, and `OrderedRing` extends both. Today
`OrderedRing` then has two unrelated `≈`. A lemma about `Order` cannot use a
fact about `Ring`, and the error does not say why:

```
expected: x ≈ 0 + x
   found: x ≈ 0 + x
```

- [x] The laws of a class can use an operator that the class itself declares.
  `class B<A> { add as +: A → A → A, comm: ∀ x, y: A, x + y == y + x }`.
- [x] The parts don't have an `≈` of their own. They need one:
  `class Order<A: Setoid>`, and `class OrderedRing<A> extends CommRing<A>, Order<A>`
  hands them the one from the ring. `<K: Order>` brings the `Setoid` along.
- [x] Two parents that each bring their own `Setoid` are refused, with that advice.
  Before, the class was accepted and only a proof failed, with the message above.

The first plan was that a class stores each ancestor once and the compiler defines
the parents that overlap. Not needed now. See "Parts share one `≈`" in
`docs/library/algebra-hierarchy-design.md`.
