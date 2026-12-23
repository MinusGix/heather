---
title: Two parents of a class share what they have in common
status: open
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

- [ ] A class stores each ancestor once. For a later parent that overlaps, it
  stores only the parts it doesn't have yet, and the compiler defines the
  parent from them. Written by hand this already works: give `OrderedRing` the
  fields of `Order` that are new, and declare
  `instance<A: OrderedRing> Order<A> { Setoid := A.Ring.Setoid, … }`.
  That definition is one named function for each parent, not rebuilt at each use.
- [x] The laws of a class can use an operator that the class itself declares.
  `class B<A> { add as +: A → A → A, comm: ∀ x, y: A, x + y == y + x }`.

Postponed on 2026-12-22, when the hierarchy was one line. On 2026-12-23 Minus asked
for the order to be apart from the ring, and for a finer `Semiring`. Both need this.
It is more than it looks: names are resolved from the source before types are
known, and a shared field would be hidden from that.

- [ ] When two types print the same and differ, the message says where.

Tracked in `docs/library/surface-plan.md`.
