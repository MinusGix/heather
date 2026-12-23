---
title: One algebra hierarchy, with the operations in the class
status: open
labels: [k1,classes,stdlib]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

Agreed, and the classes are built. The analysis is in
`docs/library/algebra-hierarchy-design.md`.

- [x] The classes from `Zero` to `OrderedField`, and `Archimedean`, in
  `lib/std/algebra/{ring,ordered_ring,field}.hthr`.
- [x] `Rat` is an instance, and the derivatives are proved over the classes.
- [ ] Instances for `Int` and `CReal`.
- [ ] The files that take a `RingOps` move over, and it goes, with the laws in
  `semiring.hthr`, `ordered_field.hthr` and `classes.hthr`. Until then two
  classes are called `CommRing`, and files that see both have to say which.
- [ ] `ring` has its own record of laws, and `CommRing::ring_laws` leads there.
- [ ] Instances with many levels need a step for each few: [[deep-class-literal-cost]].

The library has two hierarchies. `lib/std/algebra/classes.hthr` holds the
operations but has laws only for kernel equality, and no file imports it.
`semiring.hthr` and `ordered_field.hthr` allow any `≈`, but take the operations
as arguments: `OrderedField<A>(ops: RingOps<A>, rel, lt, le)`. `RealField` packs
those arguments into a class, which adds a third layer.

The replacement is one hierarchy. The small classes own the symbols:

```
class Add<A> { add as +: A → A → A }
class Setoid<A> { same as ≈: A → A → Sort, refl: …, symm: …, trans: … }
class Ring<A> extends Zero<A>, One<A>, Add<A>, Neg<A>, Mul<A>, Setoid<A> { …laws… }
class OrderedField<A> extends OrderedRing<A> { recip: …, mul_recip: … }
class Archimedean<A: OrderedField> { below_nat: … }
```

- `RingOps`, `RealField`, `ofInt` and `fieldHalf` go. `ring` finds its
  laws from `Ring`.
- `RealField` is the wrong name. The class is an ordered field in the
  constructive sense: `<` is located, and `recip` takes a proof that its
  argument is apart from zero. `OrderedField` is the usual name.
- `archimedean` is a field of `OrderedField` today. It moves to
  its own class. Under `lib/std/analysis` only `sequence.hthr` and `ftc.hthr`
  mention it.
- Lemmas are named after the weakest class they need, and are found without the
  prefix where the class is known.

**This changes an earlier decision.** `operation-indexed-classes-design.md`
(2026-08-09) made the operation an index, `Monoid<A>(op)`, because one type
has several monoids. That reason holds for one operation, so `Monoid<A>(op)`
stays, and so do the orders and lattices. In the previous library no type had
two rings, so `Ring` and above hold their operations, and give `Monoid<A>(≈, +)`
and `Monoid<A>(≈, *)` as instances. That also avoids a separate `AddMonoid`. A
second ring, such as `xor` and `and` on `Bool`, is a named value.

The classes form one line, so they don't need [[classes-share-parents]].

Tracked in `docs/library/surface-plan.md`.
