---
title: State library theorems over a class bound
status: closed
labels: [k1,classes,stdlib]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

`o: RingOps<A>, eq, lt, le: A → A → Sort, k: OrderedField<A>(o, eq, lt, le)`
opened 228 declarations in 11 files, and the five names were passed on about
1,600 times. One class that holds the operations, the relations and the laws
makes all of it `<K: OrderedField>`, and the arguments are then found.

- [x] One ordered-field class with its own `≈`: `OrderedField` in
  `lib/std/algebra/field.hthr`.
- [x] Pilot: `lib/std/analysis/calculus/derivative.hthr` over that class.
- [x] `limit.hthr`, `function.hthr` and `atanh.hthr` are gone.
- [x] `RealField` is replaced by the hierarchy in [[one-algebra-hierarchy]].
- [x] `Bound` and `Bounded` move to a file of their own.
- [x] The pilot uses `section`
  ([[k1-section-parameters]]).
- [x] The other files of the analysis and the algebra.

Tracked in `docs/library/surface-plan.md`.
