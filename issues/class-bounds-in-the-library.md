---
title: State library theorems over a class bound
status: open
labels: [k1,classes,stdlib]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`o: RingOps<A>, eq, lt, le: A → A → Sort, k: OrderedField<A>(o, eq, lt, le)`
opens 228 declarations in 11 files, and the five names are passed on about
1,600 times. One class that holds the operations, the relations and the laws
makes all of it `<K: OrderedField>`, and the arguments are then found.

- [x] One ordered-field class with its own `≈`: `OrderedField` in
  `lib/std/algebra/field.hthr`.
- [x] Pilot: `lib/std/analysis/calculus/derivative.hthr` over that class.
- [ ] `limit.hthr` keeps six declarations in the old form for `mean_value`,
  `taylor` and `integral`. Remove them when those files are converted.
- [x] `RealField` is replaced by the hierarchy in [[one-algebra-hierarchy]].
- [x] `Bound` and `Bounded` move to a file of their own.
- [x] The pilot uses `section`
  ([[k1-section-parameters]]).
- [ ] The other ten files, once the pilot looks right.

Tracked in `docs/library/surface-plan.md`.
