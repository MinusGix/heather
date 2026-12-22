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

- [ ] One ordered-field class with its own `≈`.
- [ ] Pilot: `lib/std/analysis/calculus/derivative.hthr` over that class.
- [ ] `section<K: OrderedField> { … }` gives the parameter to every declaration
  inside. Today it says `unknown name`.
- [ ] The other ten files, once the pilot looks right.

Tracked in `docs/library/surface-plan.md`.
