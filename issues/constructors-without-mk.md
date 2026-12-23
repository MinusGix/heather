---
title: Write Thing::mk or Thing { … }, not MkThing
status: open
labels: [stdlib,names]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`lib/` has about 740 constructors named `MkThing`, used about 4,000 times beside
`MkPair`, `MkAnd` and `MkExists`. `Thing { field: x }` and `Thing::mk(x)` both
work today.

- [ ] Drop the declared constructor name where it is only `Mk` and the type.
- [ ] Use fields where they help a reader, and `mk` where the order is plain.
- [ ] `MkPair`, `MkAnd` and `MkExists` follow
  [[k1-anonymous-constructor-literals]].

A script can do most of it. Tracked in `docs/library/surface-plan.md`.
