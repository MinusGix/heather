---
title: ring over a concrete instance costs the kernel two seconds
status: open
labels: [k1,elaborator,performance]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

```
theorem g(x: Rat): x ≈ x { by ring }
```

takes about 2 CPU seconds more than `theorem g(x: Rat): x ≈ x { K.refl(x) }`, where
the ring is the instance `Rat::field` of `std::num::rat_field`. A larger goal
costs little more, so it is a fixed price per use. The tactic itself takes 20 ms.
The rest is the kernel checking the proof.

Over a class bound, `<K: OrderedField>`, there is no such cost, and using that
theorem at `Rat` is cheap too.

The same proof with the operations and the laws given names first, `fn R` and
`fn l`, costs 0.45 s. So most of the time goes into comparing terms that hold the
instance unfolded, with all its laws.

- [ ] Find which comparison unfolds `Rat::field`.
- [ ] Before `CReal` and `Rat` proofs move to the new classes.
