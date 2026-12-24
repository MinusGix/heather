---
title: "`ground` doesn't know that `Unit` has only one value"
status: open
labels: [tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Seen in proofs about programs that write, where every `Ok` holds a `Unit` ([the design](../docs/language/outside-world-design.md#16-a-write-says-whether-it-worked)). Like the premises in [[ground-premises-that-are-true]].

```heather
theorem one(v: Unit, P: Sort, h: (Some(v) = Some(())) → P): P { by ground(h) }   // can't prove `P`
theorem two(v, w: Unit): v = w { by ground() }                                   // can't prove `v == w`
```

`h(Refl())` proves the first, since [[unit-argument-of-a-type-compared-as-written]] is done.

## Workaround

A step by hand, as in `buffer_gives` of [write_errors.hthr](../examples/compiler-sketch/write_errors.hthr): `have fine: Err(why) = Ok(()) := told(Refl());`.

## Done when

Both check. `ground` could put all values of type `Unit` into one class as they come up.
