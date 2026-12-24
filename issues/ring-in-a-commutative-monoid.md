---
title: "`ring` for a commutative `+` without `*`"
status: open
labels: [tactics,ring]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`by ring` proves equations in a `CommRing`. With only a commutative `+`, as for multisets, reordering a sum takes a rule for each step:

```heather
import std::finite;

theorem t<A: Compare>(x, h, c, d: Multiset<A>): x + ((h + d) + c) = h + (x + (c + d)) { by ring }
```

Today it is `by rw(Multiset::add_comm(h + d, c), Multiset::add_left_comm(c, h, d), Multiset::add_left_comm(x, h, c + d))`. This comes up with every data
structure whose meaning is a multiset: see `Heap::items_merge` in `lib/std/finite/examples.hthr`.

The same normal form would serve `AddCommMonoid`, and unions of finite sets, where also `s | s = s`.

## Done when

`by ring` proves the theorem above for every `AddCommMonoid`, and `items_merge` uses it.
