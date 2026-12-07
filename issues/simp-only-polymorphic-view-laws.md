---
title: simp_only: bare polymorphic law names fail to instantiate type arguments under `View.view`
status: closed
labels: [tactics,simp,ergonomics]
area: tactics
created: 2026-12-07
updated: 2026-12-07
---

While dogfooding `View<A, out V>` in `lib/_tests/std/data/view_prototype_tests.hthr`,
`simp_only` works along setoid `≈` on monomorphic view laws (`BitSet::inter_view`,
`MinHeap::merge_view`), and also works on polymorphic laws when explicit type
arguments are supplied:

```heather
// Works (1 line):
simp_only(NatMap::set_view<Nat>, MapModel::put_overwrite<Nat, Nat>)
simp_only(AssocMap::set_view<K, V>, MapModel::put_overwrite<K, V>)
```

However, passing the bare polymorphic law names fails with `route: no law fired`:

```heather
// Fails: `simp_only`: the two sides do not meet ... route: no law fired
simp_only(NatMap::set_view, MapModel::put_overwrite)
simp_only(AssocMap::set_view, MapModel::put_overwrite)
```

## Done when

- `simp_only(NatMap::set_view, MapModel::put_overwrite)` and
  `simp_only(AssocMap::set_view, MapModel::put_overwrite)` instantiate their
  type parameters (and `DecEq` constraints) from the matched subterm and close
  the goals without requiring `<Nat>` or `<K, V>` annotations.
