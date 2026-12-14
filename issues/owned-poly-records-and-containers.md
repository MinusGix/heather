---
title: "owned + linked: polymorphic `record` containers (`&Record<T>` / `&mut Record<T>`) and `PackedRepr` type parameters"
status: open
labels: [ownership,native,linked,polymorphism,feature]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

Typeclass-driven polymorphic `owned fn`s (`c55699e48`, `3e2552958`) currently
work over generic `List<T>` slices and word/signed scalars (`u64`, `u32`,
`SInt(64)`), and monomorphic `&Record` / `&mut Record` / `PackedRepr` ABI
linkage works (`47b1b57bf`). Two high-value compositions are not yet connected:

1. **Polymorphic `record` state passed by `&Record<T>` / `&mut Record<T>`:**
   e.g. `record RingCursor<N> { head: N, len: N, cap: N }`,
   `record PairSlot<K, V> { key: K, val: V }`, or a stateful container record
   holding metadata fields alongside buffer slices, passed to generic `owned fn`
   methods and monomorphized into typed `#[repr(C)]` Rust structs in
   `crates/linked/generated/owned.rs`.
2. **Polymorphic `owned fn`s instantiated at `PackedRepr` types:**
   e.g. `poly_first_some<T>` or `segtree_poly_query` instantiated at
   `Option<NonZero64>` or `Fin(n)`, ensuring `intern_ty`, `WordRepr`/`PackedRepr`
   lookup, `Default`/`Cmp`, and `owned::abi` metadata compose cleanly through
   monomorphization.

## Why this matters

This is the bridge from polymorphic *functions over flat slices* (`SegTree`,
`Eytzinger`) to genuinely reusable polymorphic *data structures* (`RingBuffer<T>`,
`SlotMap<T>`, `RobinHood<K, V>`, `IndexedHeap<K>` over `Hash<K> + DecEq<K>` or
`Cmp<K>`).

## Done when

- A generic `record` with type parameters (e.g. `PairSlot<K, V>` or
  `RingCursor<N>`) and generic `owned fn`s operating on `&Record<...>` /
  `&mut Record<...>` monomorphize, pass `SpecTotal`, and link into
  `crates/linked` with typed Rust structs.
- A polymorphic `owned fn` instantiated at a `PackedRepr` type (e.g.
  `Option<NonZero64>`) reflects, places, certifies, and runs live on x86-64.

## Related

- `lib/lang/ownership/owned.hthr` (`intern_ty`, `abi_decls`, `open_params_spec`)
- `lib/native/data/linked_abi_demo.hthr`
- `lib/native/data/poly_data_native.hthr`
- [[owned-packed-records-and-enums-in-buffers]]
