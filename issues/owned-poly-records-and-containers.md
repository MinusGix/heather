---
title: "owned + linked: polymorphic `record` containers (`&Record<T>` / `&mut Record<T>`) and `PackedRepr` type parameters"
status: closed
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

- `lib/lang/ownership/owned.hthr` (`intern_ty`, `abi_decls`, `open_params_spec`, `reflect_mut_arm`, `reflect_whole_go`, `type_reprs`, `type_packed`)
- `lib/native/data/linked_abi_demo.hthr`
- `lib/native/data/poly_data_native.hthr`
- `lib/native/data/poly_containers_native.hthr`
- `lib/_tests/lang/ownership/owned_poly_records_tests.hthr`
- `crates/cli/src/owned.rs` (`format_abi_line`), `crates/cli/src/linked.rs` (`OwnedParam::Record`, `OwnedSignature::read`, `owned_rs`)
- [[owned-packed-records-and-enums-in-buffers]]

## Resolution (2026-12-14)

Closed with full reflection, ABI emission, certified x86-64 `.s` codegen, `crates/linked` safe Rust wrappers, and live x86-64 execution tests (zero-axiom, `--deny-axioms`):

- **`crates/elab/src/host.rs`**:
  - Fixed `unfold_request` to contract only the call's supplied arguments into leading `Term::Lam`s instead of calling unbounded `beta_head`, preserving leading `let` bindings inside unfolded polymorphic bodies so `owned.hthr` keeps `let`-sharing instead of duplicating reads/expressions across in-place mutations.
- **`lib/lang/ownership/owned.hthr`**:
  - Added `reflect_mut_arm` and wired branched polymorphic `&mut` calls in `reflect_whole_go` so polymorphic `owned fn`s with `>= 1` `&mut` parameters (including flat `#ret` return tuples for `>= 2` `&mut` params and arbitrarily nested `if`/`else if`/`match` branches) specialize cleanly into yielding `Join`s, evaluating the pure return value before in-place mutations (matching `reflect_leaf`).
  - Extended `abi_tag_of` with record field ABI encoding `[3, k, tag_0, aux_0, ..., tag_{k-1}, aux_{k-1}]` whenever a record parameter contains signed (`SInt`) or niche-packed (`Option<T>`) fields (preserving `[0, 0]` for plain unsigned records).
  - Extended `type_reprs` and `type_packed` to traverse single-constructor record fields so `::word_repr_*` and `::packed_repr_*` round-trip bridge theorems are published even when a `WordRepr`/`PackedRepr` type only appears inside a record parameter.
- **`crates/cli/src/owned.rs` & `crates/cli/src/linked.rs`**:
  - Updated `format_abi_line` to decode tag-`3` typed record ABI overlays (`# abi: (&mut {u64, i64}, i64) -> i64`).
  - Refined `OwnedParam::Record` from `Vec<u8>` to `Vec<WordAbi>` so `# abi:` overlays emit typed Rust struct fields (e.g. `pub f0: u64, pub f1: i64` for `PolyPairSlot<u64, SInt(64)>` and `#[repr(C, packed)]` for mixed-width `PolyPairSlot<u8, u64>`).
- **`lib/native/data/poly_containers_native.hthr` & `crates/linked/`**:
  - Added generic `PolyPairSlot<K, V>`, `PolyCursor<N>` (`PolyRingCursor = PolyCursor<u64>`), `poly_slot_{key,val,add}`, `poly_ring_push<T>`, niche-packed `Option<PolyNonZero64>`, and `poly_find_some<T>`, with polymorphic theorems proved once and 5 concrete certified exports (`poly_slot_read_u8_u64` 21B, `poly_slot_add_i64` 24B, `poly_ring_push_u64` 227B, `poly_ring_push_i64` 227B, `poly_opt_first_nz64` 75B), registered in `crates/linked/generated/OWNED.tsv`, exported in `crates/linked/generated/owned.rs`, and verified live on x86-64 in `crates/linked/tests/poly_linkage.rs` (10/10 passing).
- **`lib/_tests/lang/ownership/owned_poly_records_tests.hthr`**:
  - End-to-end tests covering polymorphic `&Record<...>` / `&mut Record<...>`, mixed widths, signed fields, records holding niche `PackedRepr` fields, lifted `while`/`for` loops, `::abi` metadata, `::word_repr_0`/`::packed_repr_0` bridges, `placed`, `lowers`, `runs`, and `meaning`.
