---
title: Give the ring buffer, bit set, hash tables and indexed heap their storage back
status: closed
labels: [library, data, native, lost-in-cutover]
area: mathematics
created: 2026-12-24
updated: 2026-12-27
---

Seven data structures of `lib/std/data` have no storage any more. Where the old
version kept a list, the new one keeps a function:

```heather
struct RingBuffer<A> { read: Nat → A, capacity: Nat, size: Nat, … }
struct BitSet        { bits: Nat → Bool }
struct SwissTable    { view: Nat → Option<Nat>, size: Nat, … }
```

The same holds for `hash/robin_hood.hthr`, `hash/xor_filter.hthr`, `heap/indexed_heap.hthr`
and `set/sparse.hthr`.

So the laws of the ring buffer and the hash table look complete, and say little.
"Reading after writing" is proved of a function with one value changed. Nobody can
compile these, and each write makes the next read slower, since reading goes through
all the writes. The Swiss table says it itself, in `lib/std/data/README.md`: its
version with groups and tags is a separate model, and nothing connects the two.

The xor filter also shrank. Its fingerprints have one bit, not eight, so half of the
absent keys pass. The caller has to find the order in which keys are peeled off, which
the old one found by itself.

## What is needed

For each: the old storage (a list, with words or bytes where it had them), the
operations on it, and one theorem per operation that says what the plain view
becomes:

```
view(set(m, k, v)) = the view of m with k set to v
```

The function that is there now can stay as that view. Its laws are then the last step
of each proof.

Order:

1. `vec/ring_buffer.hthr` and `set/bitset.hthr`: small, and other files use the bit set
   only through its laws.
2. One hash table. Robin Hood is simpler: `rh_set` and `rh_remove` have no lookup laws
   today. The Swiss table also needs its word functions, which match a tag against
   eight control bytes in one `u64`.
3. `heap/priority_queue.hthr`, which Dijkstra's algorithm uses, in an array, and
   `set/sparse.hthr`.
4. `hash/xor_filter.hthr`.

The first can be done alone, and 2 to 4 side by side after it. Write them so that the
compiler can take them ([[compiled-data-structures]]).

## Done when

None of the seven stores a function, and the laws of today hold for the versions with
lists.

## Worth reusing

`git show legacy-final-2026-12:lib/std/data/ring_buffer.hthr`, and `bitset.hthr`,
`robin_hood.hthr`, `swiss_table.hthr`, `swiss_swar.hthr`, `indexed_heap.hthr`,
`sparse_set.hthr`, `xor_filter.hthr` beside it. All proofs are there, in the old syntax.

Other laws are [[search-trees-and-maps-laws]] and
[[heaps-sequences-and-range-trees-laws]].

## Log

- 2026-12-24: Item 2 has an answer in another place: [lib/std/memory](../lib/std/memory/README.md) has a hash table for any keys and values, stored in slots with marks, and `insert`, `remove` and `get` are proved to do what a finite map does. It isn't Robin Hood or a Swiss table, so those two still have no storage here. What stood in the way: [[two-buffers]], [[equation-of-a-function-with-proof-arguments]], [[compare-at-a-known-type]], [[rules-for-an-if-that-uses-its-test]], [[rw-leaves-a-place-whose-universe-is-open]].
- 2026-12-27: Restored concrete storage across all remaining structures and retired `override`:
  - `BitSet` backed by `List<u64>` (`lib/std/data/set/bitset.hthr`) and `RingBuffer<A>` backed by `List<A>` circular buffer (`lib/std/data/vec/ring_buffer.hthr`).
  - `SparseSet` backed by `List<ℕ>` `dense`/`sparse` with full `add_valid`/`add_other`/`remove_valid` (`lib/std/data/set/sparse.hthr`) and graph `Store<V>` backed by `List<Option<ℕ × V>>` (`lib/std/data/store/graph.hthr`).
  - `RobinHoodMap<V>` backed by `List<Option<ℕ × V>>` with capacity/lookup laws (`lib/std/data/hash/robin_hood.hthr`) and `XorFilter` upgraded to 8-bit `List<u8>` blocks with concrete hypergraph peeling + `backsub_sound` + `build_auto_no_false_negatives` (`lib/std/data/hash/xor_filter.hthr`).
  - `SwissTable` split into `lib/std/data/hash/swiss/{ctrl,probe,model}.hthr` + facade `swiss_table.hthr`, backed by packed 64-bit SWAR `CtrlWord` (`u64`) + `List<SwissEntry>` (`Probe::linear`), deriving all table laws directly from `commit_insert_spec`/`remove_spec`.
  - `PriorityQueue` was already tree-backed (`lib/std/data/heap/priority_queue.hthr`).
