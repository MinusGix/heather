---
title: Compile the library's hash table, ring buffer and other containers
status: open
labels: [native, library, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

The previous toolchain compiled about fifteen data structures to machine code: a hash
table that tests eight control bytes at once, a Robin Hood table, a ring
buffer, a slot map, an indexed heap, a Fenwick tree, a segment tree, a search
tree laid out for the cache, a sparse set and others. Theorems said that the
compiled functions do the same as the versions in the library.

Today the versions in the library are there (`lib/std/data/hash/swiss_table.hthr`,
`robin_hood.hthr`, `lib/std/data/vec/ring_buffer.hthr`, …), with no compiled
ones beside them. The word functions of the hash table, which match a tag in
eight bytes with a few operations, went too, with their theorems.

## What should happen

No second version. The library's own functions should be written so that the
compiler takes them, on `Buffer`s and words
(`docs/native/compiler-design.md`, and `docs/language/ownership-k1-design.md` for how
a caller lends its memory). Where the clear version is too slow, a fast one
stands beside it with a proof that they agree.

Order, simplest first:

1. The ring buffer and the Fenwick tree: fixed memory, one loop each.
2. The hash table with its word functions. `bv_decide` should prove those laws
   at 64 bits.
3. The rest, as programs ask for them.

Structures that grow need part E, with an allocator.

## Worth reusing

`git show legacy-final-2026-12:lib/native/data/swiss_native.hthr` and its sixteen
neighbours describe each layout in the first lines.
`git show legacy-final-2026-12:lib/std/data/swiss_swar.hthr` has the word functions and
their laws. `git show legacy-final-2026-12:lib/_tests/native/data_native_equiv_tests.hthr`
has the statements that the versions agree.

Laws about the library's versions are [[search-trees-and-maps-laws]] and
[[heaps-sequences-and-range-trees-laws]].
