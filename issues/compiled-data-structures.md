---
title: Library data structures as proved machine code
status: open
labels: [native, library, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

Someone writes a Rust or C program and wants a hash table or a heap with a proof. The previous toolchain had
about seventy such functions as proved machine code, linked into Rust and compared with Rust's own: two hash
tables (Swiss and Robin Hood), a sorted array search, Fenwick and segment trees, a B-tree, a heap whose keys
can be changed, a slot map, a ring buffer and a sparse set. The checker's own union-find and a part of its
arithmetic solver were there too.

Today the structures are ordinary library code (`lib/std/data/hash/swiss_table.hthr`,
`robin_hood.hthr`, `lib/std/data/tree/fenwick.hthr`, …) and nothing compiles them. The new compiler
takes functions on words and lists that don't call others. It compiles an in-place sort
(`lib/native/examples/sort.hthr`), without a proof that the result is sorted ([[sort-sorted-out-correct]]).

## What should happen

`docs/native/compiler-design.md` part E ends with an in-place sort, a hash table and a growable buffer. The sort is there.
After those, the rest is a good test of whether ordinary library code compiles well:

- One source for each structure. Before, each had a second version written for the compiler, and mostly
  examples to show that both agree. `docs/language/ownership-k1-design.md` has a hash table in the wanted style.
- A generic structure compiles for each type of key.
- Its laws are about the library's version ([[search-trees-and-maps-laws]]) and carry over to the bytes.
- The functions are in one object file ([[elf64-structured-image]]), with a comparison of their speed with
  Rust's ([[machine-code-speed-tools]]).

## Done when

A Rust program uses a compiled Swiss table from the library, with a theorem that a lookup gives the value
that was put in last, and its speed next to Rust's `HashMap` is known.

## Worth reusing

`git show legacy-final-2026-12:lib/native/data/swiss_native.hthr` and the other 16 files there. Expect little from their theorems:
most are examples of one or two elements, or say that a function always answers. The best laws were about a map of words with four slots:
it is the list of its pairs, before and after each operation, also when a removal shifts the others back
(`legacy-final-2026-12:lib/native/runtime/word_map_laws.hthr`). Then the lists of what was linked in
`legacy-final-2026-12:crates/linked/generated/OWNED.tsv`.
