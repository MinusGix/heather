---
title: Containers behind one interface, each with its mathematical view
status: open
labels: [library, classes, tactics, ergonomics, feature, lost-in-cutover]
area: language
created: 2026-12-07
updated: 2026-12-24
---

A proof about a program that uses a hash table should not care that it is a
hash table. It should speak of a map, and hold for any other map. Two things
give that: classes for the operations that containers share, and for each
container its **view**, the plain mathematical thing it stands for.

Both exist in part, and nothing connects them any more.

- `lib/std/data/vec/view.hthr` has `View<A, V>` and the plain things to view
  as: `MapModel`, `SetModel`, `BagModel` with put, delete and union.
- `lib/std/data/store/collection_api.hthr` has 14 records, such as
  `CollectionLen` and `SeqRead`. Three containers use them. The old file had 23
  classes, and nearly every container had instances. Gone are the ones that
  were worth most: `Map`, `OrderedMap`, `MinQueue`, `QueuePop`, `HandleAlloc`,
  `OrderedSeq`, and those for containers of fixed size.
- The old classes marked the key and value types as results of the search
  (`class Lookup<C, out K, out V>`). So `m[k]` knew its type from `m` alone.
  The new ones are plain records that a caller passes by hand.

## The design to keep

1. A view goes from the concrete to the simple. No second abstract machine
   with a simulation proof for each container.
2. A view forgets only how things are stored. It keeps order and repeats:
   a ring buffer is a list, a heap is a bag, a bit set is `Nat → Bool`, a hash
   table is a function from keys to options.
3. Maps, sets and bags are compared key by key (`≈`), because two functions
   that agree everywhere are not `=`.
4. Capacity, free slots and stale keys stay outside the view.
5. Views are for proofs and are never compiled.

## What is needed

- The classes again, found by instance search, with `m[k]`, `for` and `x ∈ s`
  using them.
- The laws of the plain things themselves. `by ground` proves the ones about one
  key, such as "delete after put is delete", so few need a name.
- A tactic for membership in set expressions. `lib/std/data/set/solve.hthr` has the
  theorem, and nothing turns a goal into its input. `by ground` proves
  `x ∈ s ∪ t → x ∈ t ∪ s` for bit sets, and not a goal with an insertion and
  `x ≠ y`. The old `set_solve` did both.
- For each operation of a container one equation, such as
  `view(set(m, k, v)) ≈ put(view(m), k, v)`, that rewriting applies by itself.
  The usual laws of a map then follow once, for all of them.
- One class for finite maps over `NatMap`, the list of pairs, the trees and the
  hash table. This is a class shape, so Minus decides.

## Done when

One client is written against the map class and checked for a tree and for the
hash table, with no lemma about either in its proof.

Old files: `git show legacy-final-2026-12:lib/std/data/collection_api.hthr`
and `…/view.hthr`. Design: `docs/library/data-structures-api-design.md`. The
laws of each container are [[search-trees-and-maps-laws]] and
[[heaps-sequences-and-range-trees-laws]].

The text before the move to K1: `git show legacy-final-2026-12:issues/view-class-and-syntax.md`.
