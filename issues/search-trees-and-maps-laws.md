---
title: Search trees, tries and hash tables with their lookup laws
status: open
labels: [library, data, lost-in-cutover]
area: mathematics
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/data` has balanced trees, tries, a hash table and interval trees. When
they were moved to the new checker, the functions came over in a short form and
most theorems didn't. A user who stores a value in the balanced tree can't
prove what a later lookup gives:

```heather
theorem t<V>(t: WBTree<Nat, V>, k: Nat, v: V):
    wb_lookup(wb_nat_order(), wb_insert(wb_nat_order(), t, k, v), k) == Some(v) { by ground }
// can't prove
```

The numbers of theorems fell from 915 to 136 for the trees and from 460 to 54
for the maps. That overstates the loss: the old files stated many laws three or
four times (`has`, `get`, `lookup`, `at`). In a random sample of ten public
theorems each, four of the tree ones and six of the map ones are really gone.
`by ground`, `by grind` and `by simp` prove none of the missing ones below.

What a user reaches for first is one law, for any two keys: after
`set(m, k, v)`, looking up `k` gives `v`, and looking up any other key gives
what it gave before. Then the same for `remove`, and that `to_list` is sorted.

| File in `lib/std/data` | Proved today | In the old file and not here |
|---|---|---|
| `tree/wbtree.hthr` (balanced tree) | lookup in an empty tree and in a tree of one entry; sizes; the entries after an insert | the lookup laws; `remove`, splitting at a key, smallest and largest entry, `map`, `filter`; the order |
| `map/patricia.hthr` (trie on numbers) | lookup of the key just set | lookup of other keys, laws for `remove`; union, intersection and difference; the sorted list |
| `map/byte_trie.hthr` (trie on bytes) | the laws for set, remove and subtrie | the longest stored prefix, union and the others, the list of keys |
| `tree/bit_tree.hthr` (set of numbers) | insert and union | remove, smallest and largest, next and previous member, count, the sorted list |
| `tree/interval_tree.hthr` | one interval, and an example | `remove`; "some stored interval overlaps this one" and "covers this point" are answered correctly |
| `hash/robin_hood.hthr` (hash table) | a hit means the entry is stored, for a table that satisfies the invariant | the lookup laws after set and remove, that they keep the invariant, the size |
| `tree/eytzinger.hthr`, `tree/static_btree.hthr` (search in a sorted array) | the length of the layout, and examples | the search finds the right position |

`map/nat_map.hthr` has the lookup laws, and shows the form that the others should
take. `map/assoc.hthr` lacks two: removing `k` leaves the other keys alone, and
what a lookup finds is in the list.

An old map carried the proof that it is well formed, so its laws needed no
premise. A new one asks the caller for it (`WBCached(o, t)`, `RHInvariant(m)`).
Decide this once for all of them. The old versions of the tries worked with
`u64` and bytes, and the new ones take a `Nat`.

Hash tables come with their storage: [[data-structures-stored-in-lists]].

## How to divide it

Three people can work side by side:

1. `tree/wbtree.hthr` and `tree/interval_tree.hthr`, which is built on it. First
   lookup after insert and after remove, for any ordered key.
2. `map/`: `patricia`, `byte_trie`, `assoc`. First lookup after `remove`, then
   union.
3. `tree/bit_tree.hthr`, `tree/eytzinger.hthr`, `tree/static_btree.hthr`: what `min`,
   `next_ge` and `lower_bound` answer.

## Done when

Each map has the lookup laws for set and remove, each ordered one has the law
about its list, and each search is proved right. The old proofs show the way:

```
git show legacy-final-2026-12:lib/std/data/wbtree.hthr
git show legacy-final-2026-12:lib/std/data/patricia_map.hthr
git show legacy-final-2026-12:lib/std/data/robin_hood.hthr
git show legacy-final-2026-12:lib/std/data/interval_tree.hthr
```

One class that all maps share is [[view-class-and-syntax]]. Heaps and
sequences are [[heaps-sequences-and-range-trees-laws]].
