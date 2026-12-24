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
most theorems didn't. A user who stored a value in the balanced tree couldn't
prove what a later lookup gives (`SummaryMap::get_insert` says it now, and the old tree is deleted):

```heather
theorem t<V>(t: WBTree<Nat, V>, k: Nat, v: V):
    wb_lookup(wb_nat_order(), wb_insert(wb_nat_order(), t, k, v), k) == Some(v) { by ground }
// couldn't be proved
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
| `tree/wbtree.hthr` (balanced tree) | **replaced** by `tree/tree_map.hthr`: `TreeMap` carries its proofs, and has the lookup laws, the entries in order, that it is balanced and not deep. The old file is deleted | last entry, splitting at a key, union and the others, `map`, `filter` |
| `map/patricia.hthr` (trie on numbers), `map/byte_trie.hthr` (trie on bytes) | **replaced** by `map/trie_map.hthr`: `TrieMap` has keys of every type that can be written as bits, and carries its proofs. The lookup laws, `merge`, `intersect` and `difference`, the size, and that two maps with the same values are equal. `map/prefix.hthr`: the keys that begin with a list, and the longest stored one | nodes that skip a stretch without branches |
| `tree/bit_tree.hthr` (set of numbers) | **done**: `BitTree` carries its proof and has as many levels as it needs, where the old one stopped at 4,096. What is in it after `insert` and `remove`, and what `next_ge`, `prev_le`, `min` and `max` answer | the count, union, intersection and difference |
| `tree/interval_tree.hthr` | **done**: a `SummaryMap` with intervals as keys, so with all laws of `TreeMap`, `remove` too. `overlapping` gives exactly the stored intervals that overlap, in order, and `any_overlapping` finds one if there is one | how many steps a search takes |
| `hash/robin_hood.hthr` (hash table) | a hit means the entry is stored, for a table that satisfies the invariant | the lookup laws after set and remove, that they keep the invariant, the size |
| `tree/eytzinger.hthr` (search in a sorted list) | **done**: `at_least` finds the smallest item that isn't below `x`, for every type with an order, and `Eytzinger::of` takes any list | the search on words that the old compiler made, with the place it finds |
| `tree/static_btree.hthr` (the same, with 8 items in a node) | **deleted**: it answers the same question as `eytzinger`, had no user, and is only worth its longer proof once the compiler can compare 8 numbers at once | |

`map/nat_map.hthr` has the lookup laws, and the e-graph and the congruence closure use
it. It finds the path of `k` by counting up to `k`, where `TrieMap` halves it.
`map/assoc.hthr` is gone: `List::lookup`, `put` and `without` in `lib/std/finite/entries.hthr`
and `tree/around.hthr` have all of its laws.

An old map carried the proof that it is well formed, so its laws needed no
premise. A new one asks the caller for it (`WBCached(o, t)`, `RHInvariant(m)`).
Minus decided that the type carries the proof, for all of them. `TreeMap` shows the
form: `to_map` says which `FinMap` it is, and the laws have the names that they have
there (`get_insert`, `get_remove`, `to_map_insert`). The old versions of the tries worked with
`u64` and bytes, and the new ones take a `Nat`.

Hash tables come with their storage: [[data-structures-stored-in-lists]].

## How to divide it

Three people can work side by side:

1. ~~`tree/wbtree.hthr` and `tree/interval_tree.hthr`, which is built on it.~~ Done.
2. `map/`: `patricia`, `byte_trie`, `assoc`. First lookup after `remove`, then
   union.
3. ~~`tree/bit_tree.hthr` and `tree/eytzinger.hthr`: what `min`, `next_ge` and
   `at_least` answer.~~ Done.

## Done when

Each map has the lookup laws for set and remove, each ordered one has the law
about its list, and each search is proved right. The old proofs show the way:

```
git show legacy-final-2026-12:lib/std/data/wbtree.hthr
git show legacy-final-2026-12:lib/std/data/patricia_map.hthr
git show legacy-final-2026-12:lib/std/data/robin_hood.hthr
```

One class that all maps share is [[view-class-and-syntax]]. Heaps and
sequences are [[heaps-sequences-and-range-trees-laws]].

## Log

- 2026-12-24: `lib/std/data/tree/tree_map.hthr` is done. The interval tree keeps the largest end below each node, which turning a branch has to compute again. So it needs the tree of
  `balanced.hthr` with a value at each node that is made from the ones below, or its own copy. Then `wbtree.hthr` can go.
- 2026-12-24: `lib/std/data/map/trie_map.hthr` is done, and the two old tries are deleted. A key alone in its part of the trie still has a node for each bit, where the Patricia trie had one.
  A node for a stretch without branches would save that, and only `trie.hthr` would change. `nat_map.hthr` can become a `TrieMap<ℕ, A>` when its users don't build `MNode` themselves
  (`uf/cc/core.hthr`, `uf/cc/index.hthr` and `vec/array_dense.hthr` do).
- 2026-12-24: The interval tree is done and `wbtree.hthr` is deleted. The nodes of `balanced.hthr` have a summary of what is below them, which a class says how to make: `SummaryMap<K, V, M>`. `TreeMap<K, V>` is the one where it is
  nothing (`Unit`), and an interval tree keeps where the last interval ends. A map that answers "how many keys are below `k`" or "the sum of the values between two keys" needs only another instance and its search.
  The register allocator uses the tree, and `verify_reg_iff` in `lib/std/sys/regalloc.hthr` says that its check is right.
