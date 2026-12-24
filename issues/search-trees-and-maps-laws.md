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
most theorems didn't. A user who stores a value in one of these maps can't
prove what a later lookup gives.

What a user reaches for first is one law, for any two keys: after
`set(m, k, v)`, looking up `k` gives `v`, and looking up any other key gives
what it gave before. Then the same for `remove`, and that `to_list` is sorted.

| File in `lib/std/data` | Proved today | In the old file and not here |
|---|---|---|
| `tree/wbtree.hthr` (balanced tree) | lookup in an empty tree and in a tree of one entry; sizes; the entries after an insert | the lookup laws; `remove`, splitting at a key, smallest and largest entry, `map`, `filter`; the order |
| `map/patricia.hthr` (trie on numbers) | lookup of the key just set | lookup of other keys, laws for `remove`; union, intersection and difference; the sorted list |
| `map/byte_trie.hthr` (trie on bytes) | the laws for set, remove and subtrie | the longest stored prefix, union and the others, the list of keys |
| `tree/bit_tree.hthr` (set of numbers) | insert and union | remove, smallest and largest, next and previous member, count, the sorted list |
| `tree/interval_tree.hthr` | one interval, and an example | "some stored interval overlaps this one" and "covers this point" are answered correctly |
| `hash/robin_hood.hthr` (hash table) | a hit means the entry is stored, for a table that satisfies the invariant | the lookup laws after set and remove, that they keep the invariant, the size |
| `tree/eytzinger.hthr`, `tree/static_btree.hthr` (search in a sorted array) | the length of the layout, and examples | the search finds the right position |

`map/nat_map.hthr` and `map/assoc.hthr` do have the lookup laws, and show the
form that the others should take.

The Swiss hash table lost its word functions too: eight control bytes in one `u64`,
matched against a tag with a few operations, with a proof that every match is
found (`git show legacy-final-2026-12:lib/std/data/swiss_swar.hthr`). Bring them back
with the compiled table, [[compiled-data-structures]].

The old versions also worked with any ordered key type, or with `u64`. Most
new ones take a `Nat`.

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
