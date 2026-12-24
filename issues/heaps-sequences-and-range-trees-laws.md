---
title: Heaps, queues and range trees with their laws
status: open
labels: [library, data, lost-in-cutover]
area: mathematics
created: 2026-12-24
updated: 2026-12-24
---

A priority queue is only useful if "smallest" is proved. `lib/std/data` has
heaps, queues and trees for sums over a range, but the move to the new checker
left most of their theorems behind.

| File in `lib/std/data` | Proved today | In the old file and not here |
|---|---|---|
| `heap/min_heap.hthr` | sizes | the first element is in the heap and is at most every other one; what is in the heap after a merge |
| `heap/indexed_heap.hthr` (change a key inside the heap) | small facts and examples | the heap stays valid; the first element is the smallest; lookup after each operation |
| `heap/deque.hthr` | what the list is after a push and after reversing | the same after a pop; reading a position |
| `list/skew.hthr` (list with fast lookup) | what the list is after building and adding | lookup gives the right element; update, drop and map |
| `vec/trail_array.hthr` (array with undo) | undoing one block of changes | undoing several; what a lookup gives after undoing |
| `tree/fenwick.hthr` (sums over a range) | sums are right for a tree built from a list | they are still right after `fenwick_add`; finding a position by its sum |
| `tree/seg_tree.hthr` | queries and updates are right | the first position that passes a test |
| `set/sparse.hthr` | single facts | membership after insert and after remove |

The table comes from comparing the theorems by name and reading the new files.
A theorem may exist under another name, so look before proving.

## Done when

For each structure, one theorem per operation says what its list, set or bag is
afterwards, and the two heaps prove that `peek` gives the smallest element.

Old files: `git show legacy-final-2026-12:lib/std/data/min_heap.hthr`, and
`indexed_heap.hthr`, `deque.hthr`, `skew_list.hthr`, `trail_array.hthr`,
`fenwick.hthr`, `sparse_set.hthr` in the same folder.

Search trees and maps are [[search-trees-and-maps-laws]].
