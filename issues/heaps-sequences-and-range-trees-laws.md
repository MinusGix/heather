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
left most of their theorems behind. In a random sample of twenty public
theorems, thirteen are gone, and the others are there or follow in one line.

| File in `lib/std/data` | Proved today | In the old file and not here |
|---|---|---|
| `heap/min_heap.hthr` | sizes | the first element is in the heap and is at most every other one; what is in the heap after a merge |
| `heap/indexed_heap.hthr` (change a key inside the heap) | small facts and examples | the heap stays valid; the first element is the smallest; lookup after each operation |
| `heap/deque.hthr` | what the list is after a push and after reversing | the same after a pop; reading a position |
| `list/window.hthr` (a part of a list, from `start` to `end`) | reading back what was written; the length | element `i` of a window; an element before or after what was written; a window of a window; splitting a list at `i` |
| `list/skew.hthr` (list with fast lookup) | what the list is after building and adding | lookup gives the right element; update, drop and map |
| `vec/trail_array.hthr` (array with undo) | undoing one block of changes | undoing several; what a lookup gives after undoing |
| `tree/fenwick.hthr` (sums over a range) | sums are right for a tree built from a list | they are still right after `fenwick_add`; finding a position by its sum |
| `tree/seg_tree.hthr` | queries and updates are right | the first position that passes a test |
| `set/sparse.hthr` | single facts | membership after insert and after remove |

**Windows first.** Proofs about buffers use them all the time. 115 old files
imported `list_window.hthr`, most of them about machine code. `by ground` can't prove
the first law yet:

```heather
theorem t<A>(xs: List<A>, s, n, i: Nat, h: i < n):
    nth(window(xs, s, s + n), i) == nth(xs, s + i) { by ground }
```

**What lost its heap.** `graph/dijkstra.hthr` is proved right, and finds the next
vertex by looking through the whole list of candidates. The old one used the
indexed heap. `lib/std/sys/regalloc.hthr` proves that no two values share a register at
the same time, and has lost two theorems: nothing is spilled when at most `k`
values live at once (`regalloc_zero_spills_of_pressure_le_k`), and the check with an
interval tree accepts exactly the right answers.

## How to divide it

1. `list/window.hthr`: a day or two, and everybody uses it.
2. `heap/`, then `graph/dijkstra.hthr`. The indexed heap also needs its arrays back:
   [[data-structures-stored-in-lists]].
3. `list/skew.hthr`, `heap/deque.hthr`, `vec/trail_array.hthr`.
4. `tree/fenwick.hthr` and `tree/seg_tree.hthr`: `fenwick_add` keeps the tree right.

`regalloc` waits for the interval tree.

## Done when

For each structure, one theorem per operation says what its list, set or bag is
afterwards, and the two heaps prove that `peek` gives the smallest element.

Old files: `git show legacy-final-2026-12:lib/std/data/min_heap.hthr`, and
`indexed_heap.hthr`, `deque.hthr`, `skew_list.hthr`, `trail_array.hthr`,
`fenwick.hthr`, `sparse_set.hthr` in the same folder.

Search trees and maps are [[search-trees-and-maps-laws]].
