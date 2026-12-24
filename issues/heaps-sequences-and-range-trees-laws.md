---
title: Heaps, queues and range trees with their laws
status: open
labels: [library, data, lost-in-cutover]
area: mathematics
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/data` has sequences and trees for sums over a range, but the move to the
new checker left most of their theorems behind. In a random sample of twenty public
theorems of the old files, heaps included, thirteen were gone.

| File in `lib/std/data` | Proved today | In the old file and not here |
|---|---|---|
| `tree/seg_tree.hthr` | queries and updates are right | the first position that passes a test |
| `set/sparse.hthr` | single facts | membership after insert and after remove |

**Windows are done** (2026-12-24, `lib/std/data/list/window.hthr`): `nth_window`, `nth_put_window` with `_before` and `_after`, `take_window` and `window_window`.
`List::put_window_at` and `put_window_out` in `lib/std/sys/machine/list_path.hthr` say the same about spans, and could use them. `by ground` finds none of it by itself.

**Fenwick trees are done** (2026-12-24, `lib/std/data/tree/fenwick.hthr`), for every commutative `+`. A tree is only its slots, and every list of slots is a right tree, so there is no
condition to keep. `prefix_add` and `prefix_add_other` say what `add` does to each sum, and `prefix_of` and `range_of` what the sums of a list are. Two things are missing: finding a position by
its sum, and a proof that `prefix` and `add` look at no more slots than `n` has binary digits.

**Two files are gone** (2026-12-24), since nothing used them:

- `list/skew.hthr`, a list with fast lookup. The law about its lookup was missing, and the old proof took 700 lines. [[env-lookup-depth]] wanted such a list for the environments of the kernel, and measuring showed no need.
- `vec/trail_array.hthr`, an array that logs old values so that a change can be undone. Values don't change in Heather, so a program that wants to go back keeps the value from before, and that takes no
  proof. A log pays off when an array is changed in place in memory. Then it belongs next to `lib/std/memory`, and the old one was on lists.

**The heaps are done** (2026-12-24, `lib/std/data/heap`). `MinHeap` holds items of
every ordered type and carries its proofs: `first` is the smallest item, `rest` has the
others, and taking all of them out sorts a list (`in_order_of`). `PriorityQueue` replaces
the indexed heap: the priority of a key can change. It is two tree maps, so an
operation takes a few steps in a tree and no arrays are needed. `Deque` says what is in
the queue after every operation.

**Dijkstra's algorithm is done** (2026-12-24). It uses `PriorityQueue` and works on
the graphs of `lib/std/graph`, for every type of nodes: `Weighted::get_distances` and
`no_distance` in `graph/shortest.hthr`. It finds distances and not the paths, which would
be the next thing to add.

**The register allocator is proved from the scan itself** (2026-12-24, `lib/std/sys/regalloc.hthr`).
Nothing goes to memory when at most `k` values live at once (`no_spill`), and so
never when any other choice of places does without (`spills_only_if_needed`). The
allocator has no second check at run time any more, which compared each value with all others.
What another allocator answers can be checked with `verify_reg`, and `verify_reg_iff` says that
this accepts exactly the right answers. The one in `lib/native/machine` could get the same theorem.

## How to divide it

1. ~~Dijkstra's algorithm with `PriorityQueue`.~~ Done.
2. `tree/seg_tree.hthr` and `set/sparse.hthr`.
3. ~~The theorem about spills in `regalloc`.~~ Done.

## Done when

For each structure, one theorem per operation says what its list, set or bag is
afterwards.

Old files: `git show legacy-final-2026-12:lib/std/data/sparse_set.hthr`, and `fenwick.hthr` (`lower_bound_prefix`),
`skew_list.hthr`, `trail_array.hthr` in the same folder.

Search trees and maps are [[search-trees-and-maps-laws]].
