---
title: The cheapest spanning forest as proved machine code
status: open
labels: [native,library,graphs]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

`g.spanning_forest()` in [std::graph::kruskal](../lib/std/graph/kruskal.hthr) says what the cheapest forest is, and has the proofs. It isn't a program for a processor: nodes are of any type, the edges are a finite
set, the weight is a function, and what is connected is found by going through the chosen edges. With numbers as nodes it should become machine code one day.

## Where it stands

**The algorithm itself is no obstacle.** [bench/programs/kruskal](../bench/programs/kruskal/kruskal.hthr) has it on lists of words, with a heapsort and a union-find that shortens its paths. The compiler takes it today
(tried on 2026-12-24). In [the race](../bench/README.md) it is as fast as gcc's code, and on 20,000 small random graphs its forest cost the same as that of Prim's algorithm, written in C.

These were questions before, and work:

| | |
| --- | --- |
| Sorting the edges | In place, with the cost in the upper half of a word and the edge's place in the lower one. A heapsort for any `<A: Compare>` is read at `u64` too, and is as fast as one written for words (2 to 4% behind gcc) |
| The union-find | A buffer of parents, changed on the way to the root |
| A buffer that nobody gets back | The parents are the caller's room, and the result doesn't mention them |
| A table with a proof | `struct Parents(k) { to: Buffer(u32, k), down: … }`, where no parent is larger than its child. Then the walk needs no test for places and no counter that ends it. It isn't faster: those tests cost next to nothing |

## What stands in the way

Of the program as one would like to write it:

1. **A list of roads.** `List<Road>` with `struct Road { cost: u32, a: u32, b: u32 }` is refused, so there are three lists. The same holds for `List<Pair<u32, u32>>`. [[owned-packed-records-followups]]
2. **Three words of results**, the chosen roads and how many they are. [[native-results-of-three-words]]
3. **Its own memory.** The caller has to lend the room for the parents and the keys. [[arena-handles-push-and-new-vec]]
4. **Nodes that are `ℕ`.** Nodes and costs are `u32`, and theorems about numbers don't apply as they are. [[runtime-nat-checked-arithmetic]]
5. **What a loop keeps true.** The program tests that parents are below `n`, though they always are. Without the test one writes a struct with a proof, about 40 lines for the union-find. [[loop-invariant-in-source-k1]]

Smaller ones on the way: [[native-reader-u32-and-bitvec-32]], [[loop-over-a-word-in-a-struct]], [[omega-cost-after-earlier-loops]], [[recursion-with-a-proof-parameter-runs-out-of-steps]].

Of the proof that both are the same, which nobody has started:

1. The heapsort sorts ([[sort-sorted-out-correct]] is the same question for insertion sort).
2. Two nodes have the same root in the buffer exactly if `f.label` gives them the same label for the chosen edges `f`. Shortening a path and joining two roots keep that.
3. So the loop picks what `List::take_new` picks. The theorems of `Link` are about lists of edges, in any order by cost, so they hold for it.

[edit_row_is.hthr](../lib/std/text/edit_row_is.hthr) is a proof of this kind for the edit distance, in 255 lines.

*What wouldn't help* is to make `spanning_forest` itself compile, with finite sets and functions in it. It says what is meant, and it's good at that.

## Done when

A function on a list of roads has machine code, and a theorem says that what it picks is a cheapest spanning forest of the graph with these roads.
