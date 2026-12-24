---
title: Say what a data structure holds, and what an algorithm on graphs finds
reviewed: 2026-12-24
milestone: math-finite
---
## Done when
A search tree is proved right by one sentence, that it holds the same finite map as before with one entry more. The optimizer proves a pass with the dominators and live variables of `std::graph`.

## Evidence
`import std::finite;` gives multisets, finite sets and finite maps. Two of them are equal as soon as they hold the same things. [Examples](../lib/std/finite/examples.hthr): insertion sort keeps the multiset of a list, and inserting into a tree is inserting into its map.

`import std::graph;` gives graphs with paths, search, components, dominators, loops and equations. [Examples](../lib/std/graph/examples.hthr): for a program with two nested loops, Heather computes which variables are live at each line, and a theorem says that these are exactly the ones whose value is still needed.

## Remaining
Nothing outside these two folders uses them yet. Dijkstra's and Kruskal's algorithms keep graphs of their own (question 202). Sets are written with words, `s.has(a) = true`, until question 200 is answered. The small kernel doesn't finish 80 of the proofs in the steps that the test allows, so these rest on the fast kernel alone ([[small-kernel-opens-structures-first]]).

## Resume
Take the first structure in `lib/std/data` and state its laws with `Multiset` or `FinMap`. Where a proof gets long, look at the issues listed in [[finite-maps-and-multisets]] first.

## Handoff
The READMEs of [finite](../lib/std/finite/README.md) and [graph](../lib/std/graph/README.md) say how to prove things, why equality is `=`, and which older files these replace. In a namespace of `lib/std/finite`, write `V: Type` and not only `V` while [[check-hangs-when-a-namespace-shares-a-type]] is open.
