---
title: "CoTree::rec and Program::rec refine each other"
status: open
labels: [coinduction,itree,native]
area: interaction-trees
created: 2026-10-31
updated: 2026-12-24
---

There are two ways to run a recursive tree: `CoTree::rec` (`lib/std/codata/coitree/rec.hthr`) may run forever, and `Program::rec` (`lib/std/codata/itree`) is a family of finite trees, one for each amount of fuel. No theorem says that they agree. For loops it is proved: `CoTree::iter_refines` and `CoTree::iter_refined` in `lib/std/codata/coitree/bridge.hthr`.

## Wanted

`CoTree::rec_refines` and `CoTree::rec_refined`: for a finite `body`, `CoTree::program(CoTree::rec(D, E, of_tree ∘ body, d))` and `Program::rec(D, E, body, d)` refine each other.

- The finite side makes one layer of calls for each unit of fuel. The coinductive side is a loop over the pending tree, and here its state is a `CallStack`.
- From depth to fuel, the proof reads the pending tree's binds through `CoTree::bind_traces`. The other direction needs its hypothesis named as a type, as `CoTree::IterFrom` is for loops.
- `StackSync` in `rec.hthr`, which steps two call stacks together, is probably the piece to start from.

Nobody needs it yet. Take it with the first compiled function that recurses outside tail position and may not stop ([[partial-functions-coinductive]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/coitree-rec-program-bridge.md`.
