---
title: Let the optimizer know what holds in every round of a loop
status: open
labels: [lattice,native,analysis]
area: mathematics
milestone: [nc-optimizer]
created: 2026-11-09
updated: 2026-12-24
---

The optimizer in `lib/native/knowledge.hthr` carries what it knows through a
program: a constant, how a value came about, which way a test went. A new kind of
knowledge is a record with a few local proofs, and one theorem covers the walk
through the code.

At a loop it forgets. The values at the head of a loop count as fresh, about
which nothing is known:

```
repeat(…) => … body(…, fresh_all(w, vs)(ts, k))
```

So `i <= n`, which holds in every round, isn't known in the body by this route.

## What is needed

- **Knowledge at the head of a loop.** Something outside the proof guesses what
  holds in every round. The check is that it holds at the start and that one
  round keeps it. The soundness proof is done once, in the walk.
- **Ranges and known bits of words** as the first kinds of knowledge that use
  it. A range must survive wrap-around: Navas, Schachte, Søndergaard and Stuckey,
  *Signedness-agnostic program analysis*, APLAS 2012. Known bits (each bit is 0,
  1 or unknown): Vishwanathan et al., CGO 2022. Uses: the test of an index, a
  shift by less than the width, a sum that can't overflow, an address with
  zeros at the end.
- **Which values are still needed**, the same thing backwards, for removing dead
  code.

The general theorems are in `lib/std/order/fixpoint.hthr` and `galois.hthr`
([[galois-connections-and-checked-fixpoints]]). `docs/native/compiler-design.md`
section 9 orders the sources of facts: context, analyses, theorems, `omega`.
Before building ranges, check how much `omega` finds there already.

## Done when

First find an example where such a test stays. Then: a bounds test inside a loop, implied by the loop's own test and the start value,
is gone from the machine code of an example in `lib/native/examples`, and the
second kind of knowledge needed only its local proofs.

The text before the move to K1: `git show legacy-final-2026-12:issues/dataflow-checked-fixpoints.md`.

## Log

- 2026-12-24: The mathematics is in `lib/std/graph/flow.hthr`, for any graph and any values with a join. `Flow::solution_of_step`: a guessed table is a solution if one step doesn't raise it.
  `Flow::along_le`: a solution covers every path. Which values are still needed is `lib/std/graph/live.hthr`, with `Code::has_live`. The walk through the code in `lib/native` isn't connected to it.
