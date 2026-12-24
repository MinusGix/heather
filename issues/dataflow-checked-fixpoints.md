---
title: Let the optimizer know what holds in every round of a loop
status: open
labels: [lattice,native,analysis]
area: mathematics
milestone: [nc-optimizer]
created: 2026-11-09
updated: 2026-12-24
---

The optimizer in `lib/native/optimize` carries what it knows through a program: equal
forms of a value, and a range for each word. A new kind of knowledge is a `Property` and a
`Derivation`, and one theorem covers the walk through the code.

A test that holds in every round, such as `hi <= n`, is known in the loop (`holding.hthr` there). It is found only if
the loop has that test. A range or the zeros at the end of a word aren't known at the start of a round: `Graph::incoming`
gives the values of a round classes about which nothing is known.

## What is needed

- **Ranges that hold in every round**, without a test that says so. The way is there: the loop with facts takes any
  tests of a round's values, and needs no proof that they hold. So a range is one more guess, as `x <= 99`. What is
  missing is a plan that finds good ones.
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

The example is `lower_bound` in `lib/native/examples/buffers.hthr`: its loop tests `hi <= n` in each round, and that always holds. (`gcc -O2` keeps this test too.) Then: a bounds test inside a loop, implied by the loop's own test and the start value,
is gone from the machine code of an example in `lib/native/examples`, and the
second kind of knowledge needed only its local proofs.

The text before the move to K1: `git show legacy-final-2026-12:issues/dataflow-checked-fixpoints.md`.

## Log

- 2026-12-24: The mathematics is in `lib/std/graph/flow.hthr`, for any graph and any values with a join. `Flow::solution_of_step`: a guessed table is a solution if one step doesn't raise it.
  `Flow::along_le`: a solution covers every path. Which values are still needed is `lib/std/graph/live.hthr`, with `Code::has_live`. The walk through the code in `lib/native` isn't connected to it.
- 2026-12-24: Tests that hold in every round are known in the optimizer. The plan guesses them, the walk tries them, and one theorem holds for any guess: the new loop is only entered where the graph knows its
  facts, and elsewhere the ordinary loop goes on. `hi <= n` is gone from `lower_bound`, which `optimized.hthr` states. Section 9 of the design has the details. Open: ranges, and other kinds of knowledge than ranges.
