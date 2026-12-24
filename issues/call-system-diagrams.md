---
title: Compare two programs that make system calls, step by step
status: open
labels: [relation,semantics,itree]
area: mathematics
milestone: [nc-programs]
created: 2026-11-10
updated: 2026-12-24
---

A program that asks the outside world for things ("write these bytes", "read up to
512") can be described by what it does for every possible answer.
`lib/std/codata/itree/call_system.hthr` has that: a `CallSystem`, `Holds` (every
run of it satisfies a claim), `Refines`, and `refines_trans`.

To prove that a compiled program does what the source says, one compares two
such systems step by step. For systems without answers the library has the
theorems (the diagrams that keep the trace, in
`lib/std/core/relation/labelled.hthr`). For systems with calls and answers it has
none.

## What is needed

- A diagram between two call systems: silent steps may take any number of
  steps on the other side, an ending is matched by an ending, a call by the
  same call, and then every answer leads to related states again.
- The theorem that `Holds` goes from the source to the target through it, and so
  `Refines`.
- A way to see a call system as a labelled system (the label is the call with
  its answer), so that the existing diagrams apply where that is enough.

## When

With the first compiled programs that make system calls
([[static-linux-programs]]). Until then a small example with two hand-written
systems is enough to test the statements.

The text before the move to K1: `git show legacy-final-2026-12:issues/call-system-diagrams.md`.
