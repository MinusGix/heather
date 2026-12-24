---
title: Run a chain of list functions as one loop
status: open
labels: [design,stdlib,runtime,compiler]
area: heather-in-heather
created: 2026-08-13
updated: 2026-12-24
milestone: [nc-optimizer]
---

**Decided (2026-08-13).** Heather gets no iterator that is an object with a
changing state and a `next`. Such an object has no induction, every lemma
carries its state, and equality becomes bisimulation. What programs and proofs
talk about is `List`. An "iterator" is a way for the compiler to run a chain of
list functions without building the lists between them. Infinite streams stay
out until a program needs one: `Nat → A` with `take` covers the usual cases.

`for x in xs` works on lists today, and `lib/native` compiles functions on lists
as loops over memory.

## What is open

1. **A chain as one loop.** `xs.filter(p).map(f).sum()` should become one loop with no
   list in memory. `docs/native/compiler-design.md` (section 9, Loops) has the theorem
   for it: a function that builds its result is related to a loop with the
   partial result.
2. **What the reader of a signature may expect.** Taking the element at `i` is
   cheap on a buffer and slow on a chain, and both are a `List`. Either the
   compiler says so where it happens, or there is a second type that converts
   for free and offers only what is cheap. Not decided.

## Done when

A chain of `filter`, `map` and a sum compiles to a loop without memory for lists, and
the second question has an answer written down.

The text before the move to K1: `git show legacy-final-2026-12:issues/iterators-as-list-repr.md`.
