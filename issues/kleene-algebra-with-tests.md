---
title: "Kleene algebra with tests: the class, the relational model, and equivalence of structured control flow"
status: open
labels: [stdlib,mathematics,algebra,automata,passes]
area: mathematics
milestone: [math-formal-languages]
blocked-by: [regular-languages-by-derivatives]
created: 2026-11-10
updated: 2026-12-24
---

Kleene algebra with tests is the algebra of "first this, then that", "one or the
other", "again and again", and yes/no tests. Many facts about control flow are
equations in it: unrolling a loop once, or removing a branch whose test is
known. It has a decision procedure, so such facts could be proved by a tactic
instead of by induction on runs.

The library has none of it. It has one model, relations with `Star`, in
`lib/std/core/relation/transition.hthr`.

## What is needed

- The classes: an algebra with sum, product and star, and one with tests, on the
  semiring classes that exist. The usual consequences: sliding, denesting,
  bisimulation.
- Two models: relations with `Star`, and regular languages
  ([[regular-languages-by-derivatives]]).
- Later, a tactic that decides equations by automata.

## Done when

One change of control flow in the compiler's code tree (`lib/native/code.hthr`),
such as unrolling a loop, is proved by an equation of this algebra, and the proof
is shorter than the direct one. If it isn't shorter, close this issue with that
finding.

Take it up when a pass that changes control flow is next.
`docs/native/compiler-design.md` section 9 plans those by relating the states of two
loops, which may be enough.

The text before the move to K1: `git show legacy-final-2026-12:issues/kleene-algebra-with-tests.md`.
