---
title: One theorem for swapping independent actions
status: open
labels: [effects,native,traces]
area: mathematics
milestone: [none]
created: 2026-11-09
updated: 2026-12-23
---

An optimizer that moves a load over a store, or runs two calls in another
order, needs one theorem: actions that touch different things can be swapped,
and a list of actions that differs only by such swaps means the same. The
library has none. Each pass would have to prove its own swap.

## What is needed

- A relation that says two actions are independent, for example because the
  memory they touch is apart.
- Two lists of actions are equivalent when swapping independent neighbours
  leads from one to the other (Mazurkiewicz traces).
- Equivalent lists have the same effect on memory, and get the same answers
  from an outside world that treats the two resources separately
  ([[world-separable-frame]]).

Sets of addresses to state "apart" with exist: `lib/std/data/set/span.hthr`,
`lib/std/sys/machine/footprint_frame.hthr`. The optimizer of today moves loads
and stores by its own memory rules (`docs/native/compiler-design.md`, part C
and §13). `docs/surveys/native-mathematics-survey.md` §8 has the background.

## Done when

A pass that swaps two independent statements cites the theorem.

The text before the move to K1: `git show legacy-final-2026-12:issues/effect-independence.md`.
