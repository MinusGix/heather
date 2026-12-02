---
title: Unfolding equations for a lexicographic measure
status: open
labels: [elaboration,termination,proofs]
area: language
created: 2026-12-02
updated: 2026-12-02
---

A function by a lexicographic measure ([[lexicographic-measures]], docs/language/recursion/termination-measures-design.md §9) gets no unfolding companions: `measure::companions` declines it, so `f_unfold`, `f#ext` and `f#irrel` do not exist and the function does not unfold at symbolic arguments. Proving anything about Ackermann by induction needs this.

What it takes: §1's companions prove the recursion's bound irrelevant (`f#irrel`) and the step's extensionality (`f#ext`) by induction on the one bound, and `f_unfold` from them (docs/language/recursion/decreases-unfolding-design.md). A lexicographic family has one bound per component, nested (`f#rec_i`), and each self-call goes through `f#lexcall`'s decision, so irrelevance is an induction on the bounds in order, and the unfolding walk's leaf at a self-call is `f#lexcall(…) = f(ȳ)`, by cases on the same decisions.

It also unblocks inference: a lexicographic candidate is taken at a shape the planner calls misplaced (Ackermann's, an inner `match` under an outer one whose parameter the calls change) only with its `f_unfold` (design §8), so today such a function needs its `decreases` written.

## Done when

`ack_unfold` exists and a theorem about Ackermann at a symbolic argument cites it; Ackermann with no `decreases` is inferred at `(m, n)`.
