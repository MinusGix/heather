---
title: Lexicographic termination measures: decreases (a, b, …)
status: closed
labels: [elaboration,termination,ergonomics]
area: language
created: 2026-12-02
updated: 2026-12-02
---

A `decreases` measure may be a tuple of `Nat`s ordered lexicographically, `decreases (m, n)`, for recursions no single `Nat` measure justifies (Ackermann, a counter that resets while another one drops). Asked for after [[measure-inference]]; the alternative, a `decreases` over a general well-founded order, is [[well-founded-order-combinators]].

## Done when

Ackermann checks with `decreases (m, n)` and computes by `refl`; a call that grows an earlier component is refused with the order stated; inference proposes lexicographic pairs.

## Log

- 2026-12-02: Built (docs/language/recursion/termination-measures-design.md §9; `measure::lower_lex`, `f#lexcall`, `measure::LEX_CLOSER` in `checking.rs`). One bound per component, nested; each call decides with `Nat::le_dec` which component decreased and calls that bound's ih, so closed arguments compute (`ack(2, 3) = 9` by `refl`). The obligation is `a' < a ∨ (a' <= a ∧ …)`, closed by trying each side with the measure closer (omega does not prove disjunctions) or by hand. Inference proposes lexicographic pairs after single, distance and sum measures (cap raised to 24). Not built: unfolding companions ([[lexicographic-unfolding]]), mutual groups and `depth` beside a lexicographic measure (refused). Probes: `lib/_tests/std/core/lexicographic_measures_tests.hthr`, `crates/elab/tests/termination_measures.rs`.
