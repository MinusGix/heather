---
title: Unfolding equations for a lexicographic measure
status: closed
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

## Log

- 2026-12-02: Built (docs/language/recursion/decreases-unfolding-design.md §9; `crates/elab/src/measure_lex.rs`). The lexicographic family was reshaped so the existing body walk (`Respell`) applies: `f#body(c̄, g, x̄, hc)` takes the recursion as one function over bound components, with `f#mono_i` carrying each obligation to them; the decision is one declaration per component (`f#lexcall_i`), and `f#gc(x̄)` names the recursion `f(x̄)` gives its body. Generated: `f#ext` (the walk), `f#lexext_i` (the decision is extensional in the ihs), `f#rel_i` (bound irrelevance per level, nested induction), `f#irr_i` (`f#gc(x̄, ȳ, o) = f(ȳ)`), and `f_unfold` with `f#irr1` at its leaves. Nested self-calls are hoisted into `let`s before lowering (`measure::hoist_nested_calls`), and `Respell::let_of_call` substitutes a leaf's obligation `let` that reads the hoisted variable. Ackermann: `ack_unfold` exists, `ack(1, n) = n + 2` is proved by induction with it, and Ackermann with no `decreases` is inferred at `(m, n)`. Probes in `lib/_tests/std/core/lexicographic_measures_tests.hthr` and `crates/elab/tests/termination_measures.rs`.
