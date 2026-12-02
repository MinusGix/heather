---
title: Infer termination measures (size, length, lexicographic) before asking for decreases
status: closed
labels: [elaboration,termination,ergonomics]
area: language
created: 2026-10-31
updated: 2026-12-02
---

Item 5, part 1, of the fundamental-improvements memo of 2026-10-31 (Claude Doc, https://claude.ai/artifact/Y2Jo9y9Mgd52QdguvaL43s): a recursive function needs no written `decreases`
when an ordinary measure works.

Try structural recursion first. If that fails, search the obvious measures:
an argument's size or length, then lexicographic combinations, as Lean's
`GuessLex` does. The obligations already default to `omega`
([[termination-measures]]), so the work is the search, plus a refusal that
lists the measures it tried.

## Done when

`gcd`, `merge` and the parser-shaped recursions in the library check with
their `decreases` clauses removed, and a negative control is refused with
the tried measures named.

## Log

- 2026-12-02: Built (docs/language/recursion/termination-measures-design.md §8; `crates/elab/src/measure_inference.rs`, `DeclarationsMut::infer_measure` in `declarations.rs`). A `fn` or `theorem` with no `decreases` whose self-call the structural lowering and recursion at the top both refuse is tried under each candidate measure, as a `decreases` the ordinary route checks: each explicit `Nat` parameter, a `List`'s `len()`, a word's `toNat()`, then the distance between two of one kind (`n - i`, `(n - i).toNat()`), then the sum of two (`xs.len() + ys.len()`), at most 16. Runs only where a refusal was coming, so nothing accepted before changes lowering. A shape the planner calls misplaced takes a measure only together with its `f_unfold`. The refusal keeps the structural message first and lists each measure tried with the obligation it could not prove; without `omega` in scope it says what to import. Probes: `lib/_tests/std/core/measure_inference_tests.hthr` (gcd, merge with `merge_unfold`, a count-up loop, the parser shape `runs`, a negative control) and the "inferred measures" section of `crates/elab/tests/termination_measures.rs`. Not built: lexicographic candidates — `decreases` takes one `Nat` and an unbounded lexicographic pair has no `Nat` flattening, so that waits on a `decreases` over a well-founded order ([[well-founded-order-combinators]]). Library `decreases` clauses are kept: written, they skip the search.
