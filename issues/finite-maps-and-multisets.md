---
title: Finite maps, bags, and sums over them
status: open
labels: [stdlib, mathematics, finite, lost-in-cutover]
area: mathematics
milestone: [math-finite]
created: 2026-11-10
updated: 2026-12-24
---

Sums, counting and tables run over finite things: a list whose order doesn't
matter, a finite type, a map with finitely many keys. The library has parts of
this and no common interface.

What is there: folds that don't depend on order (`fold_perm`, `over_reindex`,
`over_swap` in `lib/std/algebra/finite_fold.hthr`), "same list up to order"
with its test by counting (`perm_iff_occurrences` in `lib/std/core/perm.hthr`),
`Fintype`, and two maps, `NatMap` (`lib/std/data/map/nat_map.hthr`) and a list
of pairs (`assoc.hthr`).

## What the old library had and this one doesn't

- A constant factor moves into and out of a sum: `Semiring::mul_over_l`,
  `over_mul_r`, `mul_range_l`, `range_mul_r`, `range_mul_range` (a product of two
  sums) and `range_cauchy`. Without them a dot product isn't linear.
- A function out of a finite type as a table, with "look up what you stored"
  in both directions: `Fintype::tabulate_get`, `assoc_fn_tabulate`,
  `tabulate_assoc_fn`.
- Lookup in the list of pairs after removing another key, and what a missing
  or present key says (`assoc_get_remove_other`, `assoc_get_absent`,
  `assoc_get_present`).

Old files: `git show legacy-final-2026-12:lib/std/algebra/finite_fold.hthr`,
`…/big_operator.hthr` and `…/lib/std/data/assoc.hthr`.

## What was never built

- One class for finite maps, with `NatMap`, the list of pairs and the maps of
  [[search-trees-and-maps-laws]] as instances. This is a class shape, so Minus
  decides.
- `range_perm` in `big_operator.hthr` as a case of `fold_perm`.

## Done when

[[finite-linear-algebra]] can state a dot product over `Fin(n)` and prove it
linear with no sum lemma of its own.

The text before the move to K1: `git show legacy-final-2026-12:issues/finite-maps-and-multisets.md`.

## Log

- 2026-12-24: `lib/std/finite` has bags (`Multiset`), finite sets and finite maps with canonical forms, so equal contents give equal values, and `s.sum(f)` over each of them for any commutative `+`.
  Its README says how equality was chosen, and which older files it should replace. Still open here: one class for the different maps, and `range_perm` from the fold.
- 2026-12-24: `lib/std/graph` is built on these sets: paths, search, components, dominators, loops, and equations over a graph. What still stands in the way when one writes such files:
  [[check-hangs-when-a-namespace-shares-a-type]], [[rw-refuses-a-variable-of-the-goal]], [[ground-takes-data-for-proofs]], [[ring-in-a-commutative-monoid]], [[have-statement-with-an-arrow]],
  [[ground-opens-a-call-that-a-fact-names]], [[rw-in-an-applied-function]], [[fmt-indents-two-things-wrongly]], [[rw-misses-a-list-under-less-than]],
  [[goal-after-a-match-on-two-propositions]], [[implicit-field-in-an-indexed-type]], [[a-condition-that-refl-proves-runs-out-of-fuel]], [[small-kernel-opens-structures-first]].
