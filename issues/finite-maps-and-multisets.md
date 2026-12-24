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
- Bags (lists up to order) as a type, with union, counting, and the fold over
  them.
- `range_perm` in `big_operator.hthr` as a case of `fold_perm`.

## Done when

[[finite-linear-algebra]] can state a dot product over `Fin(n)` and prove it
linear with no sum lemma of its own.

<<<<<<< HEAD
## What it assumes from elsewhere

- **[[finite-types-and-enumeration]]** owns the class.
- **[[big-operator-semantics]]** owns the notation.

## Log

- 2026-11-11: First round, the multiset and finite-type folds.
  `lib/std/algebra/finite_fold.hthr`: over a commutative monoid the fold of
  a list respects `Perm` (`CommMonoidRel::fold_picks`, `fold_perm`,
  `fold_map_perm`), so it is a function of the multiset;
  `MonoidRel::over(op, f)` is the fold over a finite type, equal along every
  duplicate-free complete list (`over_enumeration`), with `over_cong`,
  `over_unit`, `over_op`, reindexing along a bijection of finite types
  (`over_reindex`), the instances' decompositions (`over_fin` = the range
  fold, `over_option`, `over_or`, `over_pair`), Fubini (`over_swap`) and a
  semiring's factor (`Semiring::mul_over_l`, `over_mul_r`). `perm.hthr`
  gains `picks_map` and `perm_map`, `fin.hthr` `Fin::to_nat` with its bound,
  `fintype.hthr` the pointwise comparison of functions out of a finite type
  (`Fintype::agree`, `Agree` for `decide`). The multiset's complete
  invariant was already there (`List::perm_iff_occurrences`). Probes in
  `lib/_tests/std/algebra/finite_fold_tests.hthr` state a dot product over
  `Fin(n)` with additivity and homogeneity from these laws alone, which is
  the second half of "done when".

  Remaining: the finite map interface with `NatMap` and a list-backed
  instance, tabulation and lookup as inverses, and `big_operator.hthr`'s
  `range_perm` re-derived from `fold_perm` (it is still the Fubini and
  Kronecker-delta proof; the route is `over_fin` then `over_reindex` at
  `Fin(n)`, which needs the bijection of `Nat` below `n` carried to
  `Fin(n)`: a `Fin::of_nat` with its round trips).

- 2026-11-11: Second round, the list-backed map and tabulation.
  `lib/std/data/assoc.hthr`: a `List<Pair<K, V>>` read from the front at a
  key type with `DecEq` (`assoc_get`, `assoc_set`, `assoc_remove`,
  `assoc_keys`), the point laws under `nat_map.hthr`'s names
  (`assoc_get_set_same`, `assoc_get_set_other`) with removal's two, what
  the keys say (`assoc_get_absent`, `assoc_get_present`, `assoc_get_row`),
  and a function out of a finite type as a table: `Fintype::tabulate`,
  `tabulate_get`, and `assoc_fn` with both round trips. Probes in
  `lib/_tests/std/data/assoc_tests.hthr`.

  Remaining: one interface class over `NatMap` and the association list
  (a class shape, so Minus's call; asked in the thread), and `range_perm`
  re-derived from `fold_perm`.
- 2026-12-24: `lib/std/finite` has multisets, finite sets and finite maps with canonical forms, so equal contents give equal values, and `s.sum(f)` over each of them for any commutative `+`. See its README for how equality was chosen, and for which older files it should replace. Still open here: one interface over `NatMap` and the lists, and `range_perm` from the fold.
=======
The text before the move to K1: `git show legacy-final-2026-12:issues/finite-maps-and-multisets.md`.
>>>>>>> origin/master
- 2026-12-24: `lib/std/graph` is built on these sets: paths, search, components, dominators, loops, and equations over a graph. What still stands in the way when one writes such files:
  [[check-hangs-when-a-namespace-shares-a-type]], [[rw-refuses-a-variable-of-the-goal]], [[ground-takes-data-for-proofs]], [[ring-in-a-commutative-monoid]], [[have-statement-with-an-arrow]],
  [[ground-opens-a-call-that-a-fact-names]], [[rw-in-an-applied-function]], [[fmt-indents-two-things-wrongly]], [[rw-misses-a-list-under-less-than]],
  [[goal-after-a-match-on-two-propositions]], [[implicit-field-in-an-indexed-type]].
