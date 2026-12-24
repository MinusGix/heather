---
title: Undo, explanations and stale keys proved right
status: open
labels: [library, data, lost-in-cutover]
area: mathematics
created: 2026-12-24
updated: 2026-12-24
---

A solver merges things, notices a contradiction, explains it, and goes back.
The library has the structures for that and has lost most of the proofs that
they do it right.

- **E-graph** (`lib/std/data/egraph`): what is left. Merging and closing are
  proved sound. The choice of the cheapest term is proved only under conditions
  the caller has to supply. The search for a pattern, with its proof, is gone.

Done are the union-find with undo, explanations, a value per class and pairs
that must stay apart (`lib/std/data/uf`), the store with reused slots
(`store/store.hthr`, `sys/machine/store_path.hthr`), and congruence closure
(`uf/cc/closure.hthr`, `uf/cc/undo.hthr`). See the log.

Who would use it: search and equality tactics written in Heather, the
optimizer of the native compiler, which has an e-graph of its own, and heaps
with handles in the ownership design
(`docs/language/ownership-k1-design.md`).

## How to divide it

Only the e-graph is left. First decide whether the library and the native
optimizer should share one: `docs/native/compiler-design.md` says why the
optimizer doesn't use this one (its maps are too slow in the kernel).

**The first useful theorem:** `eg_extract` finds a cheapest term.

    theorem extract_minimum(g, w, i, x, h: eg_extract(g, w, i) = Some(x)): EgMinimum(g, w, i, x)
    theorem extract_none(g, w, i, h: eg_extract(g, w, i) = None): ∀ y, ¬EgTreeAt(g, w, y, eg_find(g, i))

for every graph that `eg_add`, `eg_union` and `eg_close` can build. Today
`eg_exact_minimum` has two premises, `EgCanonical` and `EgExactCosts`, and the
second one is the claim itself. With it `eg_run_exact` has no premise either, so
a whole search ends with a cheapest term. It takes three steps:

1. Every entry of the table is a term of its class, with its cost (`EgWitnesses`).
   Induction over the rounds.
2. After `d` rounds the table is at least as cheap as every term of depth `d`.
   Induction over the rounds again.
3. A cheapest term needs no more depth than there are classes. If a class comes
   twice on the way down, the inner term can take the place of the outer one,
   and costs no more. This is the large part: it cuts terms apart and puts them
   together again, in `ETerms`, which has a term and its neighbours in one type.

## Done when

For each structure, a theorem says what every operation does to the relation
or map it stands for, including undo, and every explanation is proved right.

Old files, all under `git show legacy-final-2026-12:lib/std/data/`:
`backtrack_union_find.hthr`, `diseq_union_find.hthr`,
`annotated_union_find.hthr`, `store.hthr`, `store_path.hthr` and the
`egraph*.hthr` files.

## Log

- 2026-12-24: Union-find. `uf/classes.hthr` says what a union does to the classes (`UnionFind::union_joins`), on the program and the proofs of
  `lib/std/cost/union_find.hthr`. `uf/explain.hthr` proves `buf_explain` right (`UfImage::explain_right`, `explain_values`), and that a union keeps it right
  (`buf_right_union`). `uf/equalities.hthr` is a structure that carries this proof: `Equalities::explain_walks`, `explain_given`, `walk_equal` and `equal_values`
  have no premise about it. `buf_undo` in `uf/backtrack.hthr`: after any unions, going back to a checkpoint gives the same union-find again.
- 2026-12-24: A value per class and pairs that must stay apart are `uf/class_values.hthr` and `uf/constraints.hthr`, on `Equalities`, so they carry their proofs:
  `ClassValues::get_join`, `Constraints::join_conflict` (the pair, and the way between its ends) and `stays_apart`. They replace `annotated.hthr` and `diseq.hthr`.
  To go back, go on with the value from before. `uf_push` keeps the depth bound and the explanations. `lib/std/graph/ways.hthr`: `buf_explain` finds the way in the
  tree of Kruskal's algorithm, exactly if there is one (`Weighted::way_iff`).
- 2026-12-24: Store: `store_retain_some`, `store_remove_other`, `store_alloc_other`. Paths into the values are apart if the keys differ, also two keys of one slot, or
  if the parts do (`Store::keys_apart`, `parts_apart`, `parts_apart_in`).
- 2026-12-24: Congruence closure misses nothing: `IncrementalCC::close_iff` says that `cc_close` connects two elements exactly if `Follows` (given equalities, and equal
  parts). It has no premise about the tables, since every step that builds a state keeps them right. `IncrementalCC::indexed` is what `incremental_complete` in
  `tactic/cc` assumes. The tactic doesn't use it yet. `CCRun::undone`: undo after any run, with attempts inside each other.
