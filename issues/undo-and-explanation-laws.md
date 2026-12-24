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

- **Union-find with undo** (`lib/std/data/uf`): done for the plain one, see the
  log. `uf/diseq.hthr` (pairs that must stay apart) and `uf/annotated.hthr` (a
  value per class) are still without their old laws, and so is `buf_push`, which
  adds an element. `graph/kruskal_paths.hthr` proves that a path exists, and
  no longer that `buf_explain` finds it: `UfImage::explain_right` should do it.
- **A store with reused slots** (`lib/std/data/store/store.hthr`, on
  `hash/slot_map.hthr`): the slot map proves that a key to a freed slot reads
  nothing, and that allocating and freeing leave the other keys alone. Missing
  are keeping only some of the values (`retain`), and the laws for paths into a
  value (old file `store_path.hthr`): two keys or paths that differ don't
  disturb each other.
- **E-graph** (`lib/std/data/egraph`): merging and closing are proved sound.
  The choice of the cheapest term is proved only under conditions the caller
  has to supply. The search for a pattern, with its proof, is gone.
- **Congruence closure** (`uf/cc`): what it concludes is proved right. That it
  misses nothing is proved only for tables that are assumed complete, and undoing
  only for single steps.

Who would use it: search and equality tactics written in Heather, the
optimizer of the native compiler, which has an e-graph of its own, and heaps
with handles in the ownership design
(`docs/language/ownership-k1-design.md`).

## How to divide it

`uf/`, `store/` and `egraph/` can be done side by side, except that `egraph/`
uses `uf/`. For the e-graph, first see whether
the library and the native optimizer should share one.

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
