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

- **Union-find with undo** (`lib/std/data/uf/backtrack.hthr`): four small
  theorems. The old file also proved that an explanation really connects the
  two elements, that there is one whenever they are merged, and what undoing
  gives back. `uf/diseq.hthr` (pairs that must stay apart) and
  `uf/annotated.hthr` (a value per class) lost their laws in the same way.
  The plain `uf/union_find.hthr` kept its main laws. `graph/kruskal_paths.hthr`
  proves that a path exists, and no longer that `buf_explain` finds it.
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

The first law to bring back:

```
if buf_explain(u, x, y) == Some(steps), and every edge in u joins equal values,
then x and y have equal values
```

## How to divide it

`uf/`, `store/` and `egraph/` can be done side by side, except that `egraph/`
uses `uf/`. Take `uf/backtrack.hthr` first. For the e-graph, first see whether
the library and the native optimizer should share one.

## Done when

For each structure, a theorem says what every operation does to the relation
or map it stands for, including undo, and every explanation is proved right.

Old files, all under `git show legacy-final-2026-12:lib/std/data/`:
`backtrack_union_find.hthr`, `diseq_union_find.hthr`,
`annotated_union_find.hthr`, `store.hthr`, `store_path.hthr` and the
`egraph*.hthr` files.
