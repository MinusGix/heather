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
  The plain `uf/union_find.hthr` kept its main laws.
- **A store with reused slots** (`lib/std/data/store/store.hthr`): a key to a
  freed slot must read nothing. One theorem covers reuse of a slot. The laws
  for freeing, for allocating while other keys stay valid, and for paths into
  a value (old file `store_path.hthr`) are gone.
- **E-graph** (`lib/std/data/egraph`): merging and closing are proved sound.
  The choice of the cheapest term is proved only under conditions the caller
  has to supply. The search for a pattern, with its proof, is gone.

Who would use it: search and equality tactics written in Heather, the
optimizer of the native compiler, which has an e-graph of its own, and heaps
with handles in the ownership design
(`docs/language/ownership-k1-design.md`).

## Done when

For each structure, a theorem says what every operation does to the relation
or map it stands for, including undo, and every explanation is proved right.

Old files, all under `git show legacy-final-2026-12:lib/std/data/`:
`backtrack_union_find.hthr`, `diseq_union_find.hthr`,
`annotated_union_find.hthr`, `store.hthr`, `store_path.hthr` and the
`egraph*.hthr` files.
