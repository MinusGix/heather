---
title: One theory of folds for all inductive types
status: open
labels: [stdlib,inductives,design,mathematics]
area: mathematics
created: 2026-08-09
updated: 2026-12-23
---

A fold over a list and a fold over a tree are the same idea: say what each
constructor becomes. The library treats that "what each constructor becomes" as
a value one can pass around, and proves laws about it once.

For lists and trees this is done and checks today:

- `lib/std/data/list/list.hthr`: `ListAlg`, `list_fold`, `list_fold_unique`,
  `list_fold_fusion`, `ListElim` for proofs by cases;
- `lib/std/data/tree/tree.hthr`: `TreeAlg`, `TreeElim`, `tree_fold_fusion`, and
  `tree_pass_sound`: one law per constructor makes a whole pass right.

No feature of the language was needed. What repeats from type to type is the
record, the fold and one equation per constructor. Writing those by itself is
[[case-algebra-definitions]].

## The open part

One theory for all such types. A type is given by its shapes, and for each
shape the places where children go (a "container"). From that:

- sums, products and composition of containers, and maps between them;
- fold, uniqueness and fusion, proved once for all of them;
- the type of "a value with one child taken out", which gives an editing
  position (a zipper) for any such type;
- the version with an index, for types such as well-typed terms.

Questions to answer first: which presentation is public, with finitely many
children or any number of them? With any number, the uniqueness of folds can't
be proved without function extensionality, as
`docs/surveys/proof-repair-algebra-survey.md` §4 explains. Which declarations
fall outside?

## Done when

The laws for `List` and `Tree` above are cases of one theorem, and a third type
gets a zipper from the general construction.

Measured before: `docs/metaprogramming/certified-pass-algebra-probe.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/datatype-container-algebras.md`.
