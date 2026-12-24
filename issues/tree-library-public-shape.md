---
title: "Give Tree a conventional public API and re-home its algebra probes"
status: open
labels: [stdlib,design,cleanup,inductives]
area: heather-in-heather
created: 2026-08-20
updated: 2026-12-24
---

`lib/std/data/tree/tree.hthr` is about binary trees with values at the leaves. A fold
is a function of a record:

```heather
fn tree_fold<A, B>(alg: TreeAlg<A, B>, tree: Tree<A>) → B
```

A reader would look for `Tree::fold(tree, leaf, node)`. The other names have the
same problem: `TreeAlg`, `TreeElim`, `TreePassLaws`, `CertifiedTreePass`, `run_tree_pass`.

## What should happen

- `Tree::fold`, `Tree::map` and so on in the type's namespace, taking functions.
- A record for the pair of functions only where one is passed on or proved
  things about.
- No other file of the library uses the proved passes (`CertifiedTreePass`).
  Remove them, or show what they give over `match … with (ih)`.
- Say in the first line of the file which trees these are, since search trees and
  heaps are elsewhere.

Goes well with [[names-into-namespaces]].

The text before the move to K1: `git show legacy-final-2026-12:issues/tree-library-public-shape.md`.
