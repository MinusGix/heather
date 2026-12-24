---
title: ground along ≈
status: open
labels: [tactics,stdlib]
area: tactics
milestone: [tac-general]
created: 2026-11-02
updated: 2026-12-24
---

`grind` and `ground` join equal values and carry that through functions: from `a = b` they know `f(a) = f(b)`. They don't do it for `≈`, so facts about
`Rat`, reals and values of a class are out of their reach unless `linarith` or `ring` happens to fit:

```heather
theorem t<K: CommRing>(f: K → K, hf: ∀ x, y: K, x ≈ y → f(x) ≈ f(y), a, b, c: K, h: a ≈ b, g: b ≈ c): f(a) ≈ f(c) { by ground() }
```

Wanted: the same closure for `≈`. A step under a function is allowed only if the function respects `≈`: a theorem from `register rw`, or a fact in scope.

The proved graph library (`lib/std/data/egraph`) explains why two values are joined as a path, and folds that path into a proof through an interface. A second
instance of the interface, with the relation's `refl`, `sym`, `trans` and the registered theorems, gives proofs of `≈`. Its soundness theorem is
stated for `=` and holds in the same way.

The text before the move to K1: `git show legacy-final-2026-12:issues/egraph-setoid-path-algebra.md`.
