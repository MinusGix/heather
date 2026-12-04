---
title: owned fn behavioral property proofs: make proving sort_u64 / uf_union / lex_tokens specs trivial with cs_grind
status: open
labels: [ownership,tactics,proofs,ergonomics]
area: heather-in-heather
milestone: [nh-ownership,lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-04
---

Getting `owned fn` to compile to verified x86-64 proves that the machine code
implements the Heather `owned fn` source (`[[compile-owned-end-to-end-certificate]]`),
but the full value proposition of Heather is that **proving behavioral
properties of those functions** (e.g. `sort_u64` returns a sorted permutation,
`uf_union` maintains union-find equivalence classes, `lex_tokens` partitions
`[0, n)` into valid tokens) should also be short, natural, and largely
discharged by `cs_grind()` / `induct_grind()`.

## What to test and smooth out

Once `sort_u64`, `uf_union`, and `lex_tokens` compile cleanly, prove their
abstract behavioral specifications and record every friction point:

1. **`uf_find` / `uf_union`:** root preservation, path-halving preserves
   equivalence relation, `uf_find(parent, n, a) = uf_find(parent, n, b)` after
   `uf_union`.
2. **`sort_u64`:** output is sorted (`∀ i j, i < j < n → xs'[i] <= xs'[j]`)
   and is a permutation of the input (`Permutation(xs, xs')`), using an inner
   and outer loop invariant.
3. **`lex_tokens`:** emitted token spans are non-overlapping, within `[0, n)`,
   and match the token grammar.
4. **End-to-end composition:** show how a 1-line behavioral theorem over the
   surface `owned fn` composes with `compile-owned`'s `<p>_end_to_end` theorem
   so the certified x86 binary itself is proved to sort / union-find / lex.

## Likely "magick" to discover & build here

- Surface `invariant` / `ensures` clauses on `while` / `for` / `owned fn` that
  desugar to clean induction obligations handed to `cs_grind()` / `omega`.
- Standard registered `GrindRule` / `FrameRule` packs for `List::update`,
  `Sorted`, `Permutation`, and `u64`/`Nat` index bridging (`i.toNat()`).

## Related
- [[owned-ergonomics-and-magick]]
- [[compile-owned-end-to-end-certificate]]
- [[owned-nested-loop-mut-buffer]]
