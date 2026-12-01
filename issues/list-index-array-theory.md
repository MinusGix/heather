---
title: List/array index theory for `grind` (`nth`, `set`, `++`, `map`, `filter`, `len` + `omega`)
status: open
labels: [tactics,stdlib,proofs,ergonomics]
area: tactics
milestone: [tac-general]
created: 2026-11-30
updated: 2026-11-30
---

Compiler, IR, and operational-semantics state in Heather (`lib/lang/ownership/`,
`lib/native/`, `lib/std/arch/`) is overwhelmingly represented as `List<T>` under
`nth`, `set`, `++`, `len`, `map`, `filter`, `take`, and `drop`.

Proofs repeatedly re-derive the same McCarthy array-theory + linear-arithmetic
facts by hand:
- `(xs.set(i, v)).nth(j) = xs.nth(j)` when `i ≠ j` (and `= Some(v)` when `i = j ∧ i < xs.len()`)
- `(xs ++ ys).nth(k) = xs.nth(k)` when `k < xs.len()` (and `= ys.nth(k - xs.len())` when `xs.len() <= k`)
- `(xs.map(f)).nth(i) = (xs.nth(i)).map(f)` and `(xs.map(f)).len() = xs.len()`
- `Mem(x, xs.map(f)) ↔ ∃ y, Mem(y, xs) ∧ f(y) = x` and `Mem` through `filter`/`++`

Because `grind`, `omega`, and `sets` do not share these select-store/index laws
with arithmetic side-condition discharge, authors manually stitch `omega` bounds
into `nth_append_l` / `set_other` / `list_map_len` citations everywhere.

## Wanted

A reusable list/array-index theory—either as a theory plugin inside `grind`
(building on [[grind-splits-and-theories]]) or as a focused `by seq()` tactic—that
combines `List` index/length/update/append/map/filter laws with `omega` for
index bounds and disequalities (`i ≠ j`, `k < xs.len()`).

## What it assumes from elsewhere

- **[[grind-splits-and-theories]]** owns theory combination between congruence
  closure and `omega`.

## Done when

Standard select-store, append-index, map-index, and length-preservation goals
with index bounds/disequalities in scope close in a single tactic call, pinned
in `lib/_tests/std/tactic/`.
