---
title: "native/data: prove full polymorphic functional correctness for `segtree_poly` and `eytzinger_poly` once over `Monoid`/`Cmp`"
status: open
labels: [native,library,proofs,polymorphism]
area: heather-in-heather
created: 2026-12-14
updated: 2026-12-14
---

`lib/native/data/poly_data_native.hthr` proves polymorphic base-case theorems
(`nil`, `singleton`, `single`) plus zero-axiom `SpecTotal` and `EndToEnd`
machine-code certificates for 9 concrete instantiations (`u64` sum, `u64` min,
`i64` sum segment trees; `u64`, `u32`, `i64` Eytzinger lower bounds).

Meanwhile, full functional correctness for the monomorphic `u64` kernels lives
separately (`lib/std/data/segtree.hthr`, `lib/std/data/eytzinger.hthr`, and
`lib/_tests/native/data_native_equiv_tests.hthr`).

## Wanted

Prove full functional correctness **once** at the polymorphic level:

1. **Polymorphic Segment Tree (`segtree_poly_set`, `segtree_poly_query`):**
   For any `Monoid<T>(op)` (including non-commutative monoids!) and valid
   bottom-up `2 * n` buffer invariant `SegTreeInv(op, tree, model)`:
   - `segtree_poly_set` preserves `SegTreeInv` and updates `model[idx] := val`.
   - `segtree_poly_query(op, tree, l, r)` equals `foldl(op, T.unit, model[l..min(r, n)])`.
   Specialize as 1-line corollaries for `poly_segtree_sum_*`,
   `poly_segtree_min_*`, and `poly_segtree_i64_*`.
2. **Polymorphic Eytzinger Lower Bound (`eytzinger_poly_lower_bound`):**
   For any total-order `Cmp<T> + Default<T>` and sorted Eytzinger layout
   `EytzInv(a, sorted)`:
   - `eytzinger_poly_lower_bound(a, x)` returns the 1-indexed position of the
     first element `>= x` under `T.le_bit` (or `0` if all elements are `< x`).
   Specialize as 1-line corollaries for `poly_eytz_lb_u64`, `poly_eytz_lb_u32`,
   and `poly_eytz_lb_i64`.

## Payoff

Completes the full "prove once mathematically -> instantiate for free ->
zero-axiom x86-64 machine code" vertical slice, and opens the path to replacing
duplicated monomorphic native kernels (`segtree_native.hthr`,
`eytzinger_native.hthr`) with single polymorphic sources of truth.

## Related

- `lib/native/data/poly_data_native.hthr`
- `lib/std/data/segtree.hthr`, `lib/std/data/eytzinger.hthr`
- `lib/_tests/native/data_native_equiv_tests.hthr`
