---
title: "native/data: prove full polymorphic functional correctness for `segtree_poly` and `eytzinger_poly` once over `Monoid`/`Cmp`"
status: closed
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


## Resolution

Implemented in `lib/_tests/native/poly_data_correctness_tests.hthr` (keeping
`lib/native/data/poly_data_native.hthr`'s `compile-owned` closure lean).

### 1. Polymorphic Bottom-Up `2 * n` Segment Tree (any `Monoid<T>(op)`, non-commutative-safe)

- **Specifications & helpers**:
  - `range_fold<T>(op, unit, xs, l, r)` with algebraic laws
    (`range_fold_empty`, `range_fold_step_left`, `range_fold_single`,
    `range_fold_split`, `range_fold_step_right`, `range_fold_ext`,
    `range_fold_eq_mconcat_slice`).
  - `SegTreeInv<T: Monoid(op)>(op, tree, model)` (`SegTreeInvData`): exact
    `tree.len() = 2 * model.len()`, leaf agreement `tree[n + i] = model[i]`,
    and left-to-right internal parent law `tree[k] = op(tree[2*k], tree[2*k + 1])`
    for `1 <= k < n`.
  - `SegTreePartialInv<T: Monoid(op)>(op, tree, model, p)`: loop invariant for
    `segtree_poly_set` where every internal node except possibly `p.half()`
    satisfies the parent equation.
- **Polymorphic theorems**:
  - `segtree_poly_set_correct`: returns `value = 1` and preserves `SegTreeInv`
    for `model.update(idx.toNat(), λ _ => val)` (`0 < n`, `idx.toNat() < n`,
    `tree.len() < 2^64`).
  - `segtree_poly_set_oob`: returns `value = 0` and leaves `tree` unchanged when
    `n == 0 || !(idx < n)`.
  - `range_fold_pair_collapse`: proves `range_fold(op, T.unit, tree, 2*a, 2*b) = range_fold(op, T.unit, tree, a, b)`
    for arbitrary `n` using only associativity (no commutativity or power-of-two padding).
  - `segtree_poly_query_correct`: proves `segtree_poly_query(op, tree, l, r) = range_fold(op, T.unit, model, l.toNat(), r.toNat().min(model.len()))`.
  - `segtree_poly_query_eq_mconcat`: bridges directly to
    `(model.drop(l.toNat()).take(r.toNat().min(model.len()) - l.toNat())).mconcat(op)`.
- **1-line concrete corollaries**:
  - `poly_segtree_sum_set_correct`, `poly_segtree_sum_query_correct` (`u64`, `BitVec::add`, unit `0`)
  - `poly_segtree_min_set_correct`, `poly_segtree_min_query_correct` (`u64`, `BitVec::umin`, unit `BitVec::all_ones()`)
  - `poly_segtree_i64_set_correct`, `poly_segtree_i64_query_correct` (`SInt(64)`, `SInt::add`, unit `0`)
  - `poly_segtree_list_append_set_correct`, `poly_segtree_list_append_query_correct` (non-commutative `List::append`, unit `Nil`)

### 2. Polymorphic Branchless Eytzinger Lower Bound (any transitive `Cmp<T> + Default<T>`)

- **Specifications & helpers**:
  - `eytz_poly_elem<T>(a, r)` and `EytzPolyValid<T>(a)` (`EytzPolyValidData`):
    `0 < a.len() <= 2^62` and inorder monotonicity under `C.le` (reusing the
    complete-binary-tree geometry and `strip_ones` / `eytz_recover_u64`
    bit-trick theorems from `lib/std/data/eytzinger.hthr`).
  - `EytzPolyLowerBoundSpec` (existential rank-level postcondition) and
    `EytzPolyLowerBoundPosSpec` (direct 1-indexed position postcondition:
    `pos = 0` iff all `a[1..=n]` have `C.le_bit(x, a[k]) = False`; `pos ≠ 0`
    implies `1 <= pos <= n`, `C.le_bit(x, a[pos]) = True`, all inorder elements
    before `pos` have `C.le_bit = False`, and all inorder elements from `pos`
    onward have `C.le_bit = True`).
- **Polymorphic theorems**:
  - `eytz_poly_run_spec`, `eytzinger_poly_lb_spec`, `eytz_poly_spec_to_pos`,
    `eytzinger_poly_lb_correct` (requiring only `C: Cmp<T>`, `D: Default<T>`,
    and transitivity of `C.le`).
- **1-line concrete corollaries**:
  - `poly_eytz_lb_u64_correct` (`u64`, unsigned order)
  - `poly_eytz_lb_u32_correct` (`u32`, unsigned order)
  - `poly_eytz_lb_i64_correct` (`SInt(64)`, signed two's-complement order)

### Verification

- `./scripts/fmt --check lib/_tests/native/poly_data_correctness_tests.hthr`:
  `fmt: 1 file(s) already formatted` (exit 0).
- `./target/release/heather check --no-daemon --limits memory=8G,cpu=600,core=0 --kernel-workers 2 --cache-dir target/waveb2-cache --deny-axioms lib/_tests/native/poly_data_correctness_tests.hthr`:
  `ok`, exit 0, ZERO axioms, ZERO errors, ZERO warnings.
