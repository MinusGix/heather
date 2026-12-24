---
title: Support single-fn ::ir and richer loop ranks in spec_auto::prove_spec_total
status: closed
labels: [native,ownership,tactics,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-13
updated: 2026-12-24
---

While exporting native data-structure kernels in `lib/native/data/` with closed
`SpecTotal` preconditions, two rough edges surfaced in
`lib/lang/ownership/spec_auto.hthr`:

1. **Loop-free single-function `owned fn`s publish `::ir`, not `::program`:**
   `generate prove_spec_total(...)` references `<fn>::program`, which is not
   generated for loop-free leaf functions. As a result,
   `lib/native/data/sparse_native.hthr` had to hand-write 4-line
   `auto_spec_total(<fn>::schema, owned::program_fns([<fn>::ir]), auto_infer_ranks(...), refl, refl, refl)`
   theorems for `sparse_has`, `sparse_insert`, and `sparse_remove`.
2. **Strict `RDown` header shape keeps dummy `fuel` counters live in hot loops:**
   `check_jump_dec` (`RDown`) currently recognizes `while 0 < fuel` only as the
   direct loop-header condition — not `while i < cap && 0 < fuel`, and not
   upward/multiplicative bounds such as `i := (i << 1) + step` with `i < cap`.
   In `lib/native/data/eytzinger_native.hthr` and `swiss_native.hthr`, this
   required rewriting loops as:

   ```heather
   let mut fuel: u64 = 64;
   while 0 < fuel {
       if !(i < cap) { break; }
       ...
       fuel := fuel - 1;
   }
   ```

   Beyond boilerplate, `fuel` stays live in a register and executes a redundant
   compare + decrement on every iteration of `eytzinger_lower_bound`
   (`4d 39 ca 73 2a` / `49 83 c1 ff` in
   `crates/linked/generated/eytzinger_lower_bound.s`).

## Done when

- `generate prove_spec_total(...)` works uniformly on loop-free `owned fn`s
  (falling back to `owned::program_fns([<fn>::ir])` when `::program` is absent).
- `spec_auto` accepts conjunctive loop headers (`while cond && 0 < fuel`) and/or
  upward/doubling loop ranks (`i < cap` with `i' > i`) so hot loops do not need
  a runtime `fuel` register solely for termination certification.

## Log

- 2026-12-24: Closed: merged into [[loop-invariant-in-source-k1]]. Its loops that double a counter need a fact that stays true
