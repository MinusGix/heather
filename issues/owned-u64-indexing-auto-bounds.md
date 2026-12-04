---
title: owned fn: native u64 indexing xs[i] with automatic bounds discharge to unchecked loads/stores
status: open
labels: [ownership,native,ergonomics,tactics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Today, reading or writing a buffer inside an `owned fn` requires noisy,
performance-hostile plumbing:

- `text.nth(i.toNat()).unwrap_or(0)` for reads (and `buf[i.toNat()] := v` for writes).
- Passing a redundant `n: u64` parameter beside `text: List<u8>` because
  `List::len` returns `Nat`, not `u64`.
- Every `.nth(...).unwrap_or(0)` and unproved `buf[i] := v` emits a **guarded
  branch join** at the bytes level, which blows up register planning and
  certification when several reads appear in a row (`wide16`,
  [[owned-wide-guarded-reads-cost]]).

Meanwhile `xs.at(k)` already lowers to an unchecked load when a bounds proof is
available, and `i < xs.len()` is almost always already in scope (from `while i < n`
or `if 24 <= xs.len()`).

## What is wanted

1. **Direct `u64` indexing syntax (`xs[i]` and `xs[i] := v`)**: accept a `u64`
   index without `.toNat()`, and expose a `u64` length operation (e.g.
   `xs.len_u64()` or a `Slice` view whose `.len()` is `u64` with
   `xs.len_u64().toNat() = xs.len()`).
2. **Automatic bounds proof discharge**: when `xs[i]` / `xs[i] := v` appears
   under an in-scope guard (e.g. `i < xs.len()`, `if 24 <= xs.len()`,
   `for i in 0..xs.len()`), automatically discharge `i.toNat() < xs.len()` via
   `bv_omega`/`omega`/`cs_grind` and emit the **unchecked** `Read`/`Write`
   (no guarded branch join!). Fall back cleanly (or emit a clear counterexample
   diagnostic naming the missing bound) when bounds aren't provable.

## Done when

- `ident_end`, `add_into64`, `untab`, and `wide16` can be written with `xs[i]`
  (no `.toNat()`, no `.nth(...).unwrap_or(0)`) and lower to unchecked loads /
  stores with zero axioms.
- A missing bound on `xs[i]` produces a clear diagnostic (ideally with a
  counterexample from `counterexample.rs`).

## Related
- [[owned-ergonomics-and-magick]]
- [[owned-wide-guarded-reads-cost]]
- [[loop-auto-decreases-and-monotonicity]]
- [[ownership-write-bounds]]
