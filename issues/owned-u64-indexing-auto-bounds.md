---
title: owned fn: native u64 indexing xs[i] with automatic bounds discharge to unchecked loads/stores
status: closed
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

## Log

- 2026-12-04: Closed. `xs[i]` at a word index `i: u64` is `xs.at(i.toNat())` and
  `xs[i] := v` the proven write `xs.put_at(i.toNat(), v)` (new
  lib/std/data/list_words.hthr, with the length as a word `xs.len_u64()` and
  `len_u64_le: xs.len_u64().toNat() <= xs.len()`; `Inference::word_index`).
  Both ask for `i.toNat() < xs.len()` through `:= infer`; omega's ordinary
  collection states `len_u64_le` for each length word among its atoms
  (`omega_cert::length_links`), so a test `i < xs.len_u64()` (`if`, `while`,
  `16 <= xs.len_u64()`) discharges it. Without a bound each is refused with
  the bound named. An `owned fn` reads `len_u64` as a 64-bit length load and
  `put_at` as a plain store, so no guarded join.

  Dogfooded: examples/owned-native/kernels.hthr's `ident_end`, `add_into64`,
  `untab` and `wide16` use `xs[i]` with no `.toNat()` and no
  `.nth(…).unwrap_or(0)`; wide16 (sixteen reads under one test) is back
  among crates/cli/tests/native_owned.rs's certified exit cases. Tests in
  lib/_tests/lang/ownership/indexing_tests.hthr (reads, writes, a summing
  loop, both refusals). Follow-ups: [[word-index-write-forgets-length]],
  [[operator-on-proven-list-read-no-carrier]],
  [[loop-test-double-proven-read-kernel-refusal]].
