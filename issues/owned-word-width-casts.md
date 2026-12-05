---
title: owned fn: word width conversions (u64 to u8 and back)
status: closed
labels: [ownership,native,bytes-level]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-05
updated: 2026-12-05
---

An `owned fn` has no width conversion: no statement reads a `u64` as a `u8`
(or widens a `u8` to a `u64`), so a word computed at one width cannot be
stored into a buffer of another. `wc_c` (examples/owned-native/filters.hthr)
keeps its decimal digits as a separate `u8` counter for this reason, and the
division landed in [[owned-div-rem-and-stack-arrays]] cannot yet replace its
repeated subtraction: `'0' + (n % 10)` is a `u64` that a `List<u8>` write
will not take.

Wanted: a `Stmt` (or a `Prim`-like unary op) for `resize` between word
widths, reflected from `x.resize(m)` / `BitVec::resize` (and perhaps a
`.as_u8()`-style surface name), placed as placement's existing `settle`
nodes (`Resize(64, w)`, `Resize(w, 64)`), whose stage lemma is
`BitVec::resize` itself; widening is free (a load already leaves the word
zero-extended). Then rewrite `wc_c`'s digits with `% 10` and `/ 10`.

## Log

- 2026-12-05: Landed as `Stmt::Cast(v, w)` (body.hthr), meaning
  `Width::of_nat(w, Dyn::index(d))` (`BitVec::resize`). It is reflected from
  `x.resize(m)` (a constant `m`) and from `x.as_u8()` … `x.as_u64()`
  (lib/std/bitvec/bitvec_resize.hthr), and is checked like a read of `v`.
  `PEnv::cast` (placement.hthr) places it as `settle(w, v, next)`: no node at
  64 bits, otherwise `Resize(64, w)` then `Resize(w, 64)`. Its stage lemma,
  `stage_cast` (placement_leaves.hthr), rests on `BitVec::resize_narrowed`.
  It has static, coded, call and completeness arms (sound_*.hthr,
  place_complete.hthr), all with no axiom. `wc_c`
  (examples/owned-native/filters.hthr) now writes its digits with
  `(48 + rest % 10).as_u8()` and `rest / 10`. Probes:
  lib/_tests/lang/ownership/owned_cast_tests.hthr.

## Related
- [[owned-io-wc-c]]
- [[placement-narrow-word-arithmetic]]
- [[owned-div-rem-and-stack-arrays]]
