---
title: owned fn: word width conversions (u64 to u8 and back)
status: open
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

## Related
- [[owned-io-wc-c]]
- [[placement-narrow-word-arithmetic]]
- [[owned-div-rem-and-stack-arrays]]
