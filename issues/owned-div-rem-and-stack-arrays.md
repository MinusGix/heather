---
title: owned fn / bytes_level: word div/rem and small stack-allocated fixed arrays
status: open
labels: [ownership,native,bytes-level,x86]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Two low-level primitives still missing from `owned fn` / `bytes_level` that
force awkward workarounds in real programs:

1. **Unsigned and signed word division & remainder (`div` / `rem`):**
   Today `wc_c` (`examples/owned-native/filters.hthr`) formats decimal digits
   by repeated subtraction because division isn't in `owned`'s / `bytes_level`'s
   primitive ops, and hash tables (`h % cap`) can only use power-of-two masks.
   Bring `DIV`/`IDIV` (with non-zero / no-overflow guards) into `bytes_level`
   and `owned.hthr` alongside [[x86-idiv-signed-division]] and
   [[function-ir-divide-rows-remaining]].
2. **Small fixed stack-allocated arrays (`[u64; N]` / `[u8; N]`):**
   Allow a routine to allocate a small fixed-size scratch buffer (e.g. 21-byte
   decimal formatting buffer, SHA-256 64-word schedule, small lookup table)
   directly in its stack frame without requiring the caller to pass a
   pre-allocated buffer or needing heap `Fresh` allocation.

## Related
- [[owned-ergonomics-and-magick]]
- [[x86-idiv-signed-division]]
- [[function-ir-divide-rows-remaining]]
- [[rt-fixed-arrays-and-tables]]
- [[owned-io-fresh-buffers]]
