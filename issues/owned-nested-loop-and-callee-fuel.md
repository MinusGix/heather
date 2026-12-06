---
title: owned fn / compile-owned: nested while loop blowup and callee_of READ_FUEL cliff
status: open
labels: [ownership,native,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-06
---

Compiling the 64-bit SWAR SwissTable kernels (`lib/std/data/swiss_table.hthr`)
with `compile-owned` hit two scaling cliffs:

1. **Nested `while` loops time out in `compile-owned` (>240s).**
   When the inner SWAR bitmask scan loop (`while m != 0 { ...; m := m & (m - 1); }`)
   sat directly inside the outer triangular-probing `while` loop of
   `swiss_find_slot`, `compile-owned` timed out past 240s. Factoring the inner
   loop out into a separate `owned fn swiss_scan_group` brought full certified
   `compile-owned` of `swiss_find_slot` down to **~5 seconds**.
2. **`callee_of` hits `READ_FUEL` (`crates/elab/src/host.rs:100`) on a small 2-`&mut` caller.**
   A 20-line `owned fn` taking two `&mut` buffers (`ctrl: &mut List<u64>`,
   `slots: &mut List<SwissEntry>`) and calling two `owned fn` helpers
   (`swiss_find_slot` and `swiss_find_avail` / `owned_set_ctrl_byte`) failed
   reflector/placement with `READ_FUEL` exhausted (`3032 requests`). Splitting
   insert into two steps (`swiss_probe_insert` + `swiss_commit_insert`) worked
   around it, but real multi-helper `&mut` routines should not exhaust
   `READ_FUEL` at 20 lines.

## Done when

- A nested `while` loop mirroring `swiss_find_slot` (outer probe loop + inner
  bitmask loop over `&[u64]`) compiles and certifies via `compile-owned` in
  well under 30s without manual outlining.
- A 2-`&mut` `owned fn` calling two `owned fn` helpers reflects and places
  well within `READ_FUEL` (either by memoizing/reducing host read requests in
  `callee_of` or using `Snapshot`).
