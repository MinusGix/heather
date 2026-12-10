---
title: Small-leaf inlining and non-exported helper placement for owned fn
status: open
labels: [native,ownership,optimizer,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-09
updated: 2026-12-09
---

Porting `cc_solve` (43 routines) and `cutsat_solve` (69 routines) to `owned fn`
plus inspecting their generated assembly (`crates/linked/generated/{cc_solve,cutsat_solve}.s`)
and cold elaboration profiles surfaced two high-leverage performance wins:

1. **Small-leaf inlining (runtime speed & code size):**
   - In `cc_solve.s`, 174 of 225 `call` instructions are to 1-line array helpers
     (`cc_rd`, `cc_wr`), generating ~635 caller-save spills/reloads.
   - In `cutsat_solve.s`, 134 of 222 `call` instructions are to `cs_rd`/`cs_wr`,
     generating ~744 caller-save spills/reloads.
   - Inlining small, non-recursive leaf `owned fn`s (either at `Body` IR level
     during `owned` reflection/splicing or as a verified `bytes_level` pass)
     eliminates the call boundary, exposes repeated bounds checks (`buf.len_u64()`)
     and address calculations to `bytes_level_replay`'s CSE/pruning/LICM, and
     should yield a multi-x speedup across all flat-array `owned fn`s
     (`cc_solve`, `cutsat_solve`, `swiss_table`, `sparse_set`).

2. **Avoid redundant per-helper `::placed` publication / kernel checking (compile-time):**
   - Cross-declaration `OwnedEntry` reuse (`5e9a8eb0a`) cut cold `cutsat_native.hthr`
     checking from ~2m45s to ~67s.
   - Most of the remaining ~65s on `cc_native.hthr` and `cutsat_native.hthr` is
     spent elaborating and kernel-checking `::checked` / `::placed` for every
     intermediate helper `owned fn` (40–68 helpers per module) even though only
     the module's top-level entry (`cc_solve` / `cutsat_solve`) is ever compiled
     or exported.
   - Providing a helper mode (e.g. `owned helper fn` or deferring `::placed`
     until needed/exported while still publishing `OwnedEntry` + `::checked`)
     could cut cold multi-function module check times by another 3–5×.

## Related

- `lib/lang/ownership/owned.hthr`
- `lib/native/bytes_level/bytes_level_replay.hthr`
- `lib/native/bytes_level/bytes_level_plan.hthr`
- `crates/linked/benches/native/data_structures.rs` (`ds/solver/{cc,cutsat}`)
- [[bytes-level-passes]]

## Done when

- Small non-recursive leaf `owned fn`s inline cleanly with zero-axiom `EndToEnd`
  certificates and measurable code-size / `scripts/bench-native --ds solver`
  speedups on `cc_solve` and `cutsat_solve`.
- Non-exported helper `owned fn`s avoid redundant `::placed` kernel-gate cost
  without weakening checking of exported entry points.
