---
title: CutSat BitVec arithmetic and Nat truncated-subtraction reification + stdlib probe sweep
status: closed
labels: [tactics,cutsat,bitvec,omega,perf]
area: tactics
milestone: [tac-arith]
created: 2026-12-09
updated: 2026-12-09
---

`by cutsat()` (`lib/std/tactic/cutsat.hthr`) and its certified native x86-64
solver (`lib/native/solver/cutsat_native.hthr`, 69 routines, `OWNED.tsv`)
already prove `Int` / `Nat` linear arithmetic, `Int::ModEq`, `Nat::div`/`mod`,
and divisibility cuts (`SDvdCut`, including `2^64` via `d = 0`), with
zero-axiom reflected certificates in `lib/std/tactic/cutsat_cert.hthr`.

However, `cutsat` is not yet pulling its weight on real systems proofs because
two key reification pieces are missing and it has not yet been swept against
real stdlib data structures:

1. **`BitVec(w)` arithmetic reification (`u64` / `u32` / `u16` / `u8`):**
   Currently `cutsat.hthr` only injects `v.toNat() < 2^w` for `BitVec::toNat(v)`.
   It does not yet reify `BitVec` operations (`+`, `-`, `*` by constant,
   `ofNat`, `unsigned_lt`/`unsigned_le`/`<`/`<=`, `fits(w)`, shifts/masks by
   constants where linear) into `Int` variables with `0 <= x < 2^w` and
   `2^w ∣ (a + b - c)` divisibility rows (which `SDvdCut` already supports).
   Until this lands, `bv_omega` still carries all `u64` wrapping arithmetic in
   `swiss_table.hthr`, `sparse_set.hthr`, and `bytes_level`.

2. **`Nat` truncated subtraction (`Nat::sub`):**
   Currently `a - b : Nat` is either opaque or only handled when a guard `b <= a`
   is already explicit. Reifying `Nat::sub` via `s >= 0` + model-guided split
   (`a >= b ⇒ s = a - b`, `a < b ⇒ s = 0`) or eager guard detection will unlock
   the bulk of `Nat` index/loop-measure proofs (`n - i`, `len - pos`).

3. **Real-world `heather probe` sweep & fallback telemetry:**
   Run `cutsat` (and `hgrind`) via `heather probe` across `lib/std/data/`
   (`swiss_table`, `sparse_set`, `ring_buffer`, `bitset`, `sorted_vec`,
   `slot_map`) to measure:
   - goals closed vs `omega` / `bv_omega` / `cs_grind`,
   - how often `cutsat_native` hits fallback to Stage-0 interpreted `cutsat_solve`
     (due to `PSplitLe`/`PSplitNe` branching, Cooper integer-gap splits, or
     >64-bit coefficients) — so we have hard data before deciding whether to
     invest in native backtracking or `i128` inside `cutsat_native.hthr`.

## Related

- `lib/std/tactic/cutsat.hthr`, `lib/std/tactic/cutsat_cert.hthr`
- `lib/native/solver/cutsat_native.hthr`
- [[hgrind-phase3-ematching-and-case-splits]]
- [[tactics-differential-counterexample-diagnostics]]

## Done when

- `by cutsat()` closes `BitVec(w)` linear/modular goals (`+`, `-`, `*` by const,
  `<`/`<=`, `ofNat`, `toNat`, `fits`) via `cutsat_cert` with zero axioms. ✓ (`0779803f5`, `9e01404fb`, 65/65 tests in `cutsat_tests.hthr`)
- `by cutsat()` handles `Nat::sub` (both guarded and unguarded via splitting). ✓ (`COrLe` + `PSplitOr`)
- A `heather probe` sweep across `lib/std/data/*` records hit rates, speedups,
  and native-vs-Stage0 fallback frequencies. ✓ (94.3% `swiss_table`, 100% `sparse_set`, 90.2% `ring_buffer`, 87.8% `sorted_vec`; 22/22 probe wins; follow-up polish added pruned certs, 4–6.5× fewer RPCs, `∥P∥` Squash + predicate unfolding, and native `const = ±2^64` in `cutsat_native.hthr`.)
