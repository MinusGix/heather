---
title: Lower boolean-comparison selects in bytes_level to SETcc / CMOVcc
status: open
labels: [native,ownership,bytes-level,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-13
updated: 2026-12-13
---

In `crates/linked/generated/eytzinger_lower_bound.s`, the inner search step

```heather
let step: u64 = if v < x { 1 } else { 0 };
i := (i << 1) + step;
```

lowers to a conditional jump diamond (`cmp r10, rdx; jae +8; mov r10d, 1; jmp +6; mov r10d, 0`,
bytes `49 39 d2 73 08 41 ba 01 00 00 00 eb 06 41 ba 00 00 00 00`) instead of a
branchless `setb` (or `cmov`).

## Measurements

From `scripts/bench-native --ds ds/eytzinger/` (`crates/linked/benches/native/data_structures.rs`):

| Workload | Rust `-O3` | `std` | Linked Heather | Ratio vs Rust |
|---|---:|---:|---:|---:|
| `random/256` | 5.62 ns | 5.24 ns | 22.08 ns | 3.93× |
| `skewed/256` | 6.69 ns | 5.43 ns | 15.02 ns | 2.24× |
| `random/4096` | 9.38 ns | 9.27 ns | 38.38 ns | 4.09× |
| `skewed/4096` | 10.72 ns | 9.24 ns | 20.36 ns | 1.90× |
| `random/65536` | 25.30 ns | 33.92 ns | 61.11 ns | 2.41× |
| `skewed/65536` | 23.29 ns | 25.35 ns | 29.04 ns | 1.25× |

The contrast between `skewed/65536` (1.25×, predictable branch) and `random/4096`
(4.09×, ~50% branch misprediction) isolates the branch penalty directly.

## Notes

- `x86_64.hthr` already models both `SETcc` and all 16 `Cmov` forms, and
  `eytzinger_lower_bound.s` already emits `setb cl` (`0f 92 c1`) for the shift
  guard in the post-loop recovery.
- A proved instruction-selection rule (or `Branch(cmp, Lit(1), Lit(0))` /
  `Branch(cmp, a, b)` lowering in `bytes_level`) would make Eytzinger and
  similar branchless kernels genuinely branchless without changing source
  semantics.
- Follow-up: a no-op-semantics `prefetch` intrinsic would also let Eytzinger
  hide L3/DRAM latency at large `N` (matching Khuong–Morin).

## Done when

- `eytzinger_lower_bound` lowers `if v < x { 1 } else { 0 }` without a
  conditional jump, certified with `--deny-axioms`, and `ds/eytzinger/random/*`
  closes the gap to `skewed/*`.
