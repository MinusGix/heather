---
title: The Wave 7 to 10 benchmarks no longer run
status: closed
labels: [perf]
area: infrastructure
created: 2026-12-22
updated: 2026-12-24
---

`wave7_bench` to `wave10_bench` in `crates/k1-corpus/tests` are ignored, so no
suite runs them. All four fail:

- Waves 9 and 10 expect the number of declarations from when they were written
  (`tests/support/wave9_cache.rs` and `wave10_cache.rs`).
- Waves 7 and 8 stop earlier. `calc` steps such as `< 256 := q` now need
  `import std::core::relation::laws;`, and the two sources they build with
  (`bitvec_bounds.hthr` and `bounded.hthr`) don't have it.

Either update them or delete them. `crates/k1-bench` has the current
measurements.

## Log

- 2026-12-24: Deleted, with the five cache programs in tests/support that nothing called. scripts/perf measures cold, warm and edited checks.
