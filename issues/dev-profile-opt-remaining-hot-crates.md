---
title: Optimize remaining hot crates (numeral, sat, cli) in dev/test profile
status: closed
labels: [performance,testing,build]
area: infrastructure
created: 2026-12-04
updated: 2026-12-04
---

`Cargo.toml` already sets `opt-level = 3` on `heather-kernel-lib`, `heather-elab-lib`, `heather-syntax`, `heather-run`, `libmimalloc-sys`, `heather-cache`, `heather-export`, and `heather-linked`, leaving `heather-numeral`, `heather-sat`, and `heather-cli` at `opt-level = 0` in `scripts/test`.

- `heather-numeral` runs big-int/radix arithmetic inside `heather-elab-lib` and `crates/elab/tests/radix_numerals.rs` (~6.9s).
- `heather-sat` runs CaDiCaL (`vendor/cadical`, built by `build.rs`) and its LRAT proof parser/checker inside `bv_omega` and `sat` tactics.
- `heather-cli` runs `daemon.rs`, `semantic.rs`, `loader.rs`, `native/verified.rs`, `native/elf.rs`, and `owned/staged.rs` unoptimized across all `crates/cli/tests/*` targets.

## Direction

Measure the compile-time vs test-time tradeoff of optimizing `heather-numeral`, `heather-sat`, and `heather-cli` (or splitting `heather-cli`'s core library from its integration tests like `heather-elab-lib`/`heather-elab` if optimizing `heather-cli` directly slows test-binary compilation).

## Done when

The remaining hot workspace libraries run optimized under `scripts/test` without regressing incremental `crates/cli` test build times.

## Log

- 2026-12-04: Added opt-level = 3 for heather-numeral and heather-sat and opt-level = 2 for heather-cli in Cargo.toml (incremental heather-cli rebuild 2.89s vs 2.39s at O0).
