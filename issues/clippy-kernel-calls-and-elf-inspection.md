---
title: Clippy rejects the kernel call guard and three ELF size checks
status: closed
labels: [k1,tooling,testing]
area: infrastructure
milestone: [none]
created: 2026-12-31
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

With Rust 1.100.1, `scripts/test --lints` fails in a clean checkout of `master` at `1ab363b1e600` and on `perf/100x-wave-a`. The four distinct warnings are identical. The library and library test targets report the same locations.

- `clippy::collapsible_match` in [calls.rs](../crates/k1-arena/src/calls.rs#L70) for the `ElimNat` congruence check.
- `clippy::manual_is_multiple_of` in [elf.rs](../crates/k1-cli/src/inspect/elf.rs#L512) at lines 512, 525 and 551.

## Done when

The warnings are gone under `scripts/test --lints`. Preserve the order of the checks before the congruence attempt and the parser's treatment of malformed sizes.

## Verified on Wave A

The match guard still checks openness and argument counts before trying congruence. All three entry sizes are nonzero constants. On Rust 1.100.1, `scripts/test --lints` passed. The release differential tests in `heather-k1-arena --test agree` passed (4/4), as did `heather-k1-cli --test inspect --test elf_corpus` (6/6), including malformed sizes and live toolchains.
