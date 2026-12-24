---
title: How long does a one-line Rust edit take to rebuild?
status: open
labels: [performance,build,tooling,kernel]
area: infrastructure
created: 2026-11-11
updated: 2026-12-24
milestone: [none]
---

After an edit in `crates/k1-arena/src/check.rs` or `crates/elab-v2-arena/src/solve.rs`, how long until `target/release/heather`
runs again, and until the tests are built? This decides how many ideas one tries in an hour. It hasn't been measured since
the move to K1. The old crates took 42 s for the kernel's tests and 15 s for the elaborator after a one-line
edit on four cores.

## To do

- Measure three edits in each of the two crates: another letter in a string, one more line, a changed
  signature. For each, `cargo build --release -p heather-k1-cli` and the build of all tests.
- If one more line costs much more than another letter, it's the shared unit: rustc puts all
  `Vec<T>` methods of a crate into one unit, and an edit that moves later lines changes it.
  `scripts/codegen-units` lists the units, and `cargo rustc -- -Z time-passes` the time (`RUSTC_BOOTSTRAP=1`).
- What helped before: the pass that optimizes across units turned off for the elaborator but not for the kernel, which lost
  20% of its speed without it. `scripts/rustc-wrapper` does this for named crates, so look whether it names today's.
- Unit tests inside a crate compile it a second time. Tests in `tests/` don't.

## Done when

The numbers are here, and an edit that adds a line builds `heather` again in under ten seconds or it's known why not.

The text before the move to K1: `git show legacy-final-2026-12:issues/kernel-edit-rebuild-cost.md`.

## From merged issues

- [[elaborator-edit-recompiles-shared-vec-unit]]: In the old elaborator the unit of Vec methods was 8.2 MB with 1,330 functions. A few shapes such as .iter().map(closure).collect::<Vec<_>>() may be most of it: nm -S -C on the object file, grouped by element and closure, tells.
