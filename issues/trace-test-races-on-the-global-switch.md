---
title: phases_add_up in crates/trace fails when it runs beside the other test
status: open
labels: [tests]
area: infrastructure
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

`phases_add_up` (`crates/trace/src/lib.rs`) starts by asserting that tracing is off: the label of its first job is
`unreachable!()`. Tracing is one switch for the whole process, and the other test in the binary turns it on.
When both run at once it panics with "internal error: entered unreachable code".

Measured on 2026-12-23 with the test binary alone: 53 of 300 runs failed, and none of 100 with `--test-threads=1`. It
failed in one full `scripts/test`.

A lock that both tests take would fix it.

## Log

- 2026-12-24: Fixed for `phases_add_up`. A lock alone left 51 failures in 300 runs, because nothing turns tracing off again: the
  test also fails when it is second. `turn()` in `crates/trace/src/lib.rs` takes the lock and turns tracing off.
  What is left is 1 in about 1000 runs, in the other test: `a_watched_declaration_is_a_tree` expects an empty step to take less
  than `BRIEF`, 20 µs, and sometimes the system interrupts it.
