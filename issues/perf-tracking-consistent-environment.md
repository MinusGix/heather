---
title: Notice by itself when checking gets slower
status: open
labels: [performance, tooling, testing, meta, lost-in-cutover]
area: infrastructure
created: 2026-08-11
updated: 2026-12-24
milestone: [none]
---

`scripts/perf` measures the library, the x86 model and the slope of each construct, and `scripts/perf ab master` judges a
change. Nobody runs it unless they suspect something: `perf/history.jsonl` has two lines, no script and no
workflow calls it. So a declaration can quietly become most of the cost of its module. It happened:
one theorem that joined three proofs in one term became the largest part of the old library's check, and was found only
when a test ran out of memory.

Example of what should be told: "`Nat::foo` in `lib/std/num/nat.hthr` takes 40 times the instructions of last week, since
commit …".

## Wanted

- The nightly run of master ([[sentinel-seed-follows-master]]) also runs `scripts/perf --quick --record` and compares it
  with the run before.
- It reports a slope that changed, a module that costs a quarter more instructions, and a declaration that became one of the
  most expensive. It names the merge.
- It compares instructions and steps, not seconds.

## Decided by Minus

- Seconds on a desktop are believed only for direction and for large changes. Instructions decide (2026-08-18).
- No measuring in GitHub's CI (2026-08-18).
- Cloud machines are the reference, the desktop is a second opinion (2026-10-29).
- Documents don't state seconds, except as a dated record (2026-08-12).

Lesson: a limit of 1.25 times in seconds gave between 0 and 9 false alarms in nine runs of the same program.

Also gone: a test that counted what the cache does. The old `scripts/bench-modules` made twenty edits to a small project, undid some, and compared the
number of modules checked, read and written with fixed numbers. Counts never vary, so they can be a test.
`crates/k1-corpus/tests/growth.rs` does this for the steps of single files, and `only_what_changed_is_opened` in
`crates/k1-modules/tests/receipts.rs` for one edit. A list of edits with their expected hits and misses beside it would notice when an edit starts to recheck more.

The text before the move to K1: `git show legacy-final-2026-12:issues/perf-tracking-consistent-environment.md`.
