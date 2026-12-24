---
title: Refusal tests name the reason they expect
status: open
labels: [testing,tooling]
area: infrastructure
created: 2026-10-24
updated: 2026-12-24
milestone: [none]
---

A test that only says `assert!(….is_err())` passes when the refusal happens for any reason. A renamed
lemma, a missing import or a typing mistake in the test keeps it green while it tests nothing.
It happened: one old test of a bound in `bitvec` passed only because it wrote a name wrong.

On 2026-12-23 there were 171 lines with such an assertion in `crates/`, against 19 that look at the error.
Most are in `crates/k1-modules/tests/project.rs` (23), `crates/elab-v2-arena/tests/check.rs` (19),
`crates/k1-owned` (goes away), `crates/k1/src/tests.rs` (9) and
`crates/k1-tactics/tests/tactics.rs` (9).

- One helper per crate that takes the source and the reason: `refused(src, "expected Nat")`. In the
  kernels the reason is the variant of the error.
- Change them file by file, whenever a file is touched. A refusal of a false statement becomes
  a `¬` theorem in the library ([the audit](../docs/test-value-audit.md), §5).
- When few are left, let `cargo clippy` or a small script refuse new ones.

Cases that have no test at all today are in [[refusals-without-a-test]].

Tests that only want "both kernels say the same" compare two results and are fine.

The text before the move to K1: `git show legacy-final-2026-12:issues/refusal-tests-pin-their-reason.md`.
