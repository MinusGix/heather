---
title: Try a different order of optimizations without editing Rust
reviewed: 2026-12-17
milestone: hih-passes
---
## Done when
You can swap two optimization passes in Heather and check both versions of the same program. If either version drops a check it still needs, Heather catches it.

## Evidence
Heather checks the optimization steps for both solvers. One test deliberately breaks a loop and Heather points to the step that broke it. The command line tool still spells out each stage.

## Remaining
Give the passes a common way to describe what changed. Try it on a loop that can skip a length check only when the caller has already checked the slice.

## Resume
Run two legal orders through `crates/cli/src/owned/staged.rs` with a single replay driver. Keep an unconstrained caller as a negative control and corrupt a loop survivor.

## Handoff
See [[bytes-level-passes]], P and F in `docs/native/priorities.md`, `lib/native/bytes_level/bytes_level_replay.hthr` and `lib/native/bytes_level/bytes_level_specialize.hthr`.
