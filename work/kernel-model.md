---
title: Prove the shortcuts the main kernel takes
reviewed: 2026-12-17
milestone: hih-kernel-model
---
## Done when
When Heather evaluates a long repeated calculation in a few steps, we can point to a proof that the shortcut gives the same answer as doing it one step at a time.

## Evidence
Heather already has proofs for several shortcuts in a small model of the kernel. The production kernel handles more kinds of terms and uses different code.

## Remaining
Trace a real shortcut all the way from the rule it relies on to the code that uses it. Spell out which cases the proof still leaves to testing.

## Resume
Trace a fold through `crates/kernel/src/eval/probe.rs` and `lib/kernel_model/runs.hthr`. Compare binary powering with unary iteration for the actual program the probe accepts. Include a case where the probe must decline.

## Handoff
See [[kernel-model]], [[kernel-soundness-review]], `docs/kernel/kernel-model-design.md` §§4 and 7 and `docs/kernel/type-theory-ledger.md`. Distinguish the full kernel’s reduction rules from the smaller K0 checker.
