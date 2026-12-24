---
title: Prove the shortcuts the main kernel takes
reviewed: 2026-12-23
milestone: hih-kernel-model
---
## Done when
When Heather evaluates a long repeated calculation in a few steps, we can point to a proof that the shortcut gives the same answer as doing it one step at a time.

## Evidence
The old kernel had shortcuts for repeated calculations, and a small model in Heather proved several of them. Kernel and model are both gone. The new kernel has far fewer shortcuts. It computes with number literals directly, and has two implementations that must agree.

## Remaining
List the shortcuts of today's kernel and what each relies on. Trace one all the way from the rule to the code that uses it. Spell out which cases the proof still leaves to testing.

## Resume
Read `docs/kernel/k1-reduction-contract.md` and list where `crates/k1-arena` does something that `crates/k1` doesn't. Take the one for arithmetic on literals, and state it over the checker in `lib/k1/kernel/check.hthr`. Include a case where the shortcut must not be used.

## Handoff
See [[kernel-model]], [[kernel-soundness-review]] and `docs/kernel/kernel-model-design.md`, whose §4 has the argument for the old shortcuts. The old proofs are `git show legacy-final-2026-12:lib/kernel_model`. `lean/k1` is the other place where such a proof could live.
