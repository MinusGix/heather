---
title: Clippy rejects the nested test for natural eliminator congruence
status: open
labels: [k1,tooling,testing]
area: infrastructure
milestone: [none]
created: 2026-12-30
updated: 2026-12-31
---

## 🔴 ALSO FAILING ON MASTER

At `5fcd8dd7a60c21f2f86a976e6cc8071cbf961326` an unmodified checkout
gave **1 failed lint** with `scripts/test --lints` and Rust 1.100.1.
The duplicate for the library test points to the same expression.

Clippy reports `collapsible_match` at
[calls.rs line 70](../crates/k1-arena/src/calls.rs#L70).
The arm already tests whether the environment is closed and the
spines have equal lengths. It then tries `same_elim_nat` inside an
`if`. The repository denies warnings.

On clean `ed0f35c885552dd9f7a4975a6ac0986183bea81e` and
`99090f71e715fc7d8db78a3b6ccf29738470d160` the same command
reported **1 failed lint per checkout** at the same line.

## Done when

The lint passes without suppressing it. Keep the same fallback on
a failed congruence attempt and check the arena tests.
