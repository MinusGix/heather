---
title: A match with n arms takes n² elaborator steps
status: open
labels: [elaborator,performance]
area: language
created: 2026-12-23
updated: 2026-12-23
---

A `match` with an arm for each of n constructors takes about n² steps to elaborate, though the kernel checks the
result in about n. The growth test (`crates/k1-corpus/tests/growth.rs`) shows it twice: `constructors` costs ×3.3
steps for twice the constructors, and `pairs of constructors`, which is n such matches, ×5.1.

`specialized_branch` in `crates/elab-v2-arena/src/nominal.rs` goes through all arms for each constructor and copies
the ones that apply. Each step is cheap, so this only matters for a type with hundreds of constructors, such as one
for the instructions of a machine. The arms could be grouped by constructor once per `match`.

## Done when

`constructors` costs about ×2 for twice the constructors, and `pairs of constructors` no longer carries this issue.
