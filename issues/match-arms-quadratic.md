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

I haven't looked for the cause.

## Done when

`constructors` costs about ×2 for twice the constructors, and `pairs of constructors` no longer carries this issue.
