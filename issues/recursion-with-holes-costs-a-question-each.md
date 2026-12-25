---
title: A recursion along a measure with holes in it costs a question to the kernel at each attempt
status: open
labels: [elaborator,performance]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`scripts/perf why Eytzinger::has_iff lib/std/data/tree/eytzinger.hthr` shows 23 questions to the kernel of 47,000 steps each, and none gets an answer that helps:

```text
kernel #4593(…, λ, λ, sub(len(?(…)), …), …, ?(_, _, …
```

`Eytzinger::search` goes down with `decreases`. Compared with a value, its own value is needed, and only the kernel has a rule for such a recursion. The list isn't known yet, so the kernel gets no further than the first test. The rule is in `compare_here` ([solve.rs](../crates/elab-v2-arena/src/solve.rs)), since 8d3287457. Answers are remembered, but each attempt has other holes around the same term.

The proof takes 50 ms, and took less than one before. `atanh::lt_iff`, `Whole::gave_far` and the binary searches in `std/cost` have the same, half a million steps to a million each. In all of `lib/std`, the elaborator takes 0.7 % more steps and the kernel 1.4 % less.

## What could help

- Remember the question without the variables that the term doesn't mention, as the kernel does [for types](block-values-under-binders.md).
- Ask with few steps first while there are holes.
