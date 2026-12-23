---
title: A match with n arms takes n² elaborator steps
status: closed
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

Number patterns grow faster, ×6.4 for twice as many. `0 => a, 1 => b, …` becomes a match inside a match for each
number, and every level copies the arms that are left and moves the terms found so far under its binders. Patterns
like `Succ(Succ(Zero))` do the same (×4.7). A `match` on many literals could test `x == 7` for each instead, or
search for the number by halves.

## Done when

`constructors` costs about ×2 for twice the constructors, and none of the growth test's programs carry this issue.

## Log

- 2026-12-23: Resolved. The elaborator keeps a log of the splits around an arm and works out what a name stands for when an arm uses it, where each level used to rewrite all earlier ones. The arms are grouped by constructor once per `match`. The depth of a number pattern is now in number-pattern-depth.
