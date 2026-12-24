---
title: An optimizer whose rules are theorems
reviewed: 2026-12-24
---
## Done when
On the test programs, compiled code does everything that `gcc -O2` does without vectors, and a rule in a user's file works.

## Evidence
- `compile_native` runs the optimizer on every routine, and its theorem is about the bytes. There is no way around it.
- `sum`, `memchr` and `memcmp` take the same time as with `gcc -O2`. The table is in [section 9 of the design](../docs/native/compiler-design.md#next-to-gcc).
- `lib/native/examples/optimized.hthr` states how many operations are left of each example. `rules.hthr` beside it has a rule of a user, and wrong ones that are refused.
- The work grows in proportion to the program, up to 200 operations in a row.
- `heather build --missing-facts` says which facts would have helped.

## Remaining
- Facts that are proved in the source don't reach the optimizer (question 31), and nothing is known at the start of a loop's round ([[dataflow-checked-fixpoints]]).
- 64-bit divisions by a constant stay divisions (question 30).
- Overwritten stores stay ([[bytes-level-passes]]).
- The report doesn't name rules, or the place in the source ([[optimizer-rules-as-theorems]]).
- CRC-32 is optimized and has no machine code, since that stage has no tables of constants.

## Decision
Questions 30 to 34 at the end of [the design](../docs/native/compiler-design.md#19-open-questions), each with a recommendation.

## Resume
Question 31 first: it is small, and other areas need the same. Then what holds in every round, with `hi <= n` in `lower_bound` as the example.

## Handoff
- `lib/native/optimize/`: `graph` to `grow` are the e-graph, `walk` the one pass with its theorem, `planner` the guesses, `standard` and its neighbours the rules, `missing` the report.
- `crates/elab-v2-arena/src/tactics/read/rule.rs` makes a rule from a theorem.
- [[wire-writes-equal-terms]] makes `print` hang on files with equal functions, and [[read-two-divisions-of-words]] came up on the way.
