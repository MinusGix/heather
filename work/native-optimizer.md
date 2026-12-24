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
- In [the race](../bench/results/README.md) all 24 programs compile, with the reader that reads everything once, and take 1.6 times as long as with `gcc -O2` in the middle. It was 14 of 23 and four times before.
- The work grows in proportion to the program, up to 200 operations in a row.
- `heather build --missing-facts` says which facts would have helped.
- Checked in full on fff4ceeae, with master 8170ef8b8 and machine code 7a5e19f64: 1164 tests passed and none failed.

## Remaining
- Tests inside each other cost the square of their number, and everything else grows with the program ([issue](../issues/tests-inside-each-other-cost-squared.md)). This comes before new rules.
- A fact that is proved in the source counts where the program says `proved(h)`. The reader could add `known` for each hypothesis by itself (question 301).
- 64-bit divisions by a constant stay divisions (question 300).
- Overwritten stores stay if a label or a loop is in between ([[bytes-level-passes]]).
- The report doesn't name rules, or the place in the source ([[optimizer-rules-as-theorems]]).
- Two equal loops, one after the other, don't become one (`parse_decimal`).
- The planner keeps eight values in a loop. Inside another loop it would pay to save a register for more (`matmul`).
- Tests on one value inside each other are the most expensive thing to optimize. `utf8_valid` needs half of the steps that a build may use.

## Decision
Questions 300 to 304 at the end of [the design](../docs/native/compiler-design.md#19-open-questions), each with a recommendation.

## Resume
Names and places in the report.

## Handoff
- `lib/native/optimize/`: `graph` to `grow` are the e-graph, `walk` the one pass with its theorem, `planner`, `steps` and `guesses` what it tries, `holding` what is known in every round of a loop, `thin` what leaves things out, with `looks` for buffers that are needed in part, `standard` and its neighbours the rules, `missing` the report.
- `crates/elab-v2-arena/src/tactics/read/rule.rs` makes a rule from a theorem.
- [[omega-fails-while-an-import-is-asked-for]] is why two small theorems stand in `powers.hthr`.
- [[rule-definitions-checked-by-each-thread]] is what is left to gain in the time for `standard.hthr`.
- [[wire-writes-equal-terms]] makes `print` hang on files with equal functions, and [[read-two-divisions-of-words]] came up on the way.
