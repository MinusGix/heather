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
- In [the race](../bench/results/README.md) all 38 programs compile, and in the middle they take as long as with `gcc -O2`. The first time it was 14 of 23 programs, and four times as long.
- The work grows in proportion to the program, up to 200 operations in a row, and also where rules turn a row's operations into each other. A test counts it for 20 kinds of row. The heap's `take`, `give` and `Pages::new` compile.
- `heather build --report` has a line for each function: operations in a round before and after, what saved most, what is left. `--report=NAME` and `--json` say all ([[optimizer-says-what-it-did]]).
- Checked in full on 5d9edc4bb, with master db6b9db4a: 1186 tests passed and none failed, and all of `lib/` from an empty cache with `--deny-axioms`.
- One spelling for sums (4dc75db8f to 7ed45848e), merged with `claude/next` 553a992c1 and later: all of `lib/native` checks with `--deny-axioms`, 27,614 declarations. The race's 24 programs give C's answers. `objects`, `native_read`, `division`, `calls`, `words`, `race` and `optimizer_grows_in_line` pass, 31 tests. No full suite of its own.
- Divisions of `u64` by constants, the cost as a time, and the report, merged with `claude/next` 8eb67b815: all of `lib/native` checks with `--deny-axioms`, 30,783 declarations. 39 tests of k1-cli and k1-bench pass, and one fails that fails on `claude/next` too ([[second-row-sketch-far-is-32-bits]]). No full suite of its own.
- [What each rule promises and brings](../bench/results/gains.md), measured with the rule off and on.
- The report in three forms, merged with `claude/next` d3c3597ee and later: all of `lib/native` checks with `--deny-axioms`, 33,086 declarations. 59 tests of k1-cli and k1-bench pass, and clippy. The race's instruction counts didn't change. `library` fails for `std` there, about `std::memory::heap::in_place`, which this branch doesn't touch. No full suite of its own.
- Tests between places that step together, the page of gains, and names of the source in the report, merged with `claude/next` 75088506d: `scripts/try-merge` finds nothing new that fails, which includes all of `lib/`, clippy and the issues. The race and the gains are from this tree. No full suite of its own.
- Lengths before a loop, `Lanes::Count`, and the report's line for lanes, on top of `claude/next` after 47e60d4f3: `lib/native`, `lib/std/cost` and `lib/std/data/lanes` check with `--deny-axioms`, 37,742 declarations. `scripts/try-merge` finds nothing new that fails, and 64 tests of k1-cli and k1-bench pass beside it. The race and the gains are from this tree. No full suite of its own.
- Tests on one word as a tree, the look ahead into loops only where it helps, and routines that the compiler chooses, merged with `claude/style-d71c8c` 79fb55074 or later: `lib/native`, `lib/std/cost` and `lib/std/data/lanes` check with `--deny-axioms`, 39,751 declarations. 68 tests of `objects`, `native_read`, `diagnostics` and `front_door` pass, and `scripts/try-merge`. The race is from this tree. No full suite of its own.

## Remaining
- A row of tests on numbers that are far apart, with a large last `else`, stays a row ([[optimizer-tree-with-a-large-else]]).
- A build finds out again each time which functions need a routine ([[heather-build-tries-a-choice-of-routines-again]]).
- The test that six buffers are separate takes nearly all of the steps that a proof may take ([[native-separate-test-costs-as-much-as-a-program]]).
- A fact that is proved in the source counts where the program says `proved(h)`. The reader could add `known` for each hypothesis by itself (question 301).
- `x % c == 0` still computes the quotient, and a division by 7 of a `u64` that is known to be small still takes the long form.
- When `read` makes `prefix` and `suffix` from a program, two rules are worth having: the length of `take(b, n)` is `n`, and a word of it is the word of `b`. No rule has to know them now. For `drop` the first can't be a rule: that its length fits in a word doesn't say so of the whole buffer.
- Overwritten stores stay if a label or a loop is in between ([[bytes-level-passes]]).
- The report doesn't name the values of a loop as the source does ([[optimizer-rules-as-theorems]]).
- Two equal loops, one after the other, don't become one (`parse_decimal`).
- A loop keeps its counter when all that is left for it is the test. `matmul` would gain a sixth if the test asked the place in the column.
- A choice before the walk forgets what the test said ([[optimizer-choice-forgets-the-test]]).
- `x * 10 + (y - 48)` again and again takes four times the steps that it took before sums had one spelling, for a tenth less code.
- `a || b` with a dear `b` gets slower where nobody can guess `a`, but `a || b` is easy to guess, unless the source says `Native::unguessable(a)`.
- Nothing says that a mark had no effect, since an arm has a load.

## Decision
Questions 300 to 305 and 309 at the end of [the design](../docs/native/compiler-design.md#19-open-questions), each with a recommendation.

## Resume
Lanes in plain loops: the reader finds the loop, and `Lanes::Count`, the tests around it and the report are ready ([the border](../docs/native/vectors-in-the-source.md)). Next is [a smaller block after the large one](../issues/lanes-a-smaller-block-after-the-large-one.md), measured and worth it, as soon as the reader's branch with `native::vectors` is in, since it changes the same files. [Rules on whole functions](../docs/native/compiler-design.md#rules-on-whole-functions) wait for the reader, with [an example that is proved](../examples/loops-sketch/known_sorted.hthr). Meanwhile: overwritten stores past labels and loops, and `copy_bytes` as `copy_over`. The processor model has another owner ([[optimizer-infers-from-a-processor-model]]).

## Handoff
- `lib/native/optimize/`: `graph` to `grow` are the e-graph, `walk` the one pass with its theorem, `planner`, `steps` and `guesses` what it tries, `holding` what is known in every round of a loop, `thin` what leaves things out, with `looks` for buffers that are needed in part, `late` what moves values into the arm that uses them, with `alone` and `waiting`, `choose` what makes a choice of an `if`, `standard` and its neighbours the rules, `missing` the report.
- `crates/elab-v2-arena/src/tactics/read/rule.rs` makes a rule from a theorem.
- [[omega-fails-while-an-import-is-asked-for]] is why two small theorems stand in `powers.hthr`.
- The proof of a rule is a theorem beside it, `T::right`, so a build doesn't load it ([[compiler-questions-load-the-rules-again]] has what is left of the time for a run).
- [[wire-writes-equal-terms]] makes `print` hang on files with equal functions, and [[read-two-divisions-of-words]] came up on the way.
