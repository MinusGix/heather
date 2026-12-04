---
title: Register plan: a nested branch's joined values are lost in a loop's pass
status: closed
labels: [native,bytes-level,planner]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-04
---

Found writing `wc_c` (examples/owned-native/filters.hthr): in a loop's
pass of eight state words, a branch nested in a branch's arm whose arms
both define the joined values (`x := …` in each arm of an inner `if`,
then read after the outer join) is refused by the untrusted register
planner, the join losing a value read after it:

    in a loop's pass: in the first arm of the branch on 154: node
    `138 = move64 176`: no register takes 138 (… no register holds what
    it reads: 176)

and, where one arm stores to the buffer, the joined buffer view
(`170 = offset 125 by 0` in each arm) the same way. Registers are free
(nine are listed free at the refusal), so it is the join's placement
(`plan_join`/`arms_of`, `File::meet`, bytes_level_plan.hthr): the arms put
the value in different registers or one arm folds it, and both orders of
planning the arms lose it.

The same loop written with single-armed `if`s and the store outside the
branch plans (what filters.hthr's `wc_c` does).

Wanted: an arm's values read after its join placed in one register in both
arms (a move at the end of the arm that differs), not dropped.

## Log

- 2026-12-03: Also met without nesting: since owned's `let`s are binders, an `if` that assigns several locals is reflected as one join with all of them as outputs. In wc_c's digit loop a pass's `if rest == 0 { at, rest, q, d := … } else { rest, d := … }` (five outputs with `done`) left most of the joined values in no register after the join ("its bit is in no register and no comparison is known for it" at the next `if`, though the planner knew the comparison: what it compares was dropped). wc_c now writes each local in its own `if` (one or two outputs each), which plans.
- 2026-12-03: Met again after the guarded indexing merged: wc_c's digit loop stored `buf[at] := d` first in its pass, now a guarded write (a join yielding `buf`), and the pass's close found only one of its eight next words in a register ("a next word (134..141) cannot be moved into the state's registers … where rcx holds 134"). Moving the store to the end of the pass (and the first place's 0 before the loop) plans and runs. So it is not only a join of many outputs: any join with words carried across it, early in a pass, loses them.
- 2026-12-04: Both shapes now plan on master's planner: the spill rung carries the crossing words over the join by frame slots where the arms disagree (bytes_level_frame), so nothing is dropped. Measured on the two wc_c repros (store first in the pass; one `if` assigning four locals): each compiles in under 30 s, certifies, and counts 0, 9, 10, 101 and 123456 bytes right. A trial that steered arms to agree in registers (closing moves, hint propagation, arm order by frame moves) kept the same bounces on these repros and made planning heavier (probe fuel, an out-of-memory compile), so it was dropped. Pinned: `wc_c` in examples/owned-native/filters.hthr is now written in the natural form (guarded store first in the digit pass, one multi-assigning `if`) and runs in crates/cli/tests/native_owned.rs; `join_pass` (an 8-word pass opening with a three-output join) and `nested_pass` (a branch nested in its first arm, staged) in bytes_level_plan_tests.hthr §14. A register-agreeing join (no frame bounce) would be a code-quality gain, not a wall.
