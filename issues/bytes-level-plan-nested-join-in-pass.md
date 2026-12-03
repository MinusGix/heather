---
title: Register plan: a nested branch's joined values are lost in a loop's pass
status: open
labels: [native,bytes-level,planner]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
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
