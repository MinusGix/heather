---
title: The bytes-level register planner uses only caller-saved registers and never spills
status: open
labels: [native,x86,planner,bytes-level]
area: heather-in-heather
created: 2026-12-01
updated: 2026-12-01
milestone: [nh-ownership]
---

The bytes-level register planner (`lib/native/bytes_level/bytes_level_plan.hthr`,
`Program::plan`) is a greedy walk over the lowering's own file. It covers
every program `place` emits in the tests, but it:

- uses only the caller-saved pool (no `Saving`), so a value live across a
  call survives only through the call's `Spilling` mask, and one held in
  RAX (which no call keeps) is lost; RAX is tried last to make this rare;
- does not spill beyond the call slots: more than nine values live at once
  is refused by the lowering;
- keeps a branch's join by preferring, in the second arm, the registers the
  first arm left read-after values in, and a loop's next words by wanting
  them in the state's registers; where those registers are busy it falls
  back and the lowering may refuse the plan;
- emits no `Folded` and no `Short` places.

Every refusal is safe (the lowering checks every place), but each is a
program that does not reach x86. Related: [[function-ir-values-in-kept-registers]],
[[planner-branch-output-from-call]], [[owned-lifted-loop-words-past-eight]] (a
routine of nine words, which no plan can take).
