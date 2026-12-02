---
title: The bytes-level lowering has no frame-slot place for a value
status: open
labels: [native,x86,planner,bytes-level,proofs]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-02
---

`Program::lower` (`lib/native/bytes_level/bytes_level_lower.hthr`) places
every value in a register (`Into`), folds it (`Folded`), or saves it round a
call (`Spilling(mask)` into `CallSlots`). There is no place for "this value
lives in frame slot k from here until its last read", so the planner
(`bytes_level_plan.hthr`) cannot spill: a routine with more live values than
its fifteen registers (fourteen when the program guards) is refused, however
cold most of them are. `wide_n(15)` in
`lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr` is the probe.

What it needs: a place (say `Slot(k)`) the file tracks as "id in slot k",
with `File::load_known`-style reloads at reads, a store at the write, the
frame grown by the routine's slot count beside `CallSlots`, and the proof
that the slot is not written between (the same frame argument the call
slots use). The planner would then evict the value read furthest in the
future.

The same place would let a call's answer in RAX be stored before a later
call takes RAX ([[bytes-level-planner-limits]]).
