---
title: The bytes-level lowering has no frame-slot place for a value
status: closed
labels: [native,x86,planner,bytes-level,proofs]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-03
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

## Log

- 2026-12-03: Done. `Place::Slot(k, r, load)` (bytes_level_lower) stores register `r` to frame slot `k`, or reloads it from `k`; the file's knowledge of a reloaded id is kept. `bytes_level_frame.hthr` holds the slot file (`frame_step`, `frame_moves`), the framed emitter `emit_framed_instrs` and its proofs. Moves are read on the routine's top-level sequence: between a leaf's nodes and before each other node. Each other node is emitted whole, with its call saves placed below the lowest live slot (`frame_room`). `Body::emit_framed` replaces `emit_by` at routine level (bytes_level_routines). Slot `k` is at `d + 8k`, inside the `CallSlots` area. `Routine::slots` caps the area at `slot_cap` (8 for a routine that calls or has fifteen or more ids, else 0, so small leaves keep their rooms). `Routine::asked` sizes it from `CallSlots`, or from `frame_need` for a leaf. A slot is shown unwritten between its store and its reload because only frame moves write the slot area, and a call's saves go below the live slots. Zero axioms. The planner's side is in [[bytes-level-planner-limits]]. A refusal names a move past the frame, and the frame's contents.
- 2026-12-03: `Body::emit_framed` is folded into `Body::emit_by` (one framed emitter): frame moves are read before every node inside branch arms and loop passes too, the join meeting the frame maps (`frame_meet`), a pass from the empty map below the lowest live slot; never after a leaf's last instruction. See [[bytes-level-planner-limits]] for the planner's side.
