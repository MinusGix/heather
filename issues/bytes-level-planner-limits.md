---
title: The bytes-level register planner's frame is capped at eight slots
status: closed
labels: [native,x86,planner,bytes-level]
area: heather-in-heather
created: 2026-12-01
updated: 2026-12-04
milestone: [nh-ownership]
---

The bytes-level register planner (`lib/native/bytes_level/bytes_level_plan.hthr`,
`Program::plan`) walks each routine over the lowering's own register file and
tries each candidate register by the lowering's own step, so every plan it
returns is one `Program::lower` accepts (the lowering checks every place
anyway). Since 2026-12-02 it:

- uses the callee-saved registers (`Saving(n)`): a value read after a later
  call takes one first and is never put in RAX; a routine with no call takes
  them only for room. Nine caller-saved and six callee-saved registers hold
  fifteen live values (fourteen in a program that guards, which keeps RBP);
- folds 64-bit constants every read of which takes an immediate, and a
  comparison read only as its leaf's branch or exit bit (`Folded`);
- plans a branch's arms yes-then-no and, where that join loses a value
  read after, no-then-yes too (the call-answer-in-RAX join);
- keeps a loop's next words and a routine's answers out of the registers
  the sequential close moves write before reading them (`PlanCx::avoid`);
- emits `Short(name)` for labels in a byte's reach (`Program::plan_short`,
  lowering twice; `Program::plan` stays near-only for its kernel cost);
- explains a refusal: `Program::plan_refusal`, `Program::refusal(places)` and
  `Program::lower_planned_refusal` (`bytes_level_refusal.hthr`) name the
  routine, the path into the body, the node, its place, the registers'
  contents and the file's knowledge;
- spills (since 2026-12-03, the ladder's last rungs, `plan_top`): along a
  routine's top level, a value no register can keep is stored to a frame
  slot (`Slot(k, r, False)`, [[bytes-level-frame-slot-place]]) and reloaded
  where it is read, the stored one the one read again the furthest ahead;
  a call's answer read after a later call is stored before it.

Since 2026-12-03 (second round) it also:

- spills inside branch arms: each arm is walked as the top level is
  (`top_branch`), the join meeting the files and the frame maps; a `yes`
  arm's leading moves are hoisted before the test, as the emission runs
  them; a value read after the branch whose wanted register holds another
  live word stores that word first (`Top::clear_hint`), so `scan`'s arms
  agree on RAX;
- spills inside loop passes (`top_loop`, where the pass in registers alone
  fails): words read after the loop are stored before it, the pass's exit
  bit and next words are pinned in registers (`PlanCx::pinned`), and its
  slots are numbered below the levels around it (`mark_slots`,
  `flatten_slots`);
- closes cycles: a loop whose next words permute its state, and answers
  swapped between result registers, move through a spare register
  (`File::move_safe`, `File::move_answers`, `File::rescue` in
  bytes_level_lower.hthr, zero axioms).

Since 2026-12-04 its frame grows past eight slots: a routine whose values
reach 24 has as many slots as values (up to 256, `Routine::slot_cap`), slots
from 16 on reached by the disp32 stack forms (`StackStoreFar` /
`StackLoadFar`, `slot_spill` / `slot_reload` in x86_64_stack_runs.hthr, used
by `frame_step` and `List::spills` / `reloads`), and a frame past 120 bytes
opened and closed by `add rsp, imm32` (`frame_allocate_at`, proved by
`frame_lowered` / `frame_raised` arithmetically). A routine under 24 values
keeps the eight-slot cap, so its room (sized at the cap) and its bytes are
as before. `wide24` (ten slots, a 128-byte frame) and `wide32` (slots 16
and 17 and its saves by disp32) compile, certify and run natively
(crates/cli/tests/native_owned.rs); `crossed_wide_runs` in the probes.

What remains is cost, not a refusal:

- **Cost under the kernel.** A plan is a few hundred thousand kernel steps
  per small routine; a `refl` probe gets about a million. Real kernels are
  planned by the compiler (`compile-x86`), not in closed theorems.

Probes: `lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr`.
Related: [[function-ir-values-in-kept-registers]], [[planner-branch-output-from-call]]
(the FunctionIR planner's counterparts), [[bytes-level-translation]] (item 5's
entry 6, the refusal report), [[owned-lifted-loop-words-past-eight]] (a
routine of nine words, which no plan can take; a loop's dead words are now
trimmed after placement).

## Log

- 2026-12-01: filed. The first planner used only the caller-saved pool, never
  folded, never shortened, and lost RAX across calls.
- 2026-12-02: the planner above. Findings on the way, each fixed in the
  planner: a folded constant cannot be a compare's left operand nor a
  subtraction's or bitwise node's right one (the lowering loads neither), so
  those reads keep it in a register (`node_hard`); a loop's close clobbered a
  next word placed in a later state word's register (`PlanCx::avoid`); a hinted
  register was tried twice. The ownership customers (owned_customers, surface,
  placement probes) plan and lower as before.
- 2026-12-03: Frame slots: the planner's last rungs spill along a routine's top level (`plan_top`, `Top`), into the `Slot` place of [[bytes-level-frame-slot-place]]. The value stored is a whole word read later that no slot holds, the one read again furthest ahead. A store runs before a node finds no free register, or when the search fails. RAX (and an extra answer's register) holding a word read after a call is stored before that call. The header's `CallSlots` counts the call saves and the frame slots, with the frame slots numbered above the saves. `wide_n(15)` (sixteen live) and `twice` (an answer past a later call) now plan, lower and run. `crowd` (twenty live, four chained calls whose answers are all read after) runs at the spill rung's placement, which is pinned as a literal; the walk alone is about 0.8M kernel steps, and the full ladder doesn't fit a `refl`. `Program::plan_refusal` reports the spill rung too, naming a frame past its cap. Remaining: no spills inside arms or passes, the eight-slot cap, the loop cycle.
- 2026-12-03: A return tuple's answer close: `scan` (`→ (kind: u64, next: u64)`, `next` a loop call's answer in one arm) is refused at routine 0, "its answer: the words (4, 5) cannot be moved to the result registers, where rdx holds 5"; `second_kind` (two calls of it) likewise. Both check, place and run (lib/_tests/lang/ownership/owned_multifn_tuples_tests.hthr). Listed above.
- 2026-12-03: Arms and passes spill; moves are cycle-safe. `scan` and `second_kind` lower and run natively (`scan` with its certificate kernel-checked; the `refl` lowering of both is past the probe budget). A swap loop and swapped two-word answers lower (`swap`, `flip`). An arm and a pass past the registers lower and run (`arm_wide`, `pass_wide`, `pass_kept`, the last two at pinned placements). `mix4`, a SHA-like loop with twenty live words, runs natively. On the way, the emission stopped taking frame moves after a leaf's last instruction, so the moves heading a `no` arm are its own; and the rescue's spare register is chosen among those the moves do not write (the full result-register list left none). Remaining: the eight-slot cap (above).
- 2026-12-03: Merged with master's inlined loops and staged certificate. The staged lemmas (bytes_level_staged.hthr, crates/cli/src/owned/staged.rs) follow the unified framed emission: `Body::emit_by_seq_of`, `Body::emit_by_branch_of` and `Body::emit_by_loop_of` are framed (a branch and a loop after the moves heading them), `Body::staged` is one framed walk, and `emit_whole_of` / `staged_framed` are gone. `scan` certifies on the merge. `wide24` (one bounds test, its loads in the arm) now spills in that arm and is refused at the frame ("it needs 10 slots … past the 8 a routine has"), no longer for want of a register in the arm ([[owned-wide-guarded-reads-cost]]).
- 2026-12-04: Lifted (this round): the disp32 stack forms (`SpillFar` / `ReloadFar`, asm items 17/18, decoded and round-tripped, linux wp), a slot item choosing disp8 below slot 16 and disp32 from it (`slot_spill` / `slot_reload`, in `frame_step` and `List::spills` / `reloads`, bound `far_slots()`), an imm32 frame past 120 bytes with arithmetic `frame_lowered` / `frame_raised` (the fourteen-word enumerations are gone), FunctionIR's `slots <= 8` widened to `frame_slots_most()` (256), and `Routine::slot_cap` the routine's values (to 256) where they reach 24, eight otherwise (so existing routines' rooms and bytes are unchanged). The planner's frame moves use the same bound (`Top::move` passed 16). `wide24` moved from the refusal test to the running ones; `wide32` added (disp32 slots and saves). Closing: the remaining item is kernel cost.
