---
title: The call contract tracked on fuel: claims with lower bounds, Site::Tracks, room by call depth
status: closed
labels: [native,x86,linux,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-25
updated: 2026-12-24
---

The coordinator's round on the call contract (docs/language/ownership-design.md §17.7): the contract tracked on fuel. Three things were wrong with `Site::Meets` (`lib/std/arch/x86_64/x86_64_call_contract.hthr`) and are fixed together: its going clause is a universal over every reachable state, which no region theorem proves; the generic region theorems are over `Site::Moves`, so a region holding a system call cannot cite them; and a routine's room is fixed for every fuel, so recursion cannot be stated.

## Scope, in order (each landed and pushed before the next)

- **A.** Fuel is spent where the machine takes a counted step: a loop's first pass at the loop's own fuel, each turn back costs one; a call costs one. `Site::Performs` gains a lower bound `least` on machine steps, with its bind (counts and bounds add).
- **B.** The generic theorems in claim form (`EmitsBy`, `may_emit_by_seq`, `branch_emits_by`, `call_step_by`, `File::emit_call_steps_by`, `function_runs_by`, `Site::loop_iterates`, `Site::Returns`), their present statements instances at no system call and bound zero; every certificate unchanged.
- **C.** `Site::Tracks` (for every fuel, the code performs the goal read off the meaning: done, exited, going with the lower bound, stuck nothing); `MeetsDone` and `MeetsExited` as its readings; room by routine and call depth (`room(f, peak)`); the lending law inside `Site::Entering`, `io.Answerable()` only where used; the lowering re-proved to `Tracks`; recursion admitted with a probe and a control.
- **D.** `MeetsGoing` restated with the stuck alternative, and `Tracks → Meets` proved once, by determinism between system calls.
- **E.** Only if A to D land: the `Sys` node and `Exit`.

## Done when

A to D landed with `scripts/linked --check` unchanged and `HEATHER_PR_NATIVE=all scripts/test --pr` green at each; §17.7 written; E landed or what remains of it stated exactly.

## What it assumes from elsewhere

- **[[bytes-level-lowering-world]]**'s last log entry is the design ground (the coordinator's six questions).
- **[[bytes-level-lowering-recursion]]** stays open for the out-of-room outcome (the old compiler's exit 139), which this round does not give a meaning.

## Log

- 2026-11-25: **A landed** (items 1 and 2). Fuel is spent where the machine takes a counted step: `loop_run` is `loop_pass` at the loop's own fuel then `loop_later`, whose `Succ` case is the turn back (`bytes_level.hthr`); a call costs one as before. Termination stays structural (`loop_later` recurses on fuel, `loop_pass` takes what follows as an argument). Re-proved over the three: `loop_run_below` (fuel), `_canonical`, `_renames`, `loop_run_io`, `loop_run_no_exit` (routines) and `loop_holds_of` (scope: now `PassesHold` at `Succ(fuel)`, one pass more than the fuel), each as a pass lemma, a `later` induction and the run. Probes: `countdown(3)` is going at fuel 2 and done at 3 (was 3 and 4); new `countdown_one_pass` (one pass done at the call's fuel alone).

    `Site::Performs` carries `least` and moved to `x86_64_stack_runs`, generic over a world type and a `Kernel<M, W>` (what a system call does: `resumes` with its monotonicity), because the generic theorems' modules cannot import the Linux world (hand-listed module sets in `crates/elab/tests`) nor the contract (its `Answer`/`Value` collide with FunctionIR's). The contract's Linux step is its one instance, `Site::linux_kernel`; `Site::LinuxPerforms` is the claim there. Lemmas, once: `performs_less`, `performs_up`, `performs_more`, `performs_weaken`, `performs_prefix` (counted steps before), `performs_after` (uncounted steps before), `performs_steps` (a machine run is a claim at bound zero), and `performs_bind` (counts and bounds add; calls as `calls2 + calls` so a first claim at none reduces). Probes: `linux_bind` and the control `steps_not_counted` (uncounted steps do not give bound one) in `x86_64_call_contract_tests`.

    Deviation reported to the coordinator: at the top the going bound is `n - 1`, not `n` — the first CALL of the chain is the caller's instruction, before `Site::Entering`'s state.

    Verified (tree at the A commit): `scripts/linked --check` every export unchanged; `HEATHER_PR_NATIVE=all scripts/test --pr`: `== suite: 4139 passed, 0 failed, 3 ignored ==`.
- 2026-11-26: **B landed** (item 5). The generic theorems are stated once, in claim form (`Site::Claims` at a `Kernel<M, W>`, a world clause `World: S → W → Type`, at most `calls` system calls and at least `least` machine steps), and their former statements are one-line instances at the quiet kernel (`Kernel::none`), the world `True`, no system call and bound zero: `EmitsBy`/`MayEmitBy` (of `EmitsClaim`/`MayEmitClaim`, `emits_of_claim`/`may_emit_of_claim`), `may_emit_by_seq` (of `may_emit_claim_seq`), `branch_emits_by` (of `branch_emits_claim`), `call_step_by` (of `call_step_claim`), `File::emit_call_steps_by` (of `File::emit_call_steps_claim`), `function_runs_by` (of `function_runs_claim`), `Site::loop_iterates` (of `Site::loop_iterates_claim`), `loop_body_runs_by` (of `loop_body_runs_claim`) and `Site::returns_by` (of `ReturnsClaim` via `returns_claim_of`/`returns_by_claim`, `Site::returns_of_quiet`). `Site::moves_test_by` is re-proved through `test_by_steps`. The stack-runs side gained, once: `Kernel::none`, `Arrived`, `Claims`, `claims_of_moves`/`moves_of_claims`, `claims_trans`, `claims_weaken`, `claims_carry`, `claims_loosen`, `claims_absurd`, `claims_jump_item` and `claims_call` (each the one counted step: a JMP back, a CALL), `claims_then`, `claims_after_moves`, `claims_test_by`, `claims_branch_by`, `performs_none`, `moves_of_quiet`, `returns_of_quiet`. Deleted as duplicates: `call_returns`, `call_emits`, `function_runs_saved` (now `function_runs_saved_claim`).

      The two kernel-write facts the claims need are in the contract module, from the Loan (`Spans::Window`, `Site::window_keeps_code`, `Site::resumes_resident`); no `ClauseStable` law for kernel writes was added (one instance needs it). Probes: `heap_call_step_claim` and `plain_loop_counted` (`function_ir_lower_calls_tests`: a CALL and a loop's turn counted), `linux_bind` and the control `steps_not_counted` (`x86_64_call_contract_tests`).

      Every certificate unchanged: `scripts/linked --check` exit 0, the 20 exports unchanged. Verified: `HEATHER_PR_NATIVE=all scripts/test --pr`: `== suite: 4139 passed, 0 failed, 3 ignored ==`.
- 2026-11-26: **C landed** (items 3, 6 and 7).

  The clause: `Site::Tracks` says that at every fuel, from the entry, the code performs the state read off the meaning (`Site::Reached`):
  - Done: returned, at least 0 steps.
  - Exited: at the exit call, in its world, at least 0 steps.
  - Going(o): in world `o`, at least `n - 1` steps (`going_least`).
  - Stuck: nothing.

  `io.Answerable()` is asked in that clause only. `Site::MeetsDone` and `Site::MeetsExited` are its readings (`Site::tracks_done`, `Site::tracks_exited`). `Site::MeetsGoing` is restated with the stuck alternative; it is proved in D.

  The lending law (item 7): `Site::Entering` takes the Loan and `lent: Type` (the bytes level's `blocks.Lent(spans)`) as hypotheses of the clause.

  Room by depth (item 6): the premise is `room(f, peak(n, f, args, heap, io)) <= i`. `Body::peak`, `program_peaks` and `run_peak` are defined beside `run` by the run's own recursion, and `run` is unchanged. The lowering no longer checks room. `RoomLaw` is the table law, and `depth_rooms` is lawful for every program (`depth_rooms_lawful`). Emission's call bound is the routine count, so callee < caller is dropped.

  The lowering, re-proved to `Tracks` (`lower_program_tracks`, under any lawful table):
  - Done: `program_returns`, its callees at the table's depth below (`peak_answers`).
  - Going: `program_goes`, built from `Body::emit_goes`, `routine_goes` and `function_enters_claim`. Its parts are the call's CALL and the callee going (`call_heap_goes`, with the hand-off kernel `into_callee`), the arm (`branch_heap_goes`), and the loop's turns (`plain_passes_goes`). The going facts are read off the run (`Body::goes_of`), and the world is unchanged while going (`program_going_quiet`).
  - Exited: vacuous.

  `lower_program_meets_done` and `lower_program_meets_exited` are now one-line instances at `depth_rooms`.

  Deleted: `routine_rooms` and `rooms_after`, the emission's `Routine::roomy` check, and `Body::fits`.

  Probes (`bytes_level_routines_tests`): `lend_tracks` and `both_tracks`. The recursion probe is `down` (calls itself): `down_lowers`; done with zero at fuel 3 from 2; still going at fuel 2; `run_peak` 2; `down_tracks`. Its control is `down_no_constant_room`: no table constant in the depth is lawful for it.

  Not done: the out-of-room outcome (the old compiler's exit 139) has no meaning. It stays with [[bytes-level-lowering-recursion]].

  Deviation: `routine_rooms` is not kept as an instance. For an acyclic program the depth table is constant past its height, but I have not proved it equal to `routine_rooms`.

  §17.7 written in docs/language/ownership-design.md.

  Owed and filed: for a program whose calls do not cycle, the depth table stops changing past the call graph's height, so one room suffices at every fuel. The lemma is not short (a strong induction on the routine index over `callee_room`'s congruence), so it is filed in [[bytes-level-lowering-recursion]]. The probes `lend_rooms_settle` (constant by evaluation from depth one) and `lend_rooms_grow` (smaller at depth zero) cover it for now.

  The contract's comment on `going_least` gives the `n - 1` reason in the coordinator's words.

  Verified (tree at the C commit): `scripts/linked --check` exit 0, every export unchanged. `HEATHER_PR_NATIVE=all scripts/test --pr`: `== suite: 4139 passed, 0 failed, 3 ignored ==`. The settle probes were added after it and checked with `heather check --expectations`.
- 2026-11-26: **D landed** (item 4).

  `Site::MeetsGoing` is restated with the stuck alternative: every world the code reaches in `j` steps before it returns, at fuel `j + 1` with its room, is a prefix of a history the meaning reaches, or the meaning gets stuck. `Site::tracks_meets` proves `Tracks → Meets` once, with three parts: `tracks_done`, `tracks_exited`, and `tracks_going`.

  `tracks_going` rests on:
  - `Site::steps_meet`: a path and the steps of a claim from alike states.
  - `Site::performs_reaches`: a claim at Linux reaches its goal on a branch whose world extends the start's.
  - `Site::goal_meets` and `Site::performs_meet`: the path ends at or before the goal, or passes it, which is more than the claim's lower bound.
  - `Site::passed_not_reached`: a passed goal is neither a return nor an exit.
  - `Site::reached_history`.

  Determinism is needed only up to the state's defined components, and it is the Linux instance's facts that supply it (`step_respects_defined`, `syscall_excludes_step`, `asks_meet`, `linux_answered_respects`), in two lemmas. No law was added on `Kernel`. `extends_refl` and `extends_trans` moved from `bytes_level.hthr` to the contract. The contract now imports `linux_x86_64_determinism` and `x86_64_step_forms` (no Rust closure list names it).

  `lower_program_meets` is one line. The recursive probe has the whole contract (`down_meets`). Notes are logged in [[linux-sim-divergence]] (`Tracks` is stronger than `Sim`) and [[call-contract-whole-program]] (how `Tracks` gives `RunsAs`, and what remains). §17.7 is extended.

  Cost: `Site::performs_meet` is the dearest declaration of the round by an order of magnitude over the rest of the contract. It is a case split over the claim's branch and the path's steps, and its cost is the elaboration of the nested motives.

  Verified: `scripts/linked --check` exit 0, every export unchanged. `HEATHER_PR_NATIVE=all scripts/test --pr`: `== suite: 4139 passed, 0 failed, 3 ignored ==`.
- 2026-11-26: **E not started; what remains, exactly.** A to D are green, but E does not fit this round. It needs the done side of the lowering re-proved in claim form at the Linux kernel, and today that side is only cited at its quiet instances. What it takes:

  1. **Emission.** `Body::fresh` and `Body::emit` accept `Sys` and `Exit`. `Sys` becomes the request's words moved into RAX/RDI/RSI/RDX and `SYSCALL`, with the answer moved back. `Exit` becomes RAX = 60, RDI = status, `SYSCALL`.
  2. **Facts with worlds.** `Body::Holds` and `Body::Goes` carry the world (`Io`) beside the heap, and `Sys(call)` holds where the meaning's `SysCall::run` steps the world.
  3. **The region theorems at `Site::linux_kernel`, at world `Io`.** `Body::emit_emits` as an `EmitsClaim` at the Linux kernel, counting system calls. Its parts are the generic claim forms B built (`may_emit_claim_seq`, `branch_emits_claim`, `call_step_claim`, `Site::loop_iterates_claim`, `function_runs_claim`), plus one new step: `Sys`'s `SYSCALL` as a claim (`kernel.resumes`). The same goes for `Body::emit_goes`.
  4. **The routine and program inductions at the Linux kernel.** `program_returns` and `program_goes` lose `program_quiet` and `program_going_quiet`; the world is tracked instead. The exited reading is no longer vacuous: an `Exit` node's claim reaches `Site::Reached`'s exited state.
  5. **Probes.** The language's `write` and `exit` programs (`bytes_level_tests`) lowered and tracked, with a control that one asking a request Linux refuses is stuck.
- 2026-12-24: Closed: merged into [[bytes-level-out-of-room]]. Its claim, the right answer or the one stop, is the theorem wanted there
