---
title: The bytes level's loop: a pass ends per arm in going on or leaving (no flag word)
status: open
labels: [native,x86,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-26
updated: 2026-12-02
---

The bytes level's `Loop` has one `next` for going on and for leaving, its outputs are the whole state, and the lowering tests an exit bit only where a comparison made it. A source loop is a function whose arms end in a `Jump` (go on, with the next values) or a `Ret` (leave, with the results), so translating one costs a flag word set on each path, a compare of the flag at the end of each pass, and the tail after the loop copied into every arm that leaves. The end-to-end slice measured it on `count_newlines` and `copy_window` (design note §25), and it is the same cost the comparison with the old pipeline showed on every loop row (§17.8: one more instruction per continuing pass, six to ten bytes per loop).

## What is wanted

A pass that ends, per arm, in going on with the next values or leaving with the outputs: the loop's body is a tree of branches whose leaves say which. Then a `Jump` is a leaf that goes on, a `Ret` inside the loop is a leaf that leaves, no flag word exists, and the lowering's tail is one conditional jump per leaving arm (forward) and one jump back per continuing arm.

## The same need at a join

A source join one of whose arms leaves (a `Ret` or a `Jump` inside the arm, the surface's early return) has the same shape: the bytes level's branch wants both arms to yield its outputs, so the translation copies what follows the join into the arm that goes on. Where both arms yield there is nothing to copy (the branch binds its outputs and what follows is placed once); where one leaves, a leaf that leaves the routine or the pass is what is missing. So the form wanted is one notion of leaf for a routine's body: yield to the join, go on to the next pass, leave with the outputs.

## Constraints

- One loop form. The present one is the instance whose body has a single test at its end; it is restated as that instance or its programs are rewritten, not kept beside the new form.
- Fuel is spent at the back edge, as now (§17.7).
- The assembler model lands a `Jcc` only forward (`issues/asm-landing-both-ways.md`); the layout must not need a backward one.
- Statement and a test by evaluation first (§24): the form, its meaning, the lowering's layout, and the slice's two loops lowered by evaluation with their bytes compared, reported before the lowering's theorem is re-proved.

## When

After [[bytes-level-out-of-room]], which is in the same modules.

## Done when

`count_newlines`' and `copy_window`'s loops from the slice lower with no flag word, the loop rows of `scripts/bytes-level-compare` are no longer than the old pipeline's, and the lowering's theorem covers the form.

## Log

- 2026-12-02: Step 1, the statement and the test by evaluation (branch `claude/ownership-m1-3-loop-exits-wip`, after the out-of-room stop landed in #857).
  - **The form**: `Body` gains two leaves, `Again(next)` (go on with the values at `next` as the next state) and `Leave(values)` (leave the loop with them); `Loop(inputs, parameters, pass, outputs)` drops `exit`/`next`. A loop's body is read in *pass position* (`Body::pass`): a sequence's first part straight and its rest in pass position, a branch's arms in pass position, a leaf's turn, an exit as straight; anything else there, and a leaf in straight position, is stuck and invalid (`Body::check_pass`). The old loop is the instance `exit_tested(body, exit, next) = Seq(body, Branch(exit, Leave(next), Again(next)))`; the tests that built loops are restated through it. Fuel is spent at the back edge as before (`loop_later`). Yield is a straight region's completion (a sequence's first part, a branch both of whose arms yield).
  - **No mutual inductive and no mutual function**: `Body::run`, `Body::check`, `Body::peak`, the emission (`Body::emit_by`/`emit_pass`) and the lowering's facts (`Holds`/`PassHolds`, `Stops`/`PassStops`) are each one structural recursion returning a record of both readings (`Readings`, `Checks`, `PeakReadings`, `Emissions`, `HoldsReadings`, `StopsReadings`), projected by the old names, so `Seq(a, b).run(…)` still unfolds to `a.run(…).then(…)` by `refl`. Heather has mutual families but a mutual `fn` group needs `decreases` (measure-lowered, losing the definitional unfolding the lowering's proofs use).
  - **The layout** (`Body::emissions`): the loop is the inputs' moves, H, the pass, J. In pass position a branch tests its bit and jumps forward to the arm laid out second (the one that leaves, where only one does, so it can fall through to J), or, where an arm is a `Leave` moving nothing, straight to J; a branch reserves one label either way. `Again` is its moves and `JMP H` (the step the fuel pays); `Leave` its moves and `JMP J`, or nothing where laid out last. No backward `Jcc`.
  - **The translations**: `place` (ownership) ends a loop's `Jump` path at `Again` and its `Ret` path at `Leave` after their copies, with no flag word and no end-of-pass test. FunctionIR's counted loop (`counted_pass`) tests the counter at H (the old pipeline's layout), leaves the counter in place where `exhausted` is unread (so that leaf is bare: one `Jcc` to J), and sinks the exit test into the pass (`sink_after`): where the body ends at a branch both of whose arms decide the exit bit by constants, with the nodes after the join carried into the arms and a constant evaluation deciding the bit, each arm ends at the leaf it picks; where the nodes after the join decide it alone, the leaf goes after the join.
  - **Tests by evaluation** (`bytes_level_exits_tests`): a loop with its test at the head (going at fuel 3 from 3, done at 4 with 0, from 0 at fuel 1), one with two leaves leaving with different values (6 and 99), controls (a leaf in straight position stuck and invalid; a pass path with no leaf; a leaf of the wrong count), and both forms lowered and run on the guard probes' machine (return 0; 31 bytes each).
  - **The gate**, `scripts/bytes-level-compare` over every export row, the lowering's theorems stripped in a scratch copy for evaluation only: every row that differs is shorter than the old pipeline's and no other row moved. Loop rows: `count_newlines` 291 → 258 bytes, `raise_span` and `list_raise_letters` 317 → 284, `copy_span` 217 → 191, `copy_window` 313 → 287; `sha256_compress` 8172 → 8061, `sha256_update` 8949 → 8860, `sha256_finish` 9575 → 9456 (each differing routine shorter). No flag word in any pass: `count_newlines`' loop is `H: cmp r9,0; je X; …; jae E; …; add r9,-1; jmp H; E: …; jmp J; X: …; J:` (the `mov r9d,0/1` left is the loop's `exhausted` output, which FunctionIR's program reads after it). The probe chooses short jumps itself (every label short where that lowers, else rounds of the labels every jump reaches in a byte), since the old placement's hints are renumbered only where labels match.
  - **The slice**: `place` puts no flag word in `count_newlines`' or `copy_window`'s loop (placement_tests `nl_lowers`, `cw_lowers`; surface_tests `count_newlines_lowers_x86`, `copy_span_lowers_x86` and the bytes-level runs pass by evaluation at the placements less the flag constants' and the end-of-pass test's entries).
  - `scan_token` and `scan_tokens` were not measured: evaluating their lowering more than once (the probe's short-jump rounds) exceeds this container's memory; `compare_report_light` (one round) is there for a larger machine.
  - Not here: a join one of whose arms leaves still has what follows copied into the arm that yields (the issue's second section); a leaf that yields to a join inside a pass would need a third reading.


## Handoff (2026-12-02): re-proving

Done on the branch: `bytes_level` (the form), `bytes_level_fuel` and `bytes_level_canonical` re-proved (one induction proving both readings, `Body::readings_below`, `Body::readings_canonical`); `bytes_level_renames` unchanged and green; in `bytes_level_lower` the statements are restated (`PassesHold`/`PassStop`/`LaterStop`/`PassesStop` over a pass's outcome: whether its leaf goes on, the words it carries; `Body::PassHolds`, `Body::PassStops`) and the history lemmas re-proved (`Body::readings_extend`, `Body::readings_stop_extend`, `passes_extend`, `pass_stop_extends`).

Left in `bytes_level_lower` (12 theorems, `scripts`-free check of the module lists them): the done side `plain_step`, `plain_passes`, `plain_loop_emits`, `plain_close_emits`, `loop_heap_emits`, `Body::emit_emits`, and the stop side `plain_pass_stops`, `plain_passes_stops`, `plain_loop_stops`, `plain_close_stops`, `loop_heap_stops`, `Body::emit_stops`. The plan: `Body::emit_emits` becomes one induction proving the straight claim and a pass claim (from the pass's start, `PassHolds` at the valuation with the ceiling: the code arrives at H with the carried words in the state registers where the leaf goes on, at J where it leaves; `last` gives J = the pass's end), the leaves from `plain_turns_claim` (moves, `JMP H`) and `plain_leaves` (moves, `JMP J` or fall-through), a pass branch in its four layouts (normal; swapped, the test negated; a bare `Leave` arm as the `Jcc` to J on either side) from the conditional's claim lemmas `branch_heap_emits` uses. `plain_step` then takes the pass claim in place of the body claim and the fixed tail; `plain_close_emits` goes (the tail is the leaves'). The stop side the same with `PassStops`. Then `bytes_level_scope` (the run's and the pass's meaning to `Holds`/`PassHolds`/`Stops`/`PassStops`, the `Loop` arms), `bytes_level_routines` (the `Loop` arms of `emit_by_plain` and the guarded family), `bytes_level_from_function_ir_sound` (the counted loop's translation, `sink_after`'s semantics: a sequence's trailing leaf moved into a branch's arms, and a branch on a bit the arm's constants decide), and the placement proofs (`placement_leave`: `Leave::ret`/`jump` end at the leaves; `placement_routine`: the loop's passes; `place_complete`: `place` still answers).

Staging used for the gate: a scratch copy of `lib/` with the theorems of `bytes_level_lower`/`_scope`/`_routines` (and the placement modules the tests import) stripped, so `heather eval` runs the real definitions; never committed.

**Before going on, rebase onto master.** Master gained (#858–#860, parallel sessions) a bytes-level register planner (`bytes_level_plan.hthr`, which walks `Body` and needs the `Again`/`Leave` arms and the 4-field `Loop`, and should plan a pass in the emission's order: an arm that leaves after one that goes on), changes to `placement.hthr`/`placement_body`/`placement_leaves`/`placement_seam`, and new placements in `placement_tests`/`surface_tests` (likely replacing the hand-written ones this branch edited). `git merge-tree` shows textual conflicts there and in `bytes_level_compare.hthr`.
