---
title: The bytes level's loop: a pass ends per arm in going on or leaving (no flag word)
status: closed
labels: [native,x86,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-26
updated: 2026-12-06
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

## SwissTable pressure (2026-12-06)

In `lib/std/data/swiss_table.hthr`, switching `swiss_find_slot` and
`swiss_probe_insert` to `break;` (required so `induct` preserves `ih`; see
[[induct-join-point-ih-and-hyp-names]]) doubled every mutable loop variable
with a shadow exit word in `bytes_level`, pushing `swiss_find_slot` from 12 → 16
state words and `swiss_probe_insert` from 13 → 18 state words and exceeding
x86-64's GPR count in `Program::plan`. We had to manually fuse `found_slot` and
`avail_slot` into one tagged `res` and recompute `cap`/`mask_g` inside the loop
to drop back to 12 state words. Proper per-arm leaving leaves will remove both
the extra state words and the manual register-packing contortions.

## Log

- 2026-12-06: Landed: `Loop(inputs, parameters, body, outputs)`, a pass's body a tree of branches whose leaves are `Again(next)` (go on; fuel spent at the back edge) or `Leave(done)`; `Body::turn` reads which. Placement makes a `Jump` an `Again` leaf and a loop's `Ret` a `Leave` leaf, so no flag word and no shadow exit words; the lowering lays each leaving arm out as a forward `Jcc` to the after-loop label and each continuing arm as one jump back. The old single-test loop is the instance with one test at the end (FunctionIR's loops translate to it). Re-proved end to end, zero axioms (`placement_sound::ownership_end_to_end`, `owned_optimized::owned_end_to_end_arena`, `owned_spec::owned_end_to_end`).

  Measured (`scripts/bytes-level-compare`, total bytes / routine 0): count_newlines 297/279 before → 283/265 now (old pipeline 291/273); copy_window 323/227 → 309/213 (old 313/217). The `mov eax,0/1; cmp` left in count_newlines is FunctionIR's own exit bit, also in the old pipeline.

  `compile-owned` x86-64 sizes in `lib/std/data/swiss_table.hthr`: swiss_scan_group 537 → 383, swiss_find_slot 1046 → 800, swiss_probe_insert 1125 → 876, swiss_remove 1606 → 1360 (on the latest master, with its variable-shift control byte write, 1446 → 1200); `--run` answers unchanged. A loop with three `break;`s and six mutable words (`six_breaks`) was refused by `Program::plan` on master (no registers for routine 0) and is 279 bytes, certified, now.

  The join half (a leaf that leaves from inside a branch arm) is [[bytes-level-join-leaves]]. SwissTable's manual `res`/`cap` fusion can be undone now.
- 2026-12-06: Found by the PR lane before merge: the frame emitter's moves before a pass's leaf (or a pass-end branch whose arm is a bare leaf) took every leading `Slot` place, so a reload after a loop, or slots in a nested pass, were read inside the pass and the plan refused as a planner defect (`sort_u64`, `field_width`, SWAR `find_key`). Each `Again`/`Leave` now takes its moves and then one `Folded` place (`leaf_marked`), which the planner and the FunctionIR placement translation emit; no code changes size. Re-proved zero-axiom (`bytes_level_routines::lower_program_meets`, the three end-to-end theorems).
