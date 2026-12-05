---
title: owned I/O: a function cannot allocate a buffer (Fresh is not placed)
status: open
labels: [ownership,io,native,allocation]
area: heather-in-heather
milestone: [nh-ownership]
code: lib/lang/ownership/placement.hthr:903 @ 123ffb6
created: 2026-12-03
updated: 2026-12-05
---

An I/O `owned fn` takes its buffer from the caller: `heather
compile-owned … --arg zeros:4096` pre-allocates it in the ELF's prelude.
There is no way for the function to allocate one (`Stmt::Fresh` is
outside placement's fragment, `place_why` fault 8), so a program's memory
is fixed at build time, and a filter that needs a buffer sized by its
input (a line longer than the buffer, `sort`) cannot be written.

Wanted: `Fresh` placed against a bump allocator in the bytes level (or an
`mmap`/`brk` system call as a world statement), with the checker's
ownership of the fresh sequence carried to the lowering.

## Why this is a milestone, not a placement case (survey 2026-12-04)

This is M3's "`Fresh` + allocator" (docs/language/ownership-design.md §5),
and it crosses every layer of `ownership_end_to_end`
(lib/lang/ownership/placement_sound.hthr). Each layer below states what it
assumes today that a fresh object breaks, at `@ 123ffb6`.

1. **Surface.** No `owned fn` form emits `Stmt::Fresh`: `owned.hthr` only
   erases and quotes one (`erase_stmt`, `qk_fresh`). The checker and level 2
   already know it (`checker.hthr` `Fresh`, `run.hthr`: a new live block,
   its cell owning it).
2. **Placement's stage invariant** (lib/lang/ownership/placement_seam.hthr).
   `CellsGood` says every cell is live and *no cell owns a reference*;
   `HeapEvolves.live` says a step keeps exactly the live blocks;
   `death_goal` (placement_stages.hthr) proves `Death` a no-op from
   `CellsGood`. A fresh object is an owning cell, it adds a live block, and
   its owner's `Death` kills it. Every stage that reads `rel.good` for
   liveness (placement_body, placement_call, placement_routine,
   placement_store_shape: ~80 uses) and every use of `.live`/`.evolves`
   moves with these.
3. **The injection.** `HeapInjects` maps a live level-2 block to a *whole*
   bytes-level block whose bytes are exactly its encoding, and does not say
   the image is below the heap's block count; a new block needs an image no
   live block (an empty one included) already has.
4. **The bytes level** has no node that makes a block, and is placeless by
   design (bytes_level.hthr header; `run_renames`,
   bytes_level_renames.hthr): a node that picks "the next block number"
   observes the numbering, and on `Heap` it is not even extensional (a
   trailing empty block reads like no block).
5. **The x86 contract fixes memory at entry.** `Injected.sizes`
   (x86_64_memory_contract.hthr:1752) says every block's length *is* its
   span's size, and `Site::Entering` (x86_64_call_contract.hthr:295) uses one
   `spans` for both the `Loan` and the `Injected` heap. A block that did not
   exist at entry has span size 0, so it can never be given bytes: the
   lowering cannot prove any growing heap, whatever the allocator.
6. **Exhaustion.** Level 2's `Fresh` never fails; any real arena does. A
   stop has to live somewhere in the composed statement, as `OutOfRoom`
   does for the stack (§17.9).

## Designs weighed

- **R — a real block, bounded by the machine (recommended).** The bytes
  level gets a node that makes a zero-filled block (zero, not undefined, so
  `Fresh(c, n, 0)` needs no fill loop; a non-zero `v` is a store loop or
  stays refused). Level 2 and the bytes level both allocate without bound;
  only the machine runs out, as a second resource stop beside the stack's
  `OutOfRoom`, so the placement seam keeps `Done ↔ Done`. The lowering's
  heap clause becomes "injected under spans that grow from an arena span of
  the loan, the bump word at the arena's head, the arena past it zero";
  `Loan::sub` already gives a loan of pieces inside lent spans. Cost: the
  contract (`Injected` vs `Loan` spans), every node lemma restated over the
  grown spans, the start code reserving and initializing the arena, and the
  placement invariant work of items 2–3.
- **A — windows of a hidden arena, placed.** Bytes level and lowering
  untouched; placement threads an arena reference (and bump) through every
  routine and call, and `HeapInjects` maps a level-2 block to a window
  (`inj: Nat → Loc`). Cost: every memory lemma in placement shifts by the
  window's base, the hidden parameter changes every routine's signature and
  `place_complete`, and exhaustion becomes a stop *in* `PlacementSound`
  (a third outcome threaded through every composition in placement_top).
- **S — a slab table.** Reserve blocks of a fixed capacity at entry, a table
  of references to them, `Fresh` a `LoadRef` from the table. No new node and
  no contract change, but `HeapInjects` must allow a prefix, allocations are
  capped in size and count, and the table is threaded like A's arena.

R keeps each layer's job: allocation is unbounded where the meaning is, and
the one place memory is finite is the one that already has a resource stop.

## Staged plan (R)

Each stage merges on its own, zero axioms, existing programs unchanged.

1. **Surface + level 2.** An `owned fn` form for a zero-filled buffer
   (e.g. `List::replicate(n, 0u8)`) reflected as `Stmt::Fresh`, no `Death`
   for its owner (a bump arena never frees); checked, run at level 2 by
   `refl`, refused by `place` with fault 8. (Touches `owned.hthr`.)
2. **Placement invariant.** `CellsGood` admits owning cells; `Death` may
   kill; `HeapEvolves.live` becomes "live after ⇒ live before, or made by
   this step"; `HeapInjects` gains "every live image is below the block
   count". No new statement placed yet: the existing proofs re-proved under
   the weaker invariant.
3. **Bytes-level node** (`Alloc(output, length)`: a zero block at the block
   count, its reference at `output`), validity, fuel monotonicity,
   `run_renames` restricted or generalized; the lowering refuses it (as it
   refuses `Copy`).
4. **`Fresh` placed** (`Fresh(c, n, v)` with `v` a zero literal of the
   element's code → `Alloc(n · size)`), its stage, `place_complete`.
5. **Contract and lowering**: the grown-spans heap clause, the arena stop,
   the node's x86 code (load bump, add, compare, store), start code and ELF
   arena; `compile-owned` certifies a filter that allocates its own buffer.

Stages 2 and 5 are the large ones (each thousands of lines across many
files). docs/language/ownership-design.md §4's guardrails apply: an oracle
for the stage-2 invariant before its proof.

## Progress (2026-12-05)

- **Stage 1 done.** `List::replicate(n, 0u8)` in an `owned fn` reflects as
  `Stmt::Fresh` (no `Death` for its owner); it checks, runs at level 2 by
  `refl`, and `place` refuses it with fault 8 (`lib/_tests/lang/ownership/owned_fresh_tests.hthr`).
- **Level 2 fix found on the way.** A probe showed a dead reference handed
  on unread (a call argument, a returned result) was not stuck at level 2,
  so a stage could not learn a cell live from level 2 going on. Now
  `Cell::lend_all` and `Run::answer` are stuck on a dead value;
  `check_sound` re-proved.
- **Stage 2 done** (zero axioms: `ownership_end_to_end`). In
  `placement_seam`: `CellsGood` is only "below the heap's end" (owning
  cells admitted); `SlotHolds` constrains a slot where its cell is live or
  it is a word (`slot_live`); `HeapEvolves.live` is "live after ⇒ live
  before, or past the old end", `inj_extends` keeps images only of blocks
  still live; `HeapInjects` puts every live image below the block count.
  `StageRel` gained `base`, `args` (`ArgsOld`), `owners` (`OwnersNew`: a
  death kills only a block the activation made) and `fits` (`EnvFits`: a
  yield copies a dead cell's slot like a live one); `StepTo` gained `stays`
  (blocks older than the activation stay live); `AnswerRel` gained `made`
  and `stays`. `stage_death` may now kill an owning cell. Every placement
  soundness theorem re-proved; `place` still places no `Fresh`, so no
  program changes.
- Next: Stage 3 (bytes-level `Alloc` node).

## Related
- [[owned-ergonomics-and-magick]]
