---
title: owned I/O: a function cannot allocate a buffer (Alloc is not lowered)
status: closed
labels: [ownership,io,native,allocation]
area: heather-in-heather
milestone: [nh-ownership]
code: lib/lang/ownership/placement_fresh.hthr:1
created: 2026-12-03
updated: 2026-12-06
---

An I/O `owned fn` takes its buffer from the caller: `heather
compile-owned … --arg zeros:4096` pre-allocates it in the ELF's prelude.
There is no way for the function to allocate one (`Stmt::Fresh` is now
placed as the bytes level's `Alloc`, Stages 3–4 below, but the x86
lowering refuses `Alloc` until Stage 5), so a program's memory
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
- **Stage 3 done.** `Alloc(output, length, fill)` (`bytes_level.hthr`)
  makes a block of `length` copies of `fill`'s low byte at the heap's
  block count, defined and holding no reference (`bytes_memory`'s
  `Heap::alloc` and its lemmas), and binds its reference at `output`.
  Deviation from the plan: a third operand, the fill, so Stage 4 places
  any byte value, not only a zero literal. Validity takes the length and
  fill as words; a canonical heap stays canonical; fuel monotonicity
  covers it. `run_renames` is restricted to programs that make no block
  (`Program::allocates`), since a new block's number is the heap's count.
  The x86 lowering refuses it (`Instr::emit` answers `None`, as for
  `Copy`), so no compiled program changes. Probes:
  `lib/_tests/native/bytes_level/bytes_level_alloc_tests.hthr`.
- **Stage 4 done** (zero axioms: `placement_sound`, `stage_fresh`).
  `place` places `Fresh(c, n, v)` (`PEnv::fresh`) where `c` lays out as a
  sequence of one-byte elements, `n` is a `u64` and `v` is of the element's
  code: one `Alloc(next, n, v)`, the slot `[ref next, n]` (the count's own
  id is the length). Wider elements and narrower counts are still refused
  (fault 8). `placement_fresh.hthr` proves the stage (`StageFresh`, a leaf
  to an extended injection `fresh_inj`): the old blocks keep their images
  (each below the block count, so apart from the new block), the new
  object's encoding is the fill block (`fresh_bytes`, from the new
  `SeqLaid.made` law: `SeqNum.make_len`/`make_get`), and `HeapEvolves`,
  `ActWrites`, `Stays` and the new slot hold. The fragment admits the
  same `Fresh` (`Stmt::fragment`), and `place_complete` is re-proved over
  it (`pc_st_fresh`). Also found on the way:
  - **`RoomPast`** (placement_seam): a fresh object's image is the bytes
    level's next block, which level 2's stores must reach (`ActWrites`).
    `StageRel`, `AnswerRel` and the path ends carry "every block at or past
    the block count is writable", and `CallLowerAt`, `PlacementSound` and
    `EndClause` take it at entry. This adds a premise to `EndToEnd`, but
    one the lending can always meet: `Loan`'s conditions are all inside a
    span (`k < spans.size(b)`), so a lending marks the blocks past its
    arguments written with zero-size spans. The caller owes nothing new,
    and the shims' SAFETY text is unchanged.
  - A fresh sequence answered (`OFresh` of a sequence, e.g.
    `List::replicate(0u8, 3)` returned) is placed too; the fragment
    `place_complete` covers still excludes it (`Result::fragment`,
    `place_why` result fault 2).
  - `Seq::vec` makes a fresh value of its own fixed length, so it is no
    longer numbered (`Seq::vec_num` removed).
  Tests: `lib/_tests/lang/ownership/owned_fresh_tests.hthr` (`place`
  succeeds on `List::replicate(n, 0u8)`, no `place_why`/`place_diag`
  fault, the `Alloc` emitted, controls for a `u64` element and a `u32`
  count; the lowering still refuses: `lower_planned` is `None`).
- **Readiness for Stage 5** (contract and lowering):
  - *Grown spans.* The contract fixes the spans at entry
    (`site.Entering(…, blocks.Lent(spans), …)`, `Spans` a total table). An
    `Alloc` lowers to a bump of an arena pointer, so the contract needs a
    heap clause where the spans grow: the block at the count gets a span
    carved from the arena (`at` the old bump, `size` the length, written),
    and `Loan`'s `writable`/`stored`/`apart` must hold of it. `RoomPast`
    is the bytes-level half of this already: the lending's zero-size
    written spans past the arguments are the slots the arena fills.
  - *The arena stop.* Allocation is unbounded in meaning; the x86 code
    must compare the bump against the arena's end and stop spent as a
    guarded call does (`Site::OutOfRoom`, `stop_rooms`), so `EndClause`'s
    "or it stops spent" covers it.
  - *Fill.* The arena is zero-filled (ELF `.bss` or fresh `mmap`), so the
    first lowering may emit a zero fill only and refuse a non-zero `fill`
    (a byte loop later), as `place` already places any byte.
  - *Code.* Load bump, add the length, compare, store, bind the old bump
    as the reference; start code and the ELF image reserve the arena
    (`compile-owned`, `write-elf`); `run_renames` stays restricted unless
    the lowering's block numbering is generalized.
  - *Done when:* `compile-owned` certifies a filter that allocates its own
    buffer (e.g. a line reader sized by its input).
- **Stage 5, partly done** (zero axioms throughout):
  - *Grown spans, by prophecy* (#925, #928). Rather than growing the
    spans as the run goes, `Spans` carries `arena: Option<Arena>`
    (`head` the bump word's address, `end`, `word` the blocks it may lay
    out, `first` the first block it makes). The spans are chosen from the
    heap the run ends in: block `n ≥ first` lies at `spans.at(n)`, the
    next at `at(n) + size`, all below `end` (`bytes_level_arena`:
    `Chain`, `Consistent`, `ArenaConsistent`). These are downward closed
    along `Heap::Grows`, and every run only grows the heap
    (`bytes_level_grows`). `Injected` gains the arena's clause
    (`ArenaIn`: the bump word holds `at(count)`, the arena's unlaid bytes
    are zero). `None` is every existing program, so the linked shims and
    their SAFETY text are unchanged.
  - *The bump's code and claim* (#928). `bytes_level_alloc`'s
    `AllocCode` (load the bump, checked add, compare against `end`, JCC
    to the stop, store, the old bump as the reference) is proved by
    `Site::alloc_claims`: it either arrives with the registers
    `alloc_left` names and the bump stored at `bump + length`, or reaches
    the stop with memory untouched.
  - *The facts threaded.* `Allocs` (an `Alloc`'s fact) carries
    `ArenaRoom`: the arena's chain at the block it makes. It comes from
    consistency at the run's final heap, which `Body::holds_of`,
    `Routine::facts`, `RoutineAt`/`RoutineStopsAt`,
    `program_returns`/`stops`/`tracks` and `peak_answers` carry under a
    program flag `alloc` (a body that allocates only under
    `alloc = True`). `rooms_settled` asks that no routine allocate, so
    every lowered program reads `alloc = False` and no public statement
    changed. The refusal (`Program::refusal`, `compile-owned`'s stage
    report) now names the allocation.
  - *The bump lowered and proved at the leaf* (items 1–2 below, in part).
    `CallGuards` carries `arena: Option<ArenaCode>`. A leaf of one
    `Alloc` (`leaf_alloc`) is emitted by `emit_leaf_by`: the moves, then
    `emit_alloc` at the arena (`alloc_at`: the fill the known zero, the
    output and a scratch from the placement, the length held,
    `AllocCode::fits`). `alloc_emits` proves it meets `Leaf([Alloc])`'s
    meaning at `MayEmitNow`: the output's register the block's address,
    the bump stored past it, `Injected`'s arena clause re-established
    (`Loan::arena_alloc`), or the exhausted arena's JCC to the stop, which
    `ArenaEscape` (stop laid, the spans' arena this code's, a spent exit
    within the escape) turns into the ceiling's escape. `Body::emit_emits`
    and `emit_stops` carry `ArenaEscape`; the routine layer still
    supplies it from `g.arena = None` (`arena_escape_quiet`), so every
    lowered program is unchanged. The planner places an `Alloc` at its
    output and a scratch register (`plan_at`), its fill folded.
  - *The arena's statement, start and ELF* (items 1, 3, 4, 5 below).
    The routine layer threads `ArenaLaid` (the stop laid, the spans'
    arena the code's, or no arena) in place of `g.arena = None`, and the
    escape `spends_at` reads `Escaping(arena, …)`: with an arena, a spent
    exit is the stop whether the stack's room or the arena ran out (one
    x86 stop, exit 139; the statement's escape is `SpentAt`, not
    `OutOfRoom`, which names the room by depth). `Program::lower_arena`
    lowers a program at an `ArenaCode` as a guarded program
    (`lower_guarded_at`, the stop laid whatever its cycles), asking only
    that the rooms settle (`settled_from`): `rooms_settled` keeps its
    `routines_allocate` conjunct for the plain `Program::lower`, whose
    statement keeps `alloc = False`, and the arena's is its sibling.
    `lower_arena_tracks` (`Site::TracksDone`): entered as the contract
    says, the spans' arena the code's (`ArenaHas`), every run done at a
    heap the arena's prophecy holds of (`ArenaConsistent`) returns its
    answer or is spent. `lower_started_arena_runs` (`StartRunsDone`) is the
    whole process from the start code. The bump word is set by the image,
    not the start code: `Injected`'s arena clause is a premise of the
    start's statement as the heap's is, and the ELF's arena segment
    (`owned_image::elf_file_with`, at `ARENA_ADDRESS`) holds the bump word
    (the arena's start) in its file bytes and zero fills the rest.
    `compile-owned --arena <bytes>` (1 MiB by default) lowers an
    allocating function there, certifies it whole (`arena_certificate`:
    `refl` over `lower_started_arena`, no staging) and refuses `--asm` (the
    shim has no arena). The customer, `examples/owned-native/fresh.hthr`'s
    `echo_fresh` (a 4096-byte `List::replicate` buffer read into and
    written out), is compiled, its certificate rechecked with
    `--deny-axioms`, piped through, and with `--arena 1024` exits 139
    (`native_owned.rs`). `owned_fresh_tests`' `fresh_len` and `fresh_buf`
    lower at an arena. Not done here: the `EndToEnd` arena case (the
    level-2 composition choosing the prophecy's spans from the level-2
    run), in [[owned-fresh-arena-end-to-end]] (since closed:
    `EndToEndArena`, `owned_end_to_end_arena`).
  - **Was remaining** (done as above, but for `EndToEnd`):
    1. *The arena's escape.* (Done to the routine boundary, above.) The lowering's only stop today is the
       guarded call's `OutOfRoom` (`StopLaid`, `spent`/`spent_stop` in
       `Body::emit_emits`/`emit_stops`, `routine_body`,
       `Site::Tracks`/`Tracked`, `EndClause`). An exhausted arena needs a
       second escape, `OutOfArena` (or a generalized `Spent`). The x86
       stop code (exit 139) can be shared; the contract's statement
       cannot, since `OutOfRoom` names the room by depth. Thread it like
       `spent`, keyed on `Body::allocates()` instead of `g.guards`.
    2. *Emission.* Lower `Alloc(output, length, fill)` as its own region
       (a singleton `Leaf([Alloc])`, as a call is), placing
       `AllocCode{head, end}` with the arena's address an input of
       `Program::lower` (like the stack budget). The fill must be the
       known zero (`known_value(fill) = Some(0)`; a non-zero fill is
       refused, naming it). The planner (`bytes_level_plan`'s
       `instr_hard`) must give the code's three apart registers
       (`AllocCode::fits`).
    3. *The top-level statement with an arena.* A sibling of
       `lower_program_tracks` for `alloc = True`. It takes
       `ArenaConsistent` at the run's final heap where the run is done,
       and for runs still going or exited it takes consistency at every
       heap the run reaches (the prophecy's spans are chosen per run).
       Then `rooms_settled` drops its `routines_allocate` conjunct, and
       `EndToEnd`/`owned_end_to_end` gain the arena case.
    4. *Start code and ELF.* The start code sets the bump word to the
       arena's start. `write-elf` reserves the arena as `.bss` (zero
       filled), with `--arena <bytes>` and a default size. `compile-owned
       --elf` passes its address to the lowering.
    5. *The customer.* `examples/owned-native/`: an `owned fn` filter
       allocating with `List::replicate(4096, 0u8)`, compiled,
       kernel-checked with `--deny-axioms` and executed. Add an exhaustion
       control (an arena smaller than the request stops with 139). Then
       move `owned_fresh_tests`' `fresh_len_not_lowered` to the positive.

## Related
- [[owned-ergonomics-and-magick]]
