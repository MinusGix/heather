---
title: Fresh arena: the composed EndToEnd statement for an allocating program
status: closed
labels: [ownership,native,allocation]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-06
code: lib/lang/ownership/owned_optimized.hthr:187
---

Fresh Stage 5 (issues/owned-io-fresh-buffers.md) lowers an allocating
`owned fn` at an arena and states it at the bytes level:
`lower_arena_tracks` (`Site::TracksDone`, bytes_level_routines.hthr) and
`lower_started_arena_runs` (`StartRunsDone`, bytes_level_start.hthr): a
run done at a heap the arena's prophecy holds of (`ArenaConsistent`)
returns its answer or is spent. `compile-owned`'s arena certificate
states those, not `EndToEnd`.

The composed statement (`EndToEnd`, placement_seam.hthr;
`owned_end_to_end`, owned_spec.hthr) has no arena case yet. It needs:

- the level-2 side's choice of the prophecy: from the level-2 run's
  final heap, spans whose arena chain lays out each fresh block at its
  bump (`Chain`/`Consistent`, bytes_level_arena.hthr), so that
  `ArenaConsistent(spans, spans.arena, a.heap)` holds of the bytes-level
  answer heap the placement maps it to (`HeapInjects`);
- `EndClause` with `SpentAt` (or `OutOfRoom` or the arena out) as its
  escape where the program allocates, and `Tracked` at `Done` only (the
  arena's statement is of runs that are done; going and exited runs need
  consistency at every heap the run reaches);
- `placement_sound`'s fresh case (placement_fresh.hthr) carried to a
  program lowered by `Program::lower_arena`.

Done when `compile-owned`'s arena certificate states `EndToEnd` for an
allocating function, as it does for the rest.

## Log

- 2026-12-06: done, zero axioms throughout.
  - *The prophecy chosen* (`bytes_level_arena`): `Spans::prophesy(a, h)`
    keeps the spans below the arena's first block and lays each of `h`'s
    blocks from there where the one before ends (`arena_chain`), as long
    as its bytes, written; `Spans::prophesy_consistent` /
    `prophesy_arena_consistent`: it holds of `h` (where `h`'s blocks are
    fewer than the bump word's span). Span `first`, where the bump starts,
    and the arena are the given ones, so the start's `Injected` clause is
    unchanged.
  - *The composed statement* (`placement_seam`): `EndClauseArena` is
    `EndClause` with the bytes level's answer named as the placed
    program's run at the fuel (`bytes_level::run(placed, blocks, m, …) =
    Done(a2)`), so a lending can choose its spans from that answer's heap
    (the prophecy above), and `Tracked` at `Done` only under
    `ArenaConsistent(spans, spans.arena, a2.heap)`, its escape `SpentAt`
    (the stack's room or the arena out, one exit). `EndToEndArena` enters
    it under `ArenaHas(spans, code)`, floored.
  - *The composition* (`owned_optimized`): `end_to_end_arena_same_at` is
    `end_to_end_same_at` with `lower_arena_tracks` in place of
    `lower_program_tracks` (placement's soundness, fresh case included,
    gives the bytes-level answer at one fuel more); `owned_end_to_end_arena`
    is it at the `owned_spec` specification, the placed program replayed.
  - *The certificate*: `compile-owned`'s arena certificate adds
    `<p>_checks_spec`, `<p>_placed_spec` and `<p>_end_to_end`
    (`EndToEndArena`); `echo_fresh`'s rechecks with `--deny-axioms`
    (`native_owned.rs` asserts the claim).
  - Kept a sibling rather than generalizing `EndToEnd`: the plain lowering
    keeps `OutOfRoom` (the room by depth) and every non-allocating
    certificate is unchanged.
