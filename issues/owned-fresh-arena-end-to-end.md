---
title: Fresh arena: the composed EndToEnd statement for an allocating program
status: open
labels: [ownership,native,allocation]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-06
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
