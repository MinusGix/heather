---
title: Avoid starting cached declarations just to discover missing dependencies
status: open
labels: [perf,caching,elaboration]
area: infrastructure
created: 2026-12-16
updated: 2026-12-16
---

Run `scripts/bench-modules --real induct --check --timings-dir target/replay`,
then `scripts/timings --retries target/replay/induct-edit2.tsv`. Compare
`induct-edit.tsv`, `induct-edit2.tsv` and `induct-exact.tsv`.

On the first two proof edits in `solver_induct` at a96cd671f, the CLI
replayed 1,641 declarations and checked one at the kernel. Both edits
also suspended 1,463 attempts across 622 declarations. Those attempts
accounted for 571,521 conversion queries each time and about four fifths
of the run at width one. The exact repeat had zero suspensions.
`cutsat_solver::cutsat_solve` suspended 32 times,
`hgrind_split::hgrind_loop_round` 26 times and
`solver_push_inv::push_inv_go` 21 times on each edit.

In `DemandDeclProvider::lookup` a missing live counterpart for a dependency
slot currently looks like any other miss. `elab_item_demand_multi` can then
start elaborating a cached body, discover a demand, roll back, satisfy it
and try the same lookup again. Distinguish a dependency that is just absent
from a changed one. Investigate using recorded dependencies as ordering
hints before that first attempt. Validate source, visibility, registries
and hashes normally after loading them. Stale hints must not introduce
errors, force unrelated generators or hide a rejected edit.

Track retry queries, final item work, records decoded and publication
bytes together. Preserve cold/warm agreement for changed names, proof
dependencies, failed edits and repairs. The first unchanged check after
a cold build (`prime`) also needs measuring separately. It can still do
substantial elaboration before the first demand snapshot exists.

## Log

- 2026-12-16: Added cache-only scheduling of absent named dependencies in 892bc7f2d.
  Both induction edits now suspend 347 attempts (previously 1,463) with
  154,374 conversion queries (previously 571,521). Each still checks one
  declaration at the kernel and has seven non-prelude item rows. Each
  replays and decodes 1,631 records, down from 1,641. Lookups rise from
  3,082 to 3,597 because the driver revalidates after following hints.
  The failed edit still gives the unbound diagnostic and publishes nothing.
  Repeat, repair and undo need no fresh items, retries or kernel checks.

  Follow up on the remaining suspensions, especially anonymous bindings
  that have no named prerequisite available. The first repeat after a
  cold build still suspends 1,586 times and now decodes 1,157 records
  instead of 988. Measure earlier rejection for stale fingerprints and
  which anonymous bindings could be associated with their declaring item.
  Use `scripts/perf ab --mode modules --only induct --base REV --samples 1`
  to collect both traces.
- 2026-12-16: Per-module records now remember which declaration emitted an anonymous
  binding when it belongs to the same capture. A cache-only probe can try
  that declaration first. The binding must still match by hash. Older
  records can replay and learn missing hints at publication.

  A width-one induction A/B against 6464008f8 gave the same counts on
  both edits. Suspensions fell from 347 to 43 across 21 declarations,
  retry queries from 154,374 to 50,682, lookups from 3,597 to 2,316 and
  decoded records from 1,631 to 1,620. Seven fresh item rows and one
  kernel check remained. The second edit's module store grew by 441,617
  bytes (0.76%). The first edit published about 2.2 MB more module data.
  The failed edit went from 282 suspensions to 30 and wrote nothing.

  The first repeat after cold still has 1,586 suspensions. On edits,
  `when::when_val_rules` accounts for ten retries and two retries of
  `solver_push_inv::find_mem_append_local` account for 21,881 queries.
- 2026-12-16: Repeated the width-one A/B on the combined build through c10b57019.
  Both edits retained the 43 retries, 50,682 retry queries, 2,316 lookups
  and one kernel check. The initial unchanged demand pass still made
  12,971,265 final-item queries. Guard that separately from edit retries.
  Including the induction fingerprint and duplicate-position fix, the
  second edit's module store grew by 616,193 bytes (1.06%) relative to
  6464008f8, and the first edit published 2,414,519 more module bytes.
- 2026-12-16: SwissTable can now finish the demand pass (see [[swiss-table-demand-fallback]]).
  Its first real edit had 35 fresh non-prelude items, 431 retries across
  39 declarations, and 1,754,436 retry queries. On a single width-one
  run, retry rows accounted for 84 of 107 seconds. The older fallback
  trace took about 40 seconds. The workloads differ, so repeat the
  comparison before quoting a speed ratio.

  Run `scripts/bench-modules --real swiss --check --timings-dir target/replay`
  and `scripts/timings --retries target/replay/swiss-edit.tsv`. The
  two largest retry costs were `swiss_scan_group` (91 attempts) and
  `swiss_find_slot` (14). Both are `owned fn` items. The replay driver
  skips prefixed declarations because their generators can inspect
  siblings without leaving references in the term. Investigate scheduling
  previously verified prerequisites while still running the generator
  fresh. Check changed sibling reads, inaccessible names and diagnostics.
  The edited proof itself suspended 73 times, separately from those loops.
