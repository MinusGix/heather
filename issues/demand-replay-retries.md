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
