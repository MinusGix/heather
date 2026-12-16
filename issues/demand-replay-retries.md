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
