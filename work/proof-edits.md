---
title: Make opening and editing a big proof feel quick
reviewed: 2026-12-17
---
## Done when
You can open a large proof, break a line, fix it and undo the edit without waiting for the whole file each time. The editor reports the same errors as a fresh check.

## Evidence
In one benchmark the first edit took about 7 milliseconds inside the checker. Opening the file took about 300 milliseconds, even with a warm cache. Heather still had to unpack all 1,771 saved records.

## Remaining
Measure from opening the file to seeing the first useful answer in the editor. Find out how much work can wait, and check that changing an import never leaves an old answer on screen.

## Resume
Time the SwissTable and induction examples from a cold editor through failure, repair and undo. Compare results to a clean run after adding a dependency and changing an import. Separate opening costs from daemon edit time.

## Handoff
See [[demand-replay-retries]], [[swiss-table-demand-fallback]], `crates/cli/tests/unified_demand_cache.rs` and §8 of `docs/language/package-order-independence-design.md`. Preserve the repeat-edit lookup budget.
