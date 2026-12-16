---
title: Isolate the upstream demand restart on unchanged SwissTable checks
status: open
labels: [perf,caching,elaboration]
area: infrastructure
created: 2026-12-16
updated: 2026-12-16
---

Run `scripts/bench-modules --real swiss --check --timings-dir target/replay`
and compare `swiss-edit2.tsv` with `swiss-exact.tsv`. At a96cd671f the
same-source repeat and the repaired file both gave 926 non-prelude item
rows, two kernel checks, 143 modules replayed, 13,796 decoded records
and 41,185,187 bytes of logical declaration publication. The proof itself
replayed on both. Returning to the first edit also elaborated that proof
again. Even the failed edit published some upstream records.

Every warm trace has a second prelude immediately after the item row for
`owned::plain_parts`. This is consistent with the fresh elaborator created
on upstream demand failure in `crates/cli/src/main.rs` (also check the
daemon path). The last row alone does not identify the failing operation.
Capture the suppressed upstream diagnostic at that branch, reduce the
ordering dependency, and check that the warm verdict still agrees with
a cold run for invalid upstream and target edits.

Aim for the same repeat, repair and undo checks as the other real modules,
then remove the Swiss-specific bounds from `scripts/bench-modules`.
Measure [[demand-replay-retries]] separately on edits once the restart is
gone.
