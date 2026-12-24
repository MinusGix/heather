---
title: Avoid starting cached declarations just to discover missing dependencies
status: closed
labels: [perf,caching,elaboration]
area: infrastructure
created: 2026-12-16
updated: 2026-12-24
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
- 2026-12-16: Single-proof edits over cyclic imports can now reuse the previous
  successful declaration order. For the two width-one SwissTable edits,
  retries fell from 431 and 436 to zero and one. The remaining retry
  requests `push_inv` and makes no conversion queries. Both edits replay
  5,654 records and decode 5,668. The 14 and 15 fresh rows include
  registrations after the edited proof. The kernel checks zero and one
  declarations. Publication fell from about 158 MB and 88 MB to 393,391
  and 4,684,830 bytes. The broken proof reaches the diagnostic with one
  fresh row, no retries and no declaration writes. Exact, repair and
  undo each replay the module. Four-worker runs agree on the verdicts.

  Two details mattered after restoring the generator prefix. Run required
  registrations after the edit and continue the schedule. When a demand
  inserts a binding, prefer the producer's relocated position among
  anonymous bindings with the same hash. Without that preference the
  second edit repeated `swiss_commit_insert_spec` 11 times. The comparison
  of opened proofs remains exact.

  A width-one induction edit now decodes 1,771 records instead of 1,620
  and checks one theorem with no retries. Each edit writes about 33 KB.
  The second staged edit still requests new solver code, with 137 retries
  and 76 kernel checks. Keep this issue open for the remaining work.
  Priming SwissTable still suspends 5,390 attempts. Even without retries
  the CLI parses the closure and validates thousands of records. The next
  experiment is retaining the verified world before the edited theorem
  in the daemon. Preserve the demand index, active registries, visibility
  and checks on opened proofs. Benchmark an actual changed body separately
  from an identical repeat.
- 2026-12-16: b3a05ad48 retains a verified prefix in the daemon for a second edit
  to the same theorem. Reproduce with scripts/bench-modules --real swiss
  --resident --check --json or use --real induct. The first edit sets up
  the checkpoint. Lookups on the second SwissTable edit fell from 5,655
  to 542, with zero declaration records decoded. The one suspension still
  has zero conversion queries. The induction edit made 412 lookups instead
  of 1,770 and decoded zero records. Both bad proofs failed with no record
  lookups or writes. The CLI tests include a cycle through an erased proof
  that reusing a later sibling out of order could previously hide.

  An instrumented SwissTable tactic change took 1.00 s including 647 ms
  in the changed proof. End-to-end samples also exceeded a second. The
  induction proof itself takes under 1 ms but the resident edit still
  takes around 150 ms. Investigate cutting off suffix replay for unchanged
  opaque interfaces while tracking actual proof openings, registrations,
  source positions and import usage. A first edit still builds the prefix
  and priming SwissTable still incurs 5,390 suspensions.
- 2026-12-16: The daemon retains the verified suffix for repeated simple applications
  in one opaque theorem. The first edit must establish an ordered copy of
  every other record. The next proof checks in isolation, with fallback for
  new demands, changed interfaces or import usage, and later proof openings.
  JSON errors use the declaration already identified by the checkpoint.

  The release solver_induct resident sequence checked the second proof
  once with zero declaration lookups and decodes, now required by
  scripts/bench-modules. It took 5.6 ms in the daemon. A broken proof
  took 3.7 ms, with no writes. A new process replayed the compact snapshot.
  Three runs of twelve further fresh edits per run (increasing the depth
  of nested sym pairs) had an 8.0 ms daemon median, with 29 of 36 below
  10 ms. Separate uninstrumented CLI runs had an 11.0 ms median including
  startup and transport. The first edit still built the checkpoint in
  621 ms. Target first-edit setup, latency variation and tactic work next.
- 2026-12-16: The daemon now captures up to 24 isolated theorem checkpoints while
  checking the original. A fresh process can also recover them through a
  verified full replay. Run scripts/bench-modules --real induct
  --prime-resident --check --json to include the original in the daemon.
  The first edit took 7.7 ms in a release run, with one fresh proof, one
  kernel check, zero lookups and zero decodes. The broken proof took
  4.1 ms and wrote nothing.

  In nine fresh sessions opening a copy of the same primed disk cache
  before editing, the daemon median was 484 ms to open and 6.4 ms for
  the first edit. All nine first edits were below 10 ms in the daemon.
  The instrumented client median was 13.1 ms including transport. Starting
  on the already-edited file (--resident) still cost 446 ms in one run,
  including 133 ms parsing and 1,771 records decoded. Target that cold
  reconstruction and client overhead next. Generator-heavy files still
  use ordered replay.
- 2026-12-16: Eligible full checks now save a static demand index next to the proof
  hint. Its digest in the full bundle binds it to the original sources
  and lint profiles. The daemon reparses just the target and still checks
  the entire recorded binding order at the kernel gate. Missing or damaged
  indexes fall back to full preparation. The resident induction benchmark
  requires a proof index hit on a fresh daemon and accounts for sidecar
  writes. The solver_induct index occupied 794 KiB.

  Nine fresh release daemons per scenario, each given a copy of the same
  primed disk cache, had median times of 306 ms to open the original and
  315 ms to start directly on the edited file. The latter spent 5.3 ms
  parsing, 60 ms loading, 60 ms validating and 51 ms relocating. All 1,771
  records still decoded. After opening, first edits took 6.6 ms median in
  the daemon and 12.9 ms including the instrumented client. Eight of nine
  daemon edits were under 10 ms. Target dependency validation and identity
  relocation next while preserving the checks on referenced positions.
- 2026-12-16: Exact original reconstruction can replay records in place. The writer
  checks reference coverage with the relocator, verifies contiguous
  extensions and includes full and interface-opaque hashes in the bounded
  demand index. The daemon checks the initial world, registrations and
  dependency slots before borrowing the original terms. The kernel gate,
  opened-proof checks and event preflight still run. The induction benchmark
  requires one in-place replay per decoded record and now reports Merkle
  time separately. The solver_induct index occupied 1,012 KiB.

  Nine fresh release daemons per scenario used copies of the same primed
  disk cache. Starting on an edited file replayed all 1,771 records in place
  with zero lookups and one checked proof. Validation and relocation together
  took 3.97 ms median (6.33 ms maximum). The complete edit took 208 ms median,
  including 74 ms in Merkle walks and 60 ms loading. Opening the original
  took 193 ms median. First edits after opening took 5.7 ms median in the
  daemon and 11.3 ms with the instrumented client. Eight of nine daemon
  edits were under 10 ms. Next investigate the gate's Merkle work and
  full-bundle decode on a fresh daemon.
- 2026-12-17: Native cyclic loads now key exact replay on the component's ordered
  transitive sources and imports. Adding one unused definition to
  `bytes_level_staged` in a scratch library and removing it again caused
  zero `cutsat_native` item elaborations in both directions. The original
  optimizer edit had rerun 42 owned functions and five generators, taking
  107.9 s. These are import-only probes with a warm declaration store and
  one kernel worker. Duplicate anonymous positions in opened proofs need
  relocation hints from nearby named dependencies as well as from the
  component itself. The remaining 46 warm retries in this probe come from
  [[ordered-field-replay-gap]].
- 2026-12-24: Closed: merged into [[declaration-slice-replay]]. Its driver is gone; what it measured is kept in the target
