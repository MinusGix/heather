# perf/ — the performance diary

`perf/snapshots/*.json` is what `scripts/perf snapshot` writes: one dated
record per measurement of the suite's per-binary timings, the corpus files
checked cold / warm / edited through the release CLI with `--timings`, and
the phase and per-declaration attribution those tables carry. `scripts/perf
report` reads them as text (deltas against the previous snapshot from the same
environment); `scripts/perf serve` is the dashboard.

Rules, so the diary keeps meaning something:

- **A snapshot is keyed by its environment** (`env.source`: `cloud` is a
  Claude Code cloud container, the reference since 2026-10-29,
  `docs/infrastructure/cloud-benchmarks.md`; `local` is the desktop; `furnace` the older
  cloud box). Seconds are compared only within one
  environment. Counts — conversion queries and misses, evaluator steps — are
  exact on one tree and are the cross-machine line.
- **Attribution runs at kernel width one** (`env.kernel_workers`), where the
  run row's phase columns are honest and comparable with `scripts/test`'s
  width-one target timings; the `wait` mode is one cold check at the default
  width, which is the number a person sits through.
- **Numbers live here and in issue logs, never in docs or CLAUDE.md**
  (`issues/perf-tracking-consistent-environment.md`, 2026-08-12). A doc may say
  "the merkle walk is a sixth of a cold check"; the sixth is a snapshot's.
- **This is a diary, not a gate.** `scripts/bench --check` gates. A snapshot
  is taken when a round wants to know what is slow before choosing, or after
  landing something that should have moved a column; not every round.
- The raw `--timings` tables a snapshot summarized are left under
  `target/perf/<stamp>/` (not committed); `scripts/timings` reads them.
- **One corpus entry is a certificate, not a check**:
  `examples/x86-native/levels.hthr` runs through `compile-x86 program`
  (`COMPILE_X86` in `scripts/perf`), the x86 line's recipe, so the generated
  certificate's items are in the report beside the library's. Snapshots
  before burn B2 have `reused_callee.hthr` through `build-x86` in that place,
  the per-function certificate; the two rows are different workloads.

## Small module edits

```sh
scripts/bench-modules --check --samples 1 --phases
scripts/bench-modules --check --json > target/module-samples.jsonl
scripts/bench-modules --check --history --size 256 --samples 1
scripts/bench-modules --instructions --size 1024 --samples 3
```

The first command is a quick regression check. The second records three
samples per case by default. Use `--binary PATH` to skip the release build.
Each sample runs the CLI at width one without a daemon in a temporary
directory with its own cache. No library warmup is needed. The harness
collects the final timings table on stderr using `--timings -`. This avoids
updating a crash-recovery file at each scope boundary. Remeasure older
binaries with the same harness before comparing times, especially on
`cold`, `grow` and `fanout`.

On Linux, `--instructions` runs each check under `perf stat` and requires
permission to count user-space instructions. The count covers the whole
process, including startup and formatting the final table. The time column
covers the CLI run scope. The report gives median millions of instructions
and the JSON includes raw counts in `instructions` and `samples_instructions`.
These samples vary slightly and stay outside the deterministic work gate.

The direct import and two-file cycle each run at sizes 8, 64 and 256.
Use `--size N` to run a single size of at least two.
The size sets both the number of unused upstream functions and the final
number of client theorems. Read each group in order.

| Stage | Work to watch |
| --- | --- |
| `cold` | Build the upstream graph from scratch. |
| `first` | Check one theorem. Kernel work should stay constant as unused functions grow. |
| `grow` | Add the remaining theorems. Replay the first and its dependencies. |
| `edit` | Change the middle theorem without moving later spans. Only that theorem should elaborate and face the kernel. |
| `exact` | Repeat unchanged. Expect one module hit and no fresh items or kernel checks. |
| `sparse` | Check a new theorem using only the helper, with the verified client also imported. |
| `shift` | Edit the first theorem, moving every following span. This reads the result of the middle edit. |
| `insert` | Prepend a new theorem. Only that theorem should need checking. |
| `undo-insert` | Restore the shifted version from its exact snapshot. |
| `branch` | Edit one theorem after undo. Watch bytes published while the live store still has the extra theorem. |
| `redo-insert` | Recover the version with the extra theorem after branching. |
| `history-N` | With `--history`, edit a different theorem on the branch each time through the compaction threshold. |
| `undo-history` | With `--history`, restore the original branch after compaction. |
| `redo-history` | With `--history`, restore the first edit from that branch after compaction. |
| `delete` | Remove a middle theorem from the live store. All remaining declarations should replay. |
| `seed` | Give all client theorems a shared local function calling the upstream helper. |
| `fanout` | Replace that function with its equivalent direct implementation. Every caller must elaborate again. |
| `undo` | Restore the middle edit after the live module store has been replaced. |
| `base` | Restore the original grown client. |
| `redo` | Restore the later, length-changing edit. |

`decoded` counts declarations deserialized from bundles, including
repeated decodes during publication. Compare it with `replayed` to spot work
spent on unused imports. The JSON also reports bundle and lookup counts.
`--phases` shows median milliseconds for loading, validating dependencies,
relocating records, restoring elaborator state and storing bundles. Each
phase is summarized separately, so the medians needn't add up to run time.

On `sparse`, the direct case decodes just the helper record. The cycle
decodes two records regardless of size, one per partner. On `edit` the
changed theorem misses in the index, so its old body is never decoded. On
`exact` the whole verified bundle replays, including all client theorems.
On `fanout`, the loader still reads and verifies the payloads. The
dependency slots reject them before any theorem terms are decoded.

At sizes of 16 and above, the two single-item edits in these graphs
publish compact exact snapshots. They share the full `grow` bundle.
The `exact`, `undo` and `redo` stages count every record decoded from
that base plus the inline upstream and changed records. Compare their
load time with `base` to see the cost of reading the additional records.
All four hits must avoid fresh elaboration, kernel checks and publication.

At 20 theorems and above, both graphs also fit the insertion in the
quarter-module budget. Its three inline theorems and the demanded helpers
share the original `grow` snapshot. The `redo-insert` hit therefore decodes
a few extra records. Branching after undo drops the insertion from the live
store. The `delete` stage separately removes one theorem without editing any
other source. The write checks cap small patches independently of the length
of the unchanged suffix.

The `module_bytes` JSON field measures the per-module stores on disk,
including patches. The `total scc` column tracks all retained declaration
bundles outside the module stores in KiB (`bundle_bytes` in JSON).
Use `--history` to see how this grows across ⌊N/4⌋ + 1 distinct edits,
including the full rewrite when the cumulative patch gets too large.
The `mod KiB` and `scc KiB` columns report bytes
published during this stage to per-module stores and to other declaration
bundles respectively (`module_written` and `bundle_written` in JSON).
The harness compares file identities and sizes across atomic replacements
outside the timed check. This measures logical file sizes. Filesystem
write amplification, verdicts and clean stamps are excluded.

For a before/after comparison, use the same synthetic graphs through
`scripts/perf ab`. Each interleaved pair runs the complete edit
sequence with separate caches. The report shows how many records were
decoded, the per-module storage footprint, and the load, store and total
time distributions. Treat overlapping times as inconclusive. The replay
file preserves every sample, including the other cache phases.
Both `--instructions` and `--history` work in modules mode.

```sh
scripts/perf ab --mode modules --base REV --only cycle --samples 5
scripts/perf ab --mode modules --before PATH1 --after PATH2 --module-size 1024 --instructions
scripts/perf ab --replay
```

`--check` verifies fresh item rows, kernel checks, replayed declarations,
module hits, conversion queries, decoded bundles and decoded records at
each stage. It also bounds module and exact bundle publication on the
two single-item edits and the first two history edits. Every exact hit must publish zero bytes.
A count change exits nonzero, including an
improvement that calls for updating the expectation. Item and conversion
query counts exclude the prelude. The median and range cover the full
`--timings` run row, including the prelude and cache I/O. They are diagnostic
only. For example, rising edit time with a flat kernel count points to work
outside fresh kernel checks, such as decoding and relocating records.

## Editing a library proof

```sh
scripts/bench-modules --real induct --check --phases --timings-dir target/replay
scripts/timings --retries target/replay/induct-edit2.tsv --columns 'total ms,body ms,type ms,queries'
scripts/bench-modules --real all --check --json > target/library-edits.jsonl
scripts/bench-modules --real induct --prime-resident --check --json
scripts/bench-modules --real swiss --resident --check --json > target/resident-edits.jsonl
scripts/bench-modules --real search --resident --check --phases
scripts/perf ab --mode modules --only induct --base REV --samples 1
```

Each sample starts a fresh cache in a temporary directory and edits a
copy of the named file. Imports come from the checkout. By default the CLI runs
without a daemon, with one worker each for modules, theorems and kernel
checks. These runs default to one sample because the cold closures take
minutes. Use `--samples` for independent repetitions. The optional
`--timings-dir` saves the raw tables for one sample.

With `--resident`, cold and prime still populate the disk cache locally.
A private daemon handles the remaining stages. The first changed body
builds the checkpoint from disk. The first induction edit must make zero
declaration lookups and may decode the full original once. It must
load the static demand index once (`proof_index_hits` in JSON) and replay
every decoded record in place (`in_place` equals `decoded`). Module bytes
include the optional `.demand` file and its positional binding hashes.
With `--prime-resident`, the daemon also checks the original at prime, as when
opening a file before editing. That first induction edit must also decode zero records.
The benchmark verifies which process served the check.
`replayed` includes records inherited from the prefix and retained suffix.
Use `lookups` and `decoded` in JSON to see the work the daemon actually did.
The second induction proof must check with zero lookups and decodes.
SwissTable may load the new tactic. Binary search already has all its
dependencies. Both have a lookup budget for replaying later declarations.
When the driver resumes the same prefix, an ordered record can reuse
the identity map for dependencies already validated inside that prefix.
The driver still checks the source key and the fingerprints for names
and registrations. In all three cases an unbound proof name must reach
the diagnostic with zero lookups. Timings cover the daemon's run row,
including file-based instrumentation. They exclude client startup and
transport.

For a release comparison, give `scripts/perf ab` the exact case name
with `--only`. Each binary seeds its own cache. A single pair also saves
the timing tables in `target/perf-ab/raw/{before,after}/` for inspection
with `scripts/timings --retries`. The default module comparison still
runs only the small direct and cyclic graphs.

| Case | Module | Proof |
| --- | --- | --- |
| `induct` | `solver_induct` | `induct_hint_eq` |
| `swiss` | `swiss_table` | `byte_full_add_empty_le` |
| `search` | `sorted_vec` | `bsearch_fuel_spec` |
| `staged` | `bytes_level_staged` | `routines_valid_cons_of` |

`cold` builds the closure. `prime` checks the same file again. This first
repeat can still build a demand-specific snapshot. `edit` and `edit2`
replace just the proof body, with a different proof each time. The
benchmark requires a fresh row for the edited theorem. `exact` repeats
the second edit. `broken` inserts an unbound proof name and requires the
corresponding diagnostic. Binary search also tests a well-formed but
insufficient proof in `refused`. `repair` restores the second edit and
`undo` returns to the first.

`--check` guards work counts, independent of machine speed. In every
case, exact repeats, repairs and undo must replay without retries,
fresh items or kernel checks. These stages and failed edits must leave
declaration bundles untouched. Induction, SwissTable and binary search
edits have budgets for [suspended attempts](../issues/demand-replay-retries.md)
and conversion queries. Induction also bounds final-item queries during
priming. The second staged edit opens additional solver dependencies.

The binary search case repeats [`by verify_loop()`](../docs/tactics/algorithm-proofs.md#verifying-a-loop)
with the loop rule and then the contract list supplied explicitly. On
the first repeat, the partial import must still load the Boolean lemmas
needed to generate the structural induction principle. The two edits
select the same laws and produce the same proof. The theorem's record
also contains its generated induction helpers, so the daemon uses
ordered replay. Each edit rechecks one item and must write at most
128 KiB. With a resident daemon, the second edit must decode no
declarations and perform at most 64 dependency lookups.

In `refused`, the edit supplies `by verify_loop(rules := [])`. Without
the search laws, the tactic must report a missing invariant premise on
the path that raises the lower endpoint. Rendering the message and
its notes can demand 11 additional declarations. The host requests the
readers it needs in pairs, so the proof itself can restart at most
four times. JSON reports `proof_retries` separately from `retries`,
which includes work on the readers. The test checks that a refused
edit publishes nothing and the last valid proof still replays.

The [SwissTable case](../issues/swiss-table-demand-fallback.md) exercises
three dependencies that were easy to miss in demand order. An upstream
declaration uses `Pair` through the implicit `common` import, a bit-vector
proof needs LRAT certificate helpers, and induction on a loop needs
Boolean lemmas before the loop's branch equations are generated.
The benchmark rejects a restart of the import graph on either edit.
All cases use the commit order of a verified snapshot. The
benchmark counts its entire decode, including replaced records, and
includes the source hint in module bytes. An ordered edit may decode at
most the number of items in the primed snapshot, with a separate size
limit for each case. SwissTable loads 5,855 records including the loop
tactic and the bit-vector solver. Its limit is 5,900. The first edit
rechecks only the changed theorem, with zero retries and at most
192 KiB written. Switching to `push_inv` allows one new dependency, one
retry with zero conversion queries and at most 512 KiB written. Moving
an anonymous binding only requires copying a consumer if exact replay
would select a different position. This matters when two bindings have
the same hash. In the daemon, that edit may perform at most 450 lookups.
An unbound proof name must reach the edited item with zero retries,
kernel checks or declaration writes.

The same `--real swiss --resident --check --json` run on `505db5463` and
`040a59efa` gives the following counts. Each revision used its own release
CLI and library. These edits change `byte_full_add_empty_le`. Use the
[loop proof benchmark](../docs/tactics/algorithm-proofs.md#cost-of-the-complete-proofs)
for the cost of the probe theorems themselves.

| Stage | Fresh items | Declaration lookups | Bytes published |
|---|---:|---:|---:|
| Prime | 5,739 → 5,855 | 10,864 → 11,089 | 201,810,138 → 211,034,833 |
| First edit | 14 → 1 | 5,725 → 5,854 | 401,899 → 157,127 |
| Switch to `push_inv` | 15 → 2 | 612 → 428 | 5,197,589 → 434,805 |

The larger snapshot adds 116 records at prime and 129 lookups on the
first edit. At `040a59efa` the daemon decoded no records on the second
edit. A fresh process decoded all 5,855 records again and wrote the same
434,805 bytes.

The extra columns under `--phases` are alternative views of the same
run. `items` sums final item rows outside the prelude, including the
selected `proof`. `retry` sums attempts suspended to check dependencies.
A declaration can incur retry work and then replay successfully. The
`queries` column covers final items only. JSON also reports `retries`
and `retry_queries`. The kernel gate, parser, Merkle walks (`merkle`) and
unattributed time (`other`) come from the run row and can overlap item and retry
totals. See the [timing schema](../docs/infrastructure/instrumentation-design.md).
When comparing older binaries, a table from before retry reporting has
no retry rows. Its zero retry count means the work was unmeasured.

## One slow thing at a time: `scripts/bench-probes`

`perf/bench/` holds the probe suite (`docs/infrastructure/cloud-benchmarks.md` §3): cases
that isolate one slow declaration or one fixed cost of the real library
through the CLI the suite runs, their recorded cloud rows
(`perf/bench/results.tsv`), and the ranked list of targets they were chosen
from (`perf/bench/targets.md`). A snapshot says what is slow in a file; a
probe is what a round hillclimbs on.

### Isolating a slow loop or linked export

Use an existing dev CLI and the suite's import cache. Each command runs one
sample in its own process with the daemon off. These opt-in probes stay out
of the default baseline. The full suite still checks the original modules
and all exports.

```sh
scripts/bench-probes --isolate loop/sum_two
HEATHER_TACTIC_PROFILE=1 scripts/bench-probes --isolate loop/clear_sevens
scripts/bench-probes --isolate loop/clear_stuck
scripts/bench-probes --isolate loop/mark_first
scripts/bench-probes --isolate loop/port_count_clear_word
scripts/bench-probes --isolate linked/cutsat_solve
```

The loop probes take the current declaration verbatim from the test,
import only `runtime_data`, and check the declaration once per sample.
Each sample uses a fresh module name so a repeated check cannot replay
the root. The `clear_stuck` control includes the original expected refusal.
A compiler accepting that loop fails the probe. Inspect the source,
`run.log`, and `timings.tsv` in `target/bench-probes/out/loop_clear_sevens/`
(or the corresponding case directory). The log includes per-tactic machine
steps when profiling is enabled. The reported time covers the declaration.
Process CPU also includes replaying imports.

After a Rust change, rebuild the dev CLI. Use `--fast` on a loop to permit
other builds' import images during exploration. Omit it for exact checks.
The linked probe always uses exact imports, an empty native answer and
proof store, and checks the emitted assembly against the checked-in file.
Its time covers the whole process. Loop samples default to 60 CPU seconds
and the linked sample to 300. Use `HEATHER_BENCH_CPU_SECS=15` for a short
diagnostic cutoff. At twice that budget in wall seconds, the harness kills
the sample's entire process group, including blocked children. Ctrl-C does
the same. A cutoff is an incomplete measurement.

For an entire Rust integration test, use the package, target and exact test
name. This builds the target, skips suite preflights and warmups, and runs
under the usual process limits with the daemon off. Start with warm imports
for costly native cases. A missing or ignored test fails this command.

```sh
scripts/test --isolate heather-cli native_owned owned_range_evidence
```

That test compiles seven examples. To investigate one with warm imports,
run the compiler directly and inspect the replay and the answer (510).
Drop `--accept-stale-images` to require matching import images.

```sh
out=$(mktemp -d)
target/debug/heather native owned examples/owned-native/own_ranges.hthr high_byte_sum \
  --arg 0xff00000000000000 --arg 0xff00000000000000 --asm "$out/high_byte_sum.s" \
  --report --run --explain-optimizer --no-daemon --kernel-workers 1 \
  --cache-dir target/cli-check-images --accept-stale-images --limits dev,cpu=30,memory=6G
```

## Exploring one run: the dashboard's Explore section

`scripts/perf serve` (or the `perf` entry of `.claude/launch.json`) also
serves each snapshot's raw `--timings` tables while they are on disk, found
under any worktree of the repository. Explore reads them: a treemap of one
file's run, module → family → declaration (a family is a generated name with
its numeric segments as `#`, so `caller_native_read_literal_28_3` is one of
`caller_native_read_literal_#_#`), sized by any column and colored by the
phase that dominates; the groups at the current level with a stacked phase
bar each; and every declaration under it, sortable and filterable, with Δ
columns when the compared snapshot's table is on disk too. Every `*_ns`
column is self time and they sum to `total_ns`, so a bar is the whole row.

## Inside the suite: per test, and per declaration

The suite section is not only one number per test binary. The runner records
**seconds per test** on every run (libtest `--report-time`, in
`target/test-times-<lane>.tsv`; `HEATHER_TEST_TIMES=0` turns it off), and a
snapshot keeps every test at or above 50 ms: the dashboard's *Inside the test
binaries* treemap and table.

One level further down is opt-in: `HEATHER_SUITE_DECLS=1 scripts/test --fast`
makes every test thread write its `--timings` rows (`HEATHER_TIMINGS_DIR`,
`crates/elab/src/stats.rs`) to `target/suite-decls-<lane>/`, and the next
snapshot sums them across the suite — *What the suite elaborates*: modules and
declarations summed over the tests that elaborate them (a library module
re-elaborated from source by a hundred tests is one row), and each test's time
inside declarations against its time outside any (image replay, generators,
the test's own work).

### Which requests are slow?

A test binary can spend most of its time waiting on the shared daemon.
Set `HEATHER_DAEMON_TIMINGS` to an absolute TSV path before starting the
daemon or the suite. The file also receives local runs of the same commands,
so a single isolated case can be compared with a request under contention.
Use a new path per experiment. Each process appends to the file.

```sh
HEATHER_DAEMON_TIMINGS="$PWD/target/requests.tsv" scripts/test
HEATHER_DAEMON_TIMINGS="$PWD/target/ranges.tsv" scripts/test --isolate heather-cli native_owned owned_range_evidence
```

Read one row per completed request, identified by start time, process,
command, first source and native item. All durations are wall microseconds.
Add `queue_us` (both queues), `probe_us` (initial fast worker) and
`work_us` (heavy worker or local command) for server time. This excludes
process startup and transport. Concurrent requests overlap.

- `route` is `fast` for an answer from the initial probe, `miss` for a
  handoff to a heavy worker, `direct` for commands without a probe, or
  `local` for a standalone run. A duplicate waiting for another compilation
  can report `retry-hit` or `retry-miss`. The retry counts toward `work_us`.
- `miss` records the first known reason, e.g. `explain`, `no-answer` or
  `certificate`. Check `status` too. A fast worker can reject a request.
- `phases_us` lists named native phases as comma-separated `name=value`
  pairs. Times include nested phases and accumulate across the initial
  probe and subsequent work. For instance, `oc_bundle` is part of
  `lowering`. Adding the phases would count that time twice.

### Where did an interrupted native build stop?

The first native phase also opens `<stem>.phases.tsv` beside the request
file. For the first example above, run `tail -f target/requests.phases.tsv`
to follow the build. Heather appends a `start` row before entering each
phase and a `finish` row when it leaves, including error returns. A killed
worker leaves completed rows and any unmatched starts on disk even when
it never writes a request summary.

Pair events by `started_unix_us`, `pid`, `request_id` and `phase_id`.
The first five columns match the request summary. IDs distinguish repeated
phases and concurrent requests, including a probe that changes workers.
`request_us` measures time since the request arrived, including queueing.
`phase_us` is zero at start and gives the inclusive duration at finish.
If both `lowering` and `oc_bundle` remain open after a kill, the worker
was inside `oc_bundle`. A finish alone says nothing about success. Check
the request's `status` when available.

For native import work the final column identifies the module. A
`module` event covers an individual load. An `scc` event covers a
dependency group, named by its first module. A nested `scc-elab`
means whole-group replay did not answer and elaboration ran, possibly
with declaration reuse. These events contribute no extra summary
totals. To see the most expensive completed groups in a single run use
`sort -k11,11nr target/requests.phases.tsv | head` and look for
`scc` rows. Their durations include any nested work.

An `scc` without `scc-elab` can still run the kernel. To isolate that
cost, keep the module and declaration stores warm, use separate empty
native-answer stores and vary only the kernel verdict store. Fix the
binary, source, image policy and worker counts. Check that both runs
decode the same number of records and inspect the import phase before
comparing the certificate checks. For example, with `HEATHER_TIMINGS`
pointing to the file below, inspect the totals with

```sh
scripts/timings target/cutsat-items.tsv --top 1 \
  --columns 'records decoded,decl load ms,decl validate ms,decl relocate ms,decl restore ms'
```

Restore includes the kernel gate. A large fresh-versus-warm difference
there can come from a single expensive binding in a successfully
replayed group. A repeated `scc-elab` on unchanged source calls for a
different check. Verify that the recorded extensions cover every new
binding, including helpers synthesized during demand retries.

For a successful small export that loads CutSat's imports without
elaborating the solver, run from the repository root with a built CLI.
The first invocation primes the store. The second gets the same images
and verdicts but has to load the world again to produce an answer.

```sh
probe=$(mktemp -d "$PWD/target/imports.XXXXXX")
grep '^import ' lib/native/solver/cutsat_native.hthr > "$probe/imports_probe.hthr"
echo 'owned fn plain_word(x: u64) → u64 { x }' >> "$probe/imports_probe.hthr"
for run in prime replay; do
  cache="$probe/$run"
  mkdir "$cache"
  if [ "$run" = replay ]; then
    for d in modules-v1 decl-records; do ln -s "$probe/prime/$d" "$cache/$d"; done
    cp -R "$probe/prime"/entries-v1* "$cache/"
  fi
  HEATHER_KERNEL_WORKERS=1 HEATHER_MODULE_WORKERS=1 \
  HEATHER_DAEMON_TIMINGS="$cache/requests.tsv" HEATHER_TIMINGS="$cache/items.tsv" \
    target/debug/heather native owned "$probe/imports_probe.hthr" plain_word \
      --asm "$cache/plain_word.s" --cache-dir "$cache" --no-daemon \
      --limits dev,cpu=300,memory=6G || break
done
cmp "$probe/prime/plain_word.s" "$probe/replay/plain_word.s"
```

For fresh verdicts omit the `cp` line. Check the import phase and the
`scc-elab` events before interpreting the results. This control covers
the imported closure and a tiny certificate. Keep the real CutSat
export as a separate acceptance check.

For the cold native case, combine request timing with the evaluator profile
and the per-declaration timings. The first file includes the time spent
getting the imports ready. The second records elaboration and kernel work.

```sh
HEATHER_DAEMON_TIMINGS="$PWD/target/cutsat-requests.tsv" \
HEATHER_TIMINGS="$PWD/target/cutsat-items.tsv" \
HEATHER_READ_TRACE=1 HEATHER_READ_PROFILE=1 \
scripts/bench-probes --isolate linked/cutsat_solve
```

In the probe's `run.log`, `run samples` are observations of the untrusted
evaluator's current instruction every 4,093 steps, grouped by the definition
that owns the code. A delayed argument belongs to the code that created it.
Synthetic instructions with no source are omitted. These counts estimate
where evaluation steps go. Kernel reference counts use a separate scale.
Use `HEATHER_READ_PROFILE=all` to include short reads.

To iterate on certificate generation and checking, run the cold linked
sample above once, then reuse only its untrusted lowering.

```sh
HEATHER_DAEMON_TIMINGS="$PWD/target/replay-requests.tsv" \
HEATHER_TIMINGS="$PWD/target/replay-items.tsv" \
scripts/bench-probes --isolate linked/cutsat_solve --replay-lowering
```

The replay starts with an empty proof store. It loads imports, regenerates
the certificate and checks it, then compares the assembly with the linked
file. If the lowering ran again, the sample is rejected. Refresh the
lowering after changing the source or probe. The replay accepts
`--accept-stale-images` for exploratory work across builds. The ordinary
cold linked sample always requires exact imports and reruns the lowering.

### Isolating the native optimizer's demand pass

Each move in this fixture depends on the previous one. Only the last result
is requested, so the demand travels back one move per pass. The reference
walk and incremental search must return the same ordered list of views.

```sh
for expr in 'ordered_agreement(96)' 'reference_count(96)' 'search_count(96)'
do
  HEATHER_READ_TRACE=1 target/debug/heather eval --no-daemon \
    --cache-dir target/cli-check-images perf/bench/fixtures/native_demands.hthr "$expr"
done
```

Expect `True`, `97` and `97`. Compare the evaluator's `run` step counts
for the two count queries. The agreement query runs both algorithms.
Changing the chain length exposes scaling independently of placement,
assembly emission and certificate generation.

### Isolating the native planner's suffix reads

Each call reads the same id, and the final exit reads it once more.
This keeps the trie depth fixed and exposes repeated suffix walks.
The probe forces the count and the call-crossing test for every row.

```sh
for n in 64 128 256 512
do
  HEATHER_READ_TRACE=1 target/debug/heather eval --no-daemon \
    --cache-dir target/cli-check-images perf/bench/fixtures/native_plan_suffixes.hthr "suffix_count($n)"
done
```

Expect `2209`, `8513`, `33409` and `132353`. The answer sums the live
counts from 1 through `n + 1` and adds `n` crossings. Doubling the chain
should roughly double the evaluator's `run` step count. Projecting both
fields of an unshared recursive result can make the work quadratic.

### Compiling several entries of one module

Use `--asm-dir` with an existing directory to share import loading. The
compiler checks each certificate in its own copy of the source environment.
The command stops at the first error and leaves completed exports in place.
The request timing covers the batch and names its first function.

```sh
out=$(mktemp -d)
target/debug/heather native owned examples/owned-native/stack_arguments.hthr \
  narrow_eight narrow_nine wide_nine wide_nineteen narrow_twenty_three \
  --asm-dir "$out" --cache-dir target/cli-check-images
```

## What the report shows besides totals

Every heaviest-declaration row carries the gate's **µs per evaluator step**
and the **rescope** count (`shift_global_nodes`: nodes the kernel walked
rescoping definition bodies and global references into the ambient Ψ), and
a **per-step outliers** section lists the items whose gate costs at least
ten times the file's median per step. A table sorted by total hides that
family: few steps, few queries, and seconds in what each step touches
(`issues/refl-theorem-step-cost.md`, where fourteen refl theorems were
invisible at 0.5–1 s each). The snapshot keeps the file's per-step median and
its own outlier list (`items.outliers`), so the section does not depend on an
item also being among the heaviest by total.

## Is this change faster? `scripts/perf ab`

A snapshot answers *what is slow*. Whether one change made it faster is a
different measurement, and it is the one that keeps going wrong by hand:

    scripts/perf ab --marker global_sig_rescopes            # HEAD vs this working tree
    scripts/perf ab --base HEAD~1 --samples 5               # the last commit against its parent
    scripts/perf ab --patch round.patch --touch             # on a box without git (furnace)
    scripts/perf ab --replay                                # re-render the last report, measuring nothing
    scripts/perf ab --source-patch showcase.patch           # a change to lib/ or a showcase: one binary, two source trees
    scripts/perf ab --base REV --whole-tree --file F        # compiler and lib/ changed together: each binary over its own tree

It builds both binaries, parks a copy of each (a `cargo build` writes one
path, and an A/B builds twice), interleaves `--samples` cold checks of each,
and reports counters and seconds **separately**. The `before` tree is a reused
git worktree at `--base`, keyed by commit so its cold build is paid once — or,
with `--patch`, this tree with a diff reversed and restored afterwards, which
is what a furnace checkout needs because it has no `.git`
(a furnace checkout is a plain copy of the working tree).

What it refuses to let you get wrong, each because it happened:

- **Which binary is which.** The two are hashed and an identical pair is a
  hard error: `cargo build` will hand back the artifact it already has when it
  judges a tree fresh, which on furnace it does routinely — the checkout is an
  rsync of the working tree, so source mtimes are the *local* ones while
  `target/` lives on a volume that outlives instances. `--touch` defeats that;
  pass it there always. `--marker COLUMN` is the strongest check available when
  a round adds a counter: the after binary must emit that `--timings` column
  and the before binary must not.
- **Counters and seconds are different claims.** Counters are exact on one
  tree and equal across machines; the report lists every column that moved and
  says how many did not. A round whose verdicts should not change reads that
  list, not the clock. Seconds are environment-local and get the per-sample
  spread printed beside the median, with the verdict `separate` only when the
  two sample sets are disjoint — otherwise `SPREAD EXCEEDS THE DELTA — not a
  result`.
- **A loaded box.** Load average is printed and warned about above a quarter of
  the CPU count. A desktop under a game once read a −8.9 % gate win as −2.9 %
  and invented a +35 % per-item regression that a quiet box puts at −1.3 %
  (`issues/signature-rescope-multiplicity.md`).
- **Items that are not really there.** The per-item table ranks only items every
  sample on both sides reported, and only above a 5 ms floor: a snapshot keeps
  the heaviest N items plus the per-step outliers, so an item near that cut
  drifts in and out between samples and its "delta" is the cut moving. What was
  dropped, and why, is printed.

`--mode` picks what each sample is: `cold` (the default, an empty cache
directory), `warm` and `edit` (over a seeded one), or `bare`, the command with
no cache named at all. `bare` is what a plain `heather check file` runs, and
it is its own workload: nothing is published or hashed for a store, and
whatever the run reuses it has to have produced itself
(`issues/cacheless-run-rechecks-loaded-modules.md`).

### A round that changed both: `--whole-tree`

When a round changes the compiler and `lib/` together, neither mode above
applies. The before binary cannot check the after tree's library, because it
emits constructors the library no longer has, and the after binary cannot
check the before tree's. `--whole-tree` (with `--base`) runs the before binary
inside its worktree, over that commit's sources. Each side is then one whole
tree, and a moved counter is the round's combined result. The native build
workload (`COMPILE_X86`, `examples/x86-native/levels.hthr`) is the usual
reason to use it.

### A source change: `--source-patch`

A change to `lib/` or to a showcase is the same measurement pointed the other
way — **one binary over two source trees**, where the binary A/B is two
binaries over one. Without this, `ab` builds the same binary twice, finds the
hashes equal and refuses the run, correctly by its own rules
(`issues/perf-ab-source-patch.md`).

    scripts/perf ab --source-patch round.patch --samples 3
    scripts/perf ab --source-patch round.patch --heather target/release/heather   # skip the build
    scripts/perf ab --source-patch round.patch --file docs/showcase/calc_text.hthr:lib/std,lib/std/parser

Everything above still holds — the interleaving, the spread verdict, the
loadavg warning, the item filters, the replay. Four things differ:

- **The provenance assertion is inverted.** The binary is *supposed* to be
  identical on both sides; it is the two source trees that must differ. So the
  refusals are the mirror image: a patch that names no files, a patch whose
  reversal leaves every file byte-identical, and — the one worth knowing — a
  patch that touches `crates/` or `Cargo.*`, which breaks the premise that the
  binary is fixed. That last case is what plain `--patch` is for.
- **A moved counter is the result, not an alarm.** In binary mode a counter
  that moved means the round changed behaviour it did not mean to. For a source
  change, term growth is exactly what is being traded for readability, so the
  moved columns are the finding and are ranked by how far they moved.
- **The corpus defaults to the files the patch touched**, where any of them is
  in the corpus, because measuring the default showcase would be measuring
  something else. Where none is — the change reaches the corpus only through an
  import — the report says so, so that "no change" is not read as a finding.
  `docs/showcase/calc_text.hthr` is **not** in the corpus (its own
  `parser_core` clashes with the library's on a shared `-L` path), so name it
  with `--file`.
- **`--marker` is refused**: it asserts a column the *after binary* adds, and
  there is only one binary here.

A last thing this mode does not decide: whether the change is worth making. A
readability round is not a perf round — if the nicer spelling costs, that is a
finding about the language or the kernel to file, not a veto on the edit
(`issues/showcase-spec-relations-as-records.md`). This measures; it does not
gate.

The raw tables are left under `target/perf-ab/raw/` and the whole report is
replayable from `target/perf-ab/last.json`, so re-reading an A/B costs nothing.

`scripts/perf ab-selftest` asserts the report's pure logic — the spread verdicts,
the two filters above (each of which this report shipped without for an
afternoon), and that the two modes read a moved counter differently. It is not in `scripts/test`: there is no python test lane here (the one
tested script is the node runner, `scripts/test-target-runner.test.mjs`). Run it
by hand after touching `report_ab`.

## Probing one declaration

`heather check --cache --only <item>[,<item>…] --timings f.tsv <file>`
elaborates and kernel-checks exactly the named declarations (`name` in the
root module, `module::name` anywhere in the closure) over a prefix replayed
from the store, publishes nothing, and labels the run row `only=…` so that
`scripts/timings` says so and refuses to diff it against a whole run. Counts
reproduce a whole run's to the unit or nearly (see
`docs/infrastructure/check-only-design.md` §4 for the one measured exception); times are a
series of their own. The store must hold an image of the module first:
`heather check --cache <file>` once.
