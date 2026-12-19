# What should a native build pay for?

**Working map · 18 December 2026 · dependency replay and stack-room proofs**

Aim for a small edit to check only the work it changes, a fresh build to
check each fact once, and a compiler whose built-in passes are proved to
succeed on an independently specified domain. These goals overlap. They
also have different tests. A cache hit says little about a fresh build.
A success theorem can be expensive to instantiate.

## Where time went

**Earlier exact-policy probe incomplete.** On `cd7720225`, after cache cleanup,
`scripts/bench-probes --isolate linked/cutsat_solve` used the existing
dev binary, exact import policy, and fresh answer and verdict stores.
The child stopped on signal 9 with a 300 CPU-second limit. It wrote
no completed request row or assembly comparison. The cause and phase
remain unknown. Separately the warm retry test checked in 4.55 s with
11,941 cached declarations and zero new kernel checks.

### What does an unchanged dependency cost?

On `84554859e` two import-only CutSat probes shared warm images and
declaration records, with separate empty answer stores, one worker of
each kind, no daemon and `--accept-stale-images`. A deliberately absent
export stopped each probe after imports, before lowering. These probes
omitted the assembly adapter. Both decoded 21,306 records. The difference
was which kernel verdicts were already available.

| Seconds in the import path | Empty verdict store | Warm verdict store |
| --- | ---: | ---: |
| Entire import phase | 32.64 | 8.52 |
| Record load | 1.47 | 1.52 |
| Validation | 1.47 | 1.13 |
| Relocation | 2.40 | 2.44 |
| Restore, including the kernel gate | 24.01 | 0.81 |

These are diagnostic samples, with other work on the machine. The four
counters cover part of the phase. Three independent causes surfaced.

* **Rechecking.** Exact replay can feed a previously elaborated binding
  back through the kernel. The group starting at `solver_push_inv` took
  8.75 s with fresh verdicts and 62 ms with warm ones. One deeply nested
  search function dominated. [Splitting its branches](../../lib/std/tactic/solver_push_inv.hthr)
  brought the isolated check of that code from about 8 s to tens of
  milliseconds. This leaves the gate in place.
* **Re-elaboration.** In `linarith`, `lin_one_pos` synthesized a linked
  class, then suspended for a later declaration. Its failed attempt
  left 152 bindings outside the recorded extensions. The next run could
  not replay the group. [Demand checkpoints](../../crates/elab/src/module_pass.rs)
  now cover that synthesis. A [four-declaration regression](../../crates/cache/src/decl_cache.rs)
  checks the contiguous extensions and the world digest after round-trip
  replay.
* **Materialization.** Both runs loaded 2,393 sealed proofs and unfolded
  zero. The [image validator](../../crates/elab/src/module_image.rs) now
  records constant offsets as it checks each proof. Relocation checks
  every target, copies bytes only on a change and preserves sharing.
  Proofs with scoped global indices use the existing term traversal.
  The offsets never come from disk.

The [small import control](../../perf/README.md) uses the solver's imports
and an identity routine. With a common library and warm verdict seed,
the old and new binaries each decoded 21,368 records with no
`scc-elab` events. In two interleaved samples each, sealed proof loads
fell from 2,482 to **2**, with zero unfoldings and identical assembly.
Relocation took 2.99–5.42 s before and 0.58–0.71 s after. This compares
dev binaries with cross-build reuse enabled, under concurrent load.

### Reuse proved stack-room facts

The [room summary theorem](../../lib/native/bytes_level/bytes_level_placed_staged.hthr)
works for every incoming stack-room table. Each export establishes the
frame and ordered unguarded call list once per routine. Later rounds,
including the fixed-point check, use just those rows. For an unguarded
public entry, the old placement propositions also made the elaborator
unfold emission while classifying each statement. One chain of equations
now supplies both the emission and placement proofs via `paid_emit_sound`.

| CutSat certificate family | Old declarations | New declarations | Old steps | New steps |
| --- | ---: | ---: | ---: | ---: |
| Stack-room rounds and summaries | 912 | 103 | 3,207,846 | 661,591 |
| Emission suffixes and placement | 138 | 71 | 4,373,619 | 304,258 |

These are item counters from the full 68-routine certificates. The
kernel rejected isolated edits increasing a 24-byte call cost by one
and reducing a 728-byte entry budget by one. Total declarations fell
from 18,848 to 17,972. The assembly matched the linked file byte for
byte. Lowering still used 746,018,995 evaluator steps.

The new export took **99.8 s** with the assembly adapter, warm images,
cross-build reuse, empty answer and verdict stores, one worker of each
kind and no daemon. Imports took 26.8 s, lowering 28.3 s and certificate
checking 42.9 s. A separate import-only probe with the resulting verdicts
took 5.0 s in imports. Both decoded 21,686 records without re-elaboration.
Fresh restore still took 18.45 s versus 0.55 s warm. Loading and
validation together still took 2.06 s warm. These samples show where
work remains, with too much concurrent load for an end-to-end speedup
claim. They exclude the cost of rebuilding the solver after editing an
imported tactic. That edit took 145 s in the solver group alone.

### Why an upstream edit cost minutes

The solver's [native cache key](../../crates/cli/src/native.rs) includes
the transitive source closure. Once that key changes, the
[incremental path](../../crates/elab/src/module_pass.rs) considers
individual declarations. The CutSat group had 319 records. The trace
showed 272 lookups and exactly 47 freshly elaborated items. All 42
`owned fn` declarations ran again (136.24 s total), along with five
explicit `generate` blocks (8.10 s). Comparing the saved groups before
and after the edit found a matching source and static fingerprint for
every record and a matching name and hash for every old dependency slot.

A generator can inspect a sibling and emit a literal with no reference
to the sibling. The original incremental path therefore skipped
generators on every edit. The [read recorder](../../crates/elab/src/generator_reads.rs)
now covers one attempted declaration, including nested generators for
lifted loops. A suspended attempt discards its log before running the
declaration it demanded. The recorder checks types against the world
**on entry**. A lifted loop can inspect its own newly created state type.
Requiring that type to exist before replay caused 12 unnecessary misses,
worth 49 seconds in the first trial.

* The elaborated call, the evaluator's body reads and the globals issued
  by the host join the existing full-body dependency slots. Relocation
  and hash validation apply even if the output contains only a literal.
* A separate guard records queried names, their resolution, nominal
  type descriptions, ordered registry entries and evaluator dispatch.
  Adding a previously absent name or the first entry to an empty table
  can change a result without changing any existing binding.
* A successful replay carries the observations into the next cache
  entry. A version 6 record has no read evidence. It still supports
  exact replay. On an edit it needs a fresh generator run before it
  can support incremental reuse. Unsupported host searches and kernel
  fallback also require rerunning the generator.

This applies to ordinary incremental dependency groups. The partial
demand cache and ordered proof-edit schedules retain their separate
rules. [Regression tests](../../crates/cache/src/decl_cache/generator_tests.rs)
round-trip the cache and check the generated values from a new client.

### Measuring generator reuse

Export `cs_rd` from `cutsat_native.hthr` to exercise the whole solver
group while keeping lowering and certificate checking small. Prime the
cache once, then append an unused private function to the imported
`solver_push_inv.hthr`. Give each export a fresh answer store. Collect
`HEATHER_DAEMON_TIMINGS` for the `scc` and `imports` phases and
`HEATHER_TIMINGS` for fresh items. Compare assembly and check the
certificate. As a negative control, replace the body of the indirect
helper `canonical_global_name` in `owned.hthr` with a distinctive
`fail` and require the first generator to report it.

These dev samples used warm import images and kernel verdicts,
`--accept-stale-images`, one module worker, one kernel worker and no daemon.
The solver source matched across the edit. The samples cover an
incremental edit with a small export. The full 68-routine export and
the first run to populate the read sets have different costs.

| One unrelated edit | Before | With read tracking |
|---|---:|---:|
| Generators run again in CutSat | 47 | 0 |
| CutSat group | 90.63 s | 0.78 s |
| All imports, including CutSat | 109.60 s | 22.22 s |
| Whole request | 111.81 s | 24.45 s |
| CutSat declaration bundle | 8.56 MB | 14.36 MB |

All 319 source slices and static fingerprints matched. The assembly
was byte-identical and the changed helper failed at `cs_rd` as expected.
The earlier 145 s trace ran under different load. Use the paired
workload above to judge the scale of the improvement. These are single
samples, and some checks ran concurrently. Priming the new solver group
cost 106 s, with all 47 generators running.

Changing the unused function’s literal again after saving the first
edit took 15.73 s overall, including 13.42 s for imports and 0.59 s for
CutSat. All 47 generators replayed again. `Site::array_wide_finish`
took 3.81 s on the first edit and replayed on the second. Two
`generate decidable_eq` calls still ran in `bytes_level_update` and
`bytes_level_fill`, together costing 0.68 s.

### What was in those 13 seconds?

Only 1.46 s landed in the declaration validation timer. The edit changed
the transitive source keys of 158 groups. In a separate instrumented run,
151 of them reused every item, but still parsed their files, rebuilt
registries, captured declarations and published whole bundles. Across two
edits, 157 of the 158 bundles were byte-identical, accounting for 171 MB
written under both the exact and latest names.

The [native loader](../../crates/cli/src/native.rs) now tries the usual
exact key first. On a miss it can find an ordinary group by its own
sources, import edges and lint settings plus an ordered digest of earlier
registrations, scopes and aliases. The [projection](../../crates/elab/src/module_image.rs)
keeps the headers of plain private functions and the bodies of public
functions. Changing a private helper that a theorem uses still invalidates
the theorem through its dependency hashes. Every candidate goes through
the same dependency, opened-proof, registration and kernel checks as an
exact hit. Failure rolls back to the declaration pass. Generators, tactics,
local instance directives and other dynamic items stay on that pass when
the exact key misses. Older images need a first edit to populate the index.

The [bundle writer](../../crates/cache/src/decl_cache.rs) shares one file
across keys where hard links are available. It also stores repeated slots
once per bundle, distinguishing full and opaque reads of the same position.
CutSat's 43,013 positions use 1,977 distinct slots, reducing the bundle
from 14.36 to 11.66 MB. During recapture, sealed proofs with only constant
references can use their previously validated offsets.

These paired dev samples changed the same private literal after priming
both caches, with the warm settings above and fresh answers. Both produced
identical assembly and kernel-checked certificates. Times are diagnostic
samples under variable machine load. The timers overlap.

| Warm `cs_rd` export | `4a7e0c858` | With group reuse |
|---|---:|---:|
| Groups entering the declaration pass | 158 | 17 |
| Declaration lookups | 10,053 | 1,885 |
| Sealed proofs loaded | 1,085 | 2 |
| Parsing | 1.25 s | 0.17 s |
| Declaration validation | 1.28 s | 0.96 s |
| Bundle storage | 1.17 s | 0.34 s |
| All imports | 11.56 s | 6.47 s |
| Whole request | 13.33 s | 7.96 s |

With an older cache the first edit still took 12.61 s in imports.
Another warm edit took 7.10 s. Returning to the original exact source
took **5.12 s** in imports with zero groups entering the declaration pass.
Both sides of the paired run decoded 325 bundles and 21,687 records.

### Keeping a checked native world resident

The earlier 5.12 s repeat ran in a fresh process. In a separate test,
even a long-lived daemon visited all 325 groups again. Cyclic snapshots
were enabled only for exact freshness, so the cross-build experiment
with `--accept-stale-images` retained zero native worlds. Exact freshness
already supported resident snapshots.

The [daemon loader](../../crates/cli/src/native.rs) now keeps a checked
dependency prefix and a full snapshot in the bounded native cache under
both policies. A strict request can only take a strict snapshot. The
[source loader](../../crates/cli/src/loader.rs) resolves support roots,
checks directory changes and compares file contents before reusing a
graph. The resident key covers cache scope, source hashes, lint profiles,
ordered edges and group boundaries. A hit restores the checked state
under the current request's gate. A changed leaf can resume the dependency
hashes and registration digest with the matching prefix. A failed leaf
never enters the cache.

For each dev binary, start a new daemon with a private socket, warm
import images and verdicts, one worker of each kind, and the same
cross-build policy. Export `cs_rd` four times, moving `native-answers`
aside after **every** export. Append a trailing comment to the solver
before the third request. Check that the daemon PID stays fixed, every
trace says `no-answer` and all assembly matches. The first export and
the edit checked certificates, while the repeats reused their verdicts.

| Import time | `cc9d42495` | Two runs bracketing the baseline | Groups visited after change |
|---|---:|---:|---:|
| Start with warm disk | 5.14 s | 4.98–5.31 s | 325 |
| Repeat | 5.60 s | 3.20–3.24 ms | 0 |
| Edit solver comment | 6.52 s | 433–535 ms | 1 |
| Repeat edited source | 5.89 s | 3.47–3.66 ms | 0 |

Repeat requests took **0.77–1.31 s** including the voucher probe, queue
and worker. Probe setup alone took 0.53–0.82 s. The new daemon retained
one base and two full snapshots after the edit, with 698–703 MiB RSS
at the final status sample. These are small samples under variable load.

**Full world restoration.** On disk the [replay decoder](../../crates/elab/src/module_image.rs)
validates but skips retaining incremental metadata, and the [cache](../../crates/cache/src/decl_cache.rs)
reads shared slot indices directly. Native replay computes the requested
full or opaque hashes and their transitive inputs on demand. A displaced
binding falls back to a complete relocation index. The fresh-process
control still decoded 21,687 records and caught a deliberately broken
indirect generator helper. The timings show no clear startup win.
The full path now reuses scope and relocation buffers and refreshes the
elaboration view at group boundaries. Every binding still goes through
the gate.

### Running a probe without restoring the elaborator

Why 21,687? The compiler loaded the entire support and source graph to
elaborate a generated module. Its last operation was to ask the evaluator
for a handful of number lists. Even a caller with the certificate verdict
already on disk paid for all 325 groups when the lists were missing.

The [shared Heather code](../../lib/lang/ownership/owned_probe.hthr) now
takes the schema, program and options through one generated call. Resolve
rules, learners, loop passes and word passes in the **client** scope once.
Pass the same choices through planning, replay and read-back. The shared
code has its own checked cache entry. The standalone certificate keeps its
own imports and never needs the probe.

After a successful certified export, keep the [evaluator program](../../crates/cli/src/owned/program.rs)
for the actual reads. It contains bodies with their arities and original
positions, primitive assignments, computational redirects and ordered
roots. Only the untrusted machine can use it. The verdict store must bind
its exact bytes to the request, including the source graph, options,
freshness and semantics. The machine runs lowering again. A missing body
or a mismatch against the previous digest of the number lists discards
the result. Kernel fallback or a sealed proof read prevents publication.
Keep one revision per export and bound the directory to 128 MiB on a
best-effort basis.

The ordinary certificate path still requires its own verdict over the
exact generated certificate or a fresh kernel check and assumption check.
A first export, changed dependency or absent certificate verdict still
needs the checked world. Test the distinction by moving only
`native-answers` aside for a rerun, and **both** `native-answers` and
`native-programs` for full probe setup. Keep verdicts and warm module
images in place. Replace a generator helper with a failure to check that
the source graph invalidates the saved program.

**CutSat, dev binary, fresh processes.** Compared against `33a50de3b`
on the same `cs_rd` fixture, one module and kernel worker, warm disk
dependencies, `--accept-stale-images`, no daemon. Every export matched
the assembly. These samples include concurrent test load.

| State | Request time | Declaration records decoded |
|---|---:|---:|
| Previous CLI, warm certificate, answers removed | 7.01 s | 21,687 |
| First checked export with shared probe | 7.38 s | 21,687 |
| Warm certificate and program, answers removed, five processes | 215–546 ms, median 291 ms | 0 |
| Answers retained after rerun | 150 ms | 0 |
| Corrupted program, answers removed | 7.20 s | 21,752 |

A negative control changed the indirect generator helper
`canonical_global_name` to fail. The fresh process reported that failure
and wrote no assembly. Adding an empty search directory left the program
inputs unchanged but altered the certificate's recheck comment. That run
reused the evaluator inputs (51 ms), restored imports (4.66 s), checked
the new certificate (654 ms) and produced identical assembly.

The saved program occupied 2.69 MiB for 952 bodies. Rerunning it took
56–83 ms. Publishing it cost 46 ms of encoding on the first call. An
allocating `echo_fresh` export, which lacks the ordinary cached lowering,
took 5.66 s and then 222 and 205 ms with all caches left in place. The
three binaries matched and echoed the same input.

**Setup in isolation.** With both stores emptied on each daemon request,
generating text and forking took microseconds, signature detection
2–5 ms, and elaborating the former generated code 487–695 ms. Nine
fresh probe setups with one resident daemon took 29–195 ms, median 51 ms.
The second request was consistently slower. The shared module itself
cost about 0.7 s once on a cache miss.

Source discovery now dominates the short path. Memoizing canonical paths,
file checks and enclosing packages **within one walk** cut a fresh
process from 111,364 to 4,970 `readlink` calls and from 64,203 to 5,796
`statx` calls. Every request still reads each source. Next measure the
remaining scans and find a smaller checked environment for a genuinely
new export. Reusing evaluator inputs alone cannot check a new certificate.

### Direct shortening experiment

The [direct emitter](../../lib/native/bytes_level/bytes_level_direct.hthr)
(`54ec3419e`) and a saved CLI with the previous probe each kernel-checked
a fresh 68-routine CutSat export. Both used the updated library, one
kernel and one module worker, dev builds, no daemon, shared module
caches with `--accept-stale-images`, and separate empty native-answer
and verdict stores. Both assembly files matched
[`cutsat_solve.s`](../../crates/linked/generated/cutsat_solve.s) byte for byte.

| Per export | Previous CLI | Direct CLI |
| --- | ---: | ---: |
| Evaluator steps in `oc_bundle` | 789,761,387 | 746,018,995 |
| Certificate declarations | 20,032 | 18,848 |
| Certificate source bytes | 7,301,197 | 6,875,405 |
| Import preparation | 172.7 s | 168.4 s |
| Lowering | 36.0 s | 34.3 s |
| Certificate checking | 62.6 s | 71.3 s |
| Wall time | 274.6 s | 279.1 s |

**No end-to-end speedup established.** The runs overlapped other work.
The step counts compare the two probes on the same staging library.
The warm run below includes the per-module timing instrumentation.
The first runs included re-elaboration of the CutSat source. A further
direct run with warm imports and fresh answers and verdicts took
111.6 s. Imports took 34.9 s, lowering 25.4 s and checking 49.4 s.
The CutSat source group replayed in 1.4 s. The dependency group starting
with `solver_push_inv` alone took 8.3 s without entering `scc-elab`.
The verdict comparison above isolates the cost within that group.

The [byte generator](../../crates/cli/src/native/labels.rs) combines
assembly and spelling in one proof per window. For the 395 CutSat
windows, isolated theorem checks went from 6.72M to 5.71M kernel steps.
The kernel rejected a changed byte and a natural increased by 256. The
second change preserves the low eight bits, exercising the separate
claim about the natural-number list.

### Earlier measurements

One earlier local CutSat trace took **136.2 s** for 68 routines. It used
a dev binary, one kernel worker, shared images with cross-build reuse
enabled, and empty native-answer and proof stores. The linked assembly
matched. This trace illustrates the cost split under that cache policy.

| Phase | Wall time | What to measure next |
| --- | ---: | --- |
| Import preparation | 33.5 s | Image hits, decoding, relocation, repeated elaboration |
| Lowering | 29.4 s | Evaluator steps by producer and forced output |
| Certificate generation | 0.10 s | Size and duplication of the resulting proof |
| Certificate checking | 71.1 s | Time by theorem family and kernel gate |
| Other work | 2.1 s | Setup, lookup, adapter and remaining overhead |

`oc_bundle` is inside lowering. Even eliminating **all** lowering
would leave about 107 seconds on this trace. Optimizing the text
generator alone would save at most a tenth of a second. Changing
*what* it generates can affect the much larger checking cost.

A later [compaction change](../../crates/cli/src/owned/staged.rs)
(`3e241c050`) reduced generated declarations from 24,737 to 20,032.
In a separate saved-lowering replay, checking still took 61.2 s.
The two input equality families accounted for 2.9 s combined across
40 statements. They make a tractable test of sharing, with limited
upside on their own. These runs used different inputs to the checker
and do not establish a speedup.

## What would 50× require?

For the earlier workload, 50× would mean about **2.7 s end to end**.
Each of the three large phases individually exceeds that entire budget.
Keep two scoreboards.

- **Edit latency.** On a one-routine edit, count untouched routines
  whose proofs are checked again. Aim for zero outside the true dependency
  closure. A changed instruction width can affect distant branches, so
  separate stable routine facts from the final layout and link proof.
- **Fresh compilation.** Double the number of independent routines,
  then double one routine's size. Count evaluator steps, materialized
  words, checked declarations and peak memory. Near-linear growth still
  needs a small constant. Try instantiating a general producer theorem
  with a compact checked equation per routine and one final byte
  comparison. Measure normalization too. A single `refl` that reruns
  the whole compiler can hide the same work.

Track the speed of generated machine code separately with
[`scripts/bench-native`](native-benchmarking.md). Faster checking gives
no evidence about the performance of the resulting program.

## Dependencies

Solid arrows show prerequisites for the proposed experiments. Dotted
arrows show a possible payoff that still needs a measurement. The compiler
uses the direct path. Universal acceptance by the checker remains open.

```mermaid
flowchart TD
    P["Phase and module events survive interruption · implemented"] --> M["Measure a fresh build, a replay and one edit separately"]
    M --> I["Imports and edits"]
    M --> C["Certificate checking"]
    M --> L["Lowering"]
    I --> I1["Count decoded, relocated and rechecked records"]
    I1 --> I3["Roll back linked class synthesis and relocate sealed constants lazily"]
    I3 --> I2["Reuse unchanged dependencies and bound disk growth"]
    I1 --> I4["Track generator reads across edits · implemented"]
    I4 --> I2
    I2 --> I5["Restore a checked resident prefix · implemented"]
    I2 --> I6["Decode replay metadata selectively and hash on demand · implemented"]
    I6 --> I7["Rerun from sparse evaluator inputs · implemented"]
    I7 --> I9["Shrink the checked world for first exports"]
    I5 --> I8["Share probe code and resolve registrations once · implemented"]
    I8 --> I10["Reduce remaining source discovery work"]
    C --> C1["Group costs by generated theorem family"]
    C1 --> C3["Check frame and call summaries once for every stack-room round"]
    C3 --> C2["Share one proved result per routine and stage"]
    L --> L1["Count planner work, emission and packing separately"]
    L1 --> L2["Share computed data and remove repeated walks"]
    N["Near lowering succeeds"] --> S["Layout survives shortening · proved"]
    S --> D["Shorten emitted fragments · implemented"]
    D --> X["Check final lowering and bytes per export · implemented"]
    D --> A["Prove staged emission agrees with near lowering"]
    A --> B["Prove the checker accepts all rebased cuts on the supported domain"]
    B -.-> C2
    X -.-> C2
    D -.-> L2
    I2 --> G["Measure end to end and check the acceptance suite"]
    C2 --> G
    L2 --> G
```

The proof track can start on one routine while the timing experiments run.
The [compiler success plan](proving-the-compiler-design.md) also needs a
proof of the starting premise, including allocator progress and frame
bounds. A change to branch layout cannot discharge that premise.

## Three experiments that can run independently

[Request timing](../../crates/cli/src/daemon/timing.rs) now writes
phase starts and finishes as events arrive. Match unfinished work by
request and phase ID. The [interruption test](../../crates/cli/tests/daemon.rs)
kills a blocked compiler and checks the unfinished event survives.
A partial trace cannot supply a successful request summary.

1. **Proof checking.** Reuse the saved lowering with a fresh proof store.
   Group the [generated statements](../../crates/cli/src/owned/staged.rs)
   by family and routine. Each byte window now shares one
   `BytePrefix` proof for assembly and natural-number spelling. This
   saves three declarations per window less one final projection.
   Measure the two `input_eq` families separately.
   Determine which facts the source and specification genuinely share
   before abstracting over their differences. Compare a bounded proof
   per routine against the existing splits. Measure total check time,
   kernel time and peak memory. Fewer statements can still force more
   conversion. Reject a change that weakens either source claim.
2. **Imports and edits.** Run an exact repeat, change one proof, then
   change a public definition. Track decoded records, failed replay
   attempts, kernel checks and elapsed time separately. The
   [symbolic prefix probe](../../issues/row-check-open-prefix.md) exhausted
   2 GiB with warm dependencies while its concrete control took about
   13 ms of declaration time. Treat that as a separate conversion
   investigation. A faster loader cannot fix an exploding proof.
3. **Lowering.** Split planning, staging, shortening and packing by forcing their results separately. Use the
   [suffix fixture](../../perf/bench/fixtures/native_plan_suffixes.hthr)
   for scaling and CutSat for total work. Commit `33d572432` reduced the
   isolated planner from 610.0M to 261.7M evaluator steps. Reprofile
   before specializing another list or map operation. Delayed work may
   be charged to its consumer.

Use the [probe instructions](../../perf/README.md) for the isolated
checks. Keep a fresh native answer, a saved lowering with fresh proof
checks, and an exact repeat as three distinct measurements. For a
performance claim use repeated interleaved samples at fixed worker
counts. Hold source, assembly, certificate claims and cache policy
constant. Report cold and warm results separately.

The [local lane and sentinel](../infrastructure/testing-architecture-design.md)
answer different questions. Keep small regressions on the edit path.
Use a fresh linked export for acceptance and a concurrent run for
memory pressure. Record the exact revision, any omissions and the
last complete green suite. A fast isolated build cannot certify the suite.

## What changed

The [owned probe](../../crates/cli/src/owned.rs) used to emit near
instructions, sometimes emit again with short flags, and walk bodies
again for checkpoints. It now saves cuts during emission and
[shortens the fragments](../../lib/native/bytes_level/bytes_level_direct.hthr)
directly. The final label scan, adapter, bytes, placement and proof
all refer to the same output. A failed final check fails the build.

The [producer proof](proving-the-compiler-design.md#what-direct-shortening-buys-us)
is now independent of recognition stability across changed suffixes.
The 39 conditional retry proof modules and their dedicated fixture
were retired. The [reference API](../../lib/native/bytes_level/bytes_level_plan.hthr)
and [direct comparisons](../../lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr)
remain. Removing a proof tree changes maintenance cost. The evaluator
never ran that tree in the first place.

## What can go away?

| Candidate | Evidence needed before removal |
| --- | --- |
| Short-label delimiters mixed with register placement | The checker still reads these tags. Give it a structured row consumer. Preserve existing serialized inputs at the boundary and exercise empty rows and reloads. |
| Parallel guard, room and emission logic in the owned probe | Share the implementation or prove correspondence, including early fixed points, failure and fallback. Keep the distinct allocating and nonallocating contracts visible. |
| Repeated intermediate lists in `oc_pack` and generated proof text | Count words forced, copied and checked by field. Remove a field only when its consumer can derive it cheaply. Keep bounded cuts that prevent conversion blowups. |
| Old checker snapshots and one-off cleanup | [Bound the store](../../issues/semantic-cache-lifecycle.md) by bytes and generation, preserve live bases, and test concurrent publication and recovery. A one-time cleanup reclaimed 15.1 GiB here. |

Keep source agreement, the calling convention, the exact bytes, and
the independent kernel check. Preserve the checked-witness interface
for outside producers. Verify any new built-in producer on its stated
domain even if every sample already passes the checker.
