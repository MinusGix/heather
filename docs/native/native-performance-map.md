# What should a native build pay for?

**Working map · 18 December 2026 · source snapshot `cd7720225`**

Aim for a small edit to check only the work it changes, a fresh build to
check each fact once, and a compiler whose built-in passes are proved to
succeed on an independently specified domain. These goals overlap. They
also have different tests. A cache hit says little about a fresh build.
A success theorem can be expensive to instantiate.

## Where time went

**Current probe incomplete.** On `cd7720225`, after cache cleanup,
`scripts/bench-probes --isolate linked/cutsat_solve` used the existing
dev binary, exact import policy, and fresh answer and verdict stores.
The child stopped on signal 9 with a 300 CPU-second limit. It wrote
no completed request row or assembly comparison. The cause and phase
remain unknown. Separately the warm retry test checked in 4.55 s with
11,941 cached declarations and zero new kernel checks.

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
arrows show a possible payoff that still needs a measurement. The two
routes to checked short jumps are alternatives.

```mermaid
flowchart TD
    P["Keep phase evidence on interrupted runs"] --> M["Measure a fresh build, a replay and one edit separately"]
    M --> I["Imports and edits"]
    M --> C["Certificate checking"]
    M --> L["Lowering"]
    I --> I1["Count decoded, relocated and rechecked records"]
    I1 --> I2["Reuse unchanged dependencies and bound disk growth"]
    C --> C1["Group costs by generated theorem family"]
    C1 --> C2["Share one proved result per routine and stage"]
    L --> L1["Count planner work, emission and packing separately"]
    L1 --> L2["Share computed data and remove repeated walks"]
    N["Near lowering succeeds"] --> S["Layout survives shortening · proved"]
    S --> R["Finish placement consumption and retry equality"]
    S --> T["Transport execution across changed offsets"]
    T --> D["Emit once and shorten the assembly"]
    R --> E["Keep retry and prove the second lowering succeeds"]
    E --> X["Connect the chosen route to owned export and exact bytes"]
    D --> X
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

First make an interrupted run informative. [Request timing](../../crates/cli/src/daemon/timing.rs)
accumulates phase totals in memory. In diagnostic mode write phase start
and finish events as they happen, keyed by request and worker. Kill a
probe mid-phase and confirm the last event identifies unfinished work.
Keep the final totals separate so a partial run never looks complete.

1. **Proof checking.** Reuse the saved lowering with a fresh proof store.
   Group the [generated statements](../../crates/cli/src/owned/staged.rs)
   by family and routine. Start with the two `input_eq` families.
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
3. **Lowering.** Split planning, first emission, second emission and
   packing by forcing their results separately. Use the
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

## A decision worth making before adding more retry proofs

Today [`Program::lower_both`](../../lib/native/bytes_level/bytes_level_plan.hthr)
threads short-label choices back through a flat placement list.
The nonallocating [owned probe](../../crates/cli/src/owned.rs) runs its
own `oc_emit_fast` twice when there are candidates. It checks `sh.ok`
and can keep the near result. Allocating programs follow a separate path. A theorem
about the first function alone cannot remove work from the second.

**Try one emission followed by an assembly rewrite.** Keep the near
emission proof and use [`Program::short_layout`](../../lib/native/bytes_level/bytes_level_shorten.hthr)
for reachability. The missing result relates runs at corresponding
instruction boundaries. Start with a diamond containing a call and a
return, then a backward loop. Relate entry offsets, fallthrough, jumps,
saved return addresses and the final observable state. Check what the
machine contract allows the program to observe about code addresses.
Recompute the entry adapter, offsets and bytes. A layout proof alone
cannot justify executing different bytes.

Keep the existing retry as a comparison. Test exact bytes on both signed
displacement boundaries, shared targets, empty rows and guarded calls.
For changed encodings, require an explicit specification and execution
proof before switching. Measure time spent in the second emission alone
and the cost of the replacement proof. Stop if relocation requires
stronger client assumptions or costs more to check than retry saves.

**If retry stays**, keep routine boundaries explicit until serialization.
Give each planned group a consumption theorem and a bound on the places
it can inspect. Compose the remaining allocation, indexed-update and
general loop cases with [nested ownership](../../lib/native/bytes_level/bytes_level_retry_nested.hthr).
Carry the label supply and inclusion of emitted prefixes through the
near walk. Derive [`RowEmissions`](../../lib/native/bytes_level/bytes_level_retry_consume.hthr)
and prove the owned fast path agrees. A near fallback can hide rejection,
so assert the second result directly.

## What can go away?

| Candidate | Evidence needed before removal |
| --- | --- |
| Replaying the source emitter to change jump widths | Execution transport, checked export and a measured win on the rewrite route. Keep the layout and displacement proofs either way. |
| Short-label delimiters mixed with register placement | A structured row consumer or a separate assembly pass. Preserve existing serialized inputs at the boundary and exercise empty rows and reloads. |
| Parallel guard, room and emission logic in the owned probe | Share the implementation or prove correspondence, including early fixed points, failure and fallback. Keep the distinct allocating and nonallocating contracts visible. |
| Repeated intermediate lists in `oc_pack` and generated proof text | Count words forced, copied and checked by field. Remove a field only when its consumer can derive it cheaply. Keep bounded cuts that prevent conversion blowups. |
| Overlapping proof entry points | The 39 `bytes_level_retry*` modules total 9,618 lines here. Identify consumers of each theorem before consolidating. Keep local lemmas that isolate failures and the direct retry tests. Measure runtime independently of line count. |
| Old checker snapshots and one-off cleanup | [Bound the store](../../issues/semantic-cache-lifecycle.md) by bytes and generation, preserve live bases, and test concurrent publication and recovery. A one-time cleanup reclaimed 15.1 GiB here. |

Keep source agreement, the calling convention, the exact bytes, and
the independent kernel check. Preserve the checked-witness interface
for outside producers. Verify any new built-in producer on its stated
domain even if every sample already passes the checker.
