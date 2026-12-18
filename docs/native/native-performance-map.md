# What should a native build pay for?

**Working map · 18 December 2026 · direct shortening**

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
Profile whole-group replay before optimizing more source elaboration.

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
    I1 --> I2["Reuse unchanged dependencies and bound disk growth"]
    C --> C1["Group costs by generated theorem family"]
    C1 --> C2["Share one proved result per routine and stage"]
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
