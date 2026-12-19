# Sharing CDCL case proofs

The [existing XOR filter theorem](../../lib/std/data/xor_filter.hthr)
showed **no reduction**. Each slot has a different equality to prove.
The largest savings came when different alternatives led to the same
next proof. Two new [workloads](fixtures/cdcl_replay.hthr) use the
library's extraction table and XOR slots to exercise that situation.
They are examples, separate from the existing library caller.

| Proof | Replay nodes | Conversion queries | Evaluator steps | Kernel gate ms |
| --- | ---: | ---: | ---: | ---: |
| `XorEntry::picked_slot` | 159 → 159 | 2,494 → 2,494 | 1,354,722 → 1,354,722 | 1.6 → 1.4 |
| `merged_row` | 267 → 111 | 3,872 → 1,707 | 1,784 → 772 | 2.7 → 1.2 |
| `duplicate_slot` | 391 → 205 | 6,732 → 3,467 | 2,709,324 → 1,354,768 | 5.2 → 1.5 |
| `path2` | 171 → 75 | 1,211 → 532 | 34 → 24 | 0.8 → 0.5 |
| `path3` | 483 → 112 | 3,273 → 791 | 74 → 34 | 1.8 → 0.5 |
| `path4` | 1,235 → 149 | 8,111 → 1,050 | 154 → 44 | 4.7 → 0.8 |
| `shared_prefix` | 123 → 96 | 1,538 → 1,580 | 79 → 81 | 1.5 → 1.1 |

* In `merged_row` both lookups can come from either end of a merged
  edge. After joining the cases, replay proves table congruence once.
* In `duplicate_slot` the same key can be identified in two ways.
  Resolving that choice first saves a second three-way slot proof.
* In the synthetic paths each edge can face either way. At four edges
  the number of case eliminations falls from fifteen to four.
* In `shared_prefix` two different conclusions still need both branches.
  Sharing the three intermediate equalities shrinks the syntax but
  adds 42 conversion queries. Each binding also needs checking.

Each arrow compares independent replay at `6f38a704e` with shared
replay at `c2d9c3e62`. Queries count all `Tc::conv_ty` calls attributed to a declaration.
Steps count evaluator work. The CDCL search algorithm is unchanged.
A single cold pair with one kernel worker on an AMD EPYC 9V74 measured
167.41 → 175.19 seconds for the entire fixture including imports and
checking the tactic itself. These timings give no reliable overall
speedup estimate. Use the per-proof counters to compare work.

## Dependency-directed case selection

This second experiment starts with sharing already enabled at
`c2d9c3e62`. It changes only the replay strategy. The same binary
checks an expanded fixture on both sides.

| Proof | Replay nodes | Conversion queries | Evaluator steps | Kernel gate ms |
| --- | ---: | ---: | ---: | ---: |
| `dispatch` | 451 → 193 | 9,044 → 4,489 | 673 → 365 | 4.5 → 4.1 |
| `dispatch_first` | 221 → 153 | 6,502 → 4,228 | 521 → 365 | 3.7 → 2.3 |
| `guarded_row` | 163 → 143 | 3,635 → 2,843 | 960 → 945 | 1.8 → 2.9 |
| `guarded_slot` | 219 → 179 | 4,919 → 3,321 | 1,354,797 → 1,354,764 | 2.3 → 2.2 |
| `duplicate_slot` | 205 → 196 | 3,467 → 3,302 | 1,354,768 → 1,354,771 | 1.6 → 1.6 |
| `XorEntry::picked_slot` | 159 → 159 | 2,494 → 2,494 | 1,354,722 → 1,354,722 | 2.1 → 1.4 |

In `dispatch`, the last hypothesis determines which of two other
disjunctions is needed. In `dispatch_first` it comes first. Both
now need three case eliminations and two local proof bindings, as
checked by the [shape tests](../../lib/_tests/std/tactic/cdcl_replay_tests.hthr).
The underlying solver can still learn different DAGs in each order.
The two guarded examples use real library types. A disequality rules
out one branch before replay has to distinguish table rows or slots.
The existing library theorem `picked_slot` has no competing split.
The node, query and step counts for `merged_row`, the paths and
`shared_prefix` remained unchanged from the first experiment's shared
version.

One cold pair with one kernel worker measured 172.36 → 197.12 seconds
including imports. Other validation ran concurrently during part of the
second sample. The reductions in conversion queries are reproducible
counters. This run cannot establish a wall-time improvement or isolate
the cost of scanning and scoring the remaining rules.

## Pending premise index

The index saves a small amount of work on the eight-guard stress test.
It costs more on the existing XOR proof and the examples using library
types. The default builds it only for at least eight relevant case trees
**and** twelve theory rules. This is a heuristic based on these workloads.
The size of a proof term alone is a poor guide to how many rules compete
at each split.

These counts come from `--trace tactic/profile`. They include the whole
tactic on the evaluator machine, from reading the snapshot through CDCL
search, scheduler setup and proof construction. They exclude the host's
work answering requests and the kernel's work checking the result. The
earlier tables measure kernel counters, so their steps have a different
meaning.

| Proof | Forced scan | Forced index | Index change | Default vs `ec3a4d57c` |
| --- | ---: | ---: | ---: | ---: |
| `XorEntry::picked_slot` | 5,517,478 | 5,520,836 | +0.06% | −1.11% |
| `merged_row` | 2,716,316 | 2,725,606 | +0.34% | −2.63% |
| `duplicate_slot` | 16,218,191 | 16,248,993 | +0.19% | −0.68% |
| `guarded_row` | 2,236,894 | 2,243,990 | +0.32% | −3.86% |
| `guarded_slot` | 7,107,310 | 7,121,534 | +0.20% | −1.62% |
| `dispatch` | 4,815,843 | 4,839,703 | +0.50% | −2.92% |
| `guarded_path` | 22,332,379 | 22,255,488 | −0.34% | −3.94% |

The table records the initial index at `9a6b327d9`.
The forced comparison changes only the scheduler. The last column
compares the public tactic before and after the entire change. Both
new paths share the input, initial rule list and branch computations.
They also skip the search for common derived equalities when one side
uses only givens. Only `guarded_path` uses the index by default here.
It has eight disjunctions and fifteen rules. Each failed guard closes
one side while the surviving path needs all eight equalities.

The [probe](cdcl-size) repeats the library's `picked_slot` statement
as a free theorem. The EGraph and other XOR examples are fixture
theorems over library types. The two dispatch cases and guarded path
are synthetic. All eleven pre-existing proofs retained their expression
node counts. The new guarded path has 509 nodes.

In the cold comparison with `ec3a4d57c`, all twelve proofs had identical
kernel conversion queries and evaluation steps, including the library
theorem in place. For example, `guarded_path` had 3,615 queries and
148 steps on each side. One pair with one kernel worker measured
165.12 → 183.47 seconds for the entire fixture including imports and
checking the tactic. Other validation ran during the second sample.
This run establishes no wall-time improvement.

The [scheduler proof](../../lib/std/tactic/cdcl_index_schedule.hthr)
prompted a fix for repeated premises in a bucket. On rerunning
`--schedule` with that fix, `guarded_path` used 22,332,379 steps
scanning and 22,254,443 indexed (−0.35%). The forced index still
cost 0.06% extra on `picked_slot` and 0.33% on `merged_row`.
All twelve expression sizes stayed the same. The cutoff is unchanged.

Run each comparison with a release CLI that reports machine steps.
Each invocation checks both versions of every theorem in one module.

```sh
perf/bench/cdcl-size --schedule
git show ec3a4d57c:lib/std/tactic/cdcl_grind.hthr > target/cg-previous.hthr
perf/bench/cdcl-size --baseline target/cg-previous.hthr
perf/bench/cdcl-size
```

## Reproducing the kernel comparisons

For case selection, use a release binary and a clean checkout at
`ec3a4d57c` with the expanded [fixture](fixtures/cdcl_replay.hthr). For the first
experiment, use the checkout at `c2d9c3e62` and substitute `6f38a704e`
for the baseline in the diff. For indexing, use the current fixture
and substitute `ec3a4d57c` for the baseline. Reverse only the tactic.
The fixture imports the XOR library, so its cold run also measures the
original theorem in place. One sample suffices for counters. Use several
interleaved pairs to investigate timing.

```sh
git diff c2d9c3e62 HEAD -- lib/std/tactic/cdcl_grind.hthr > target/cg-replay.patch
scripts/perf ab --source-patch target/cg-replay.patch --heather target/release/heather \
  --only __fixture_only__ --file perf/bench/fixtures/cdcl_replay.hthr \
  --mode bare --samples 1 --kernel-workers 1 --cpu-secs 750
for side in before after; do
  scripts/timings "target/perf-ab/raw/cdcl_replay-${side}-1.tsv" \
    --columns 'total ms,gate ms,queries,steps' \
    picked_slot merged_row duplicate_slot path2 path3 path4 shared_prefix guarded_row guarded_slot dispatch guarded_path
done
perf/bench/cdcl-size
```

The separate [size probe](cdcl-size) wraps the tactic with a visitor
over its returned `Expr` and passes the original proof to the kernel.
It reads the slot statement from the library and repeats it as a free
theorem, then instruments the fixture. Run the probe with either version
of the tactic. Each expression occurrence counts once, including each
reference to a bound proof. Handles are leaves. These counts describe
the generated syntax before elaboration, without expanding constants.
