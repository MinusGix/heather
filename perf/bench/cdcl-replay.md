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

## Reproducing the comparisons

For case selection, use a release binary and a clean checkout with
the expanded [fixture](fixtures/cdcl_replay.hthr). For the first
experiment, use the checkout at `c2d9c3e62` and substitute `6f38a704e`
for the baseline in the diff. Reverse only the tactic.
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
    picked_slot merged_row duplicate_slot path2 path3 path4 shared_prefix guarded_row guarded_slot dispatch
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
