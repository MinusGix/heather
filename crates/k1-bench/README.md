# K1 scaling benchmarks

Run from the workspace root on an idle machine. Compare the same build profile,
CPU and mode across revisions. Unified reads the checked-in Wave files from `crates/k1-corpus/`.

These measure time. How the *number of steps* grows with a program is checked by
an ordinary test, `crates/k1-corpus/tests/growth.rs`. Its counts are the same on
every machine. Add a case there when a construct turns out to cost too much.

```sh
cargo run --release -p heather-k1-bench -- --quick
cargo run --release -p heather-k1-bench -- --full --json
cargo run --release -p heather-k1-bench -- --million
cargo run --release -p heather-k1-bench -- --eval
cargo test -p heather-k1-bench
```

The standalone `--eval` mode exports the full tactic, num and tactic_engines
projects and replays each wire in both kernels. Each row reports median
nanoseconds for five checked WHNF calls after one warmup. The flat arena
exports the resulting head and releases scratch storage inside the timer.
Both kernels must return the project's `True` constructor on every call.
Elaboration, replay and input construction are untimed.

Quick (default) takes the median of 3 batches, full and million use 11.
The harness doubles repetitions to reach 3 ms before sampling. Times include
dropping results. Input generation is untimed. Two exceptions to calibration
are instance queries (32 fresh declarations per batch) and append (one growing
prefix). The smoke test runs one pass without performance thresholds.

- Parser rates use decimal MB and count AST declarations, expressions,
  statements and patterns. Size is declaration count or nesting depth.
- Elaboration uses pre-parsed input and includes K1 checking. Compare inferred
  and explicit identity calls under the same dependent telescope to estimate
  contextual meta and zonking overhead. These are whole-module timings.
  At 50 binders each variant passes all 50 identity results through two
  25-argument calls and combines the results to stay within arena depth limits.
- Instance times are per query declaration after registration. The successful
  instance is oldest. Distinct heads test the index, shared heads test a
  worst-case scan of mismatching conclusions in one bucket.
- Open WHNF measures checked reduction in a local context. The other open rows
  elaborate a computed function type and a dependent induction proof using J.
- Spine and projection use public def_eq, including type checks. Size counts
  arguments or tail observations. Level substitution reverses the parameters.
  Wire encodes a chain of definitions and replays it, including decoding.
- `k1.replay` and `k1-arena.replay` time one batch of six independent K1
  wire files embedded from the K1 corpus. Parsing, elaboration and encoding
  happen before timing. Size counts source declarations across all files.
  RSS samples the whole process after each case and includes earlier workloads.
- Append measures each interval since the previous size, normalized to 1,000
  declarations per operation. Axioms share a Nat type. RSS includes allocator
  retention and earlier workloads. It is blank (JSON null) without Linux procfs.

JSON is an array keyed by case and size. Unused throughput rates are zero.

## Unified release comparison

```sh
cargo run --release -p heather-k1-bench -- --unified
```

Each row runs in a fresh process. Times are independent medians after one
discarded warmup. Peak RSS is the Linux process high-water mark across setup,
warmup and measurements (— when unavailable). Throughput uses decimal MB
and unrounded elapsed times. The compiler version comes from `rustc -V`.

- Both kernels replay the same wire format for successor chains and six real
  corpus files. The parent encodes synthetic definitions outside the worker.
- Parsing includes AST destruction. Wave files are read before timing.
- The arena elaborator checks pre-parsed zero-argument functions returning zero.
  Rollback times include rejecting a false equality and restoring the module.
  The harness checks that no declaration was published and the size is unchanged.
- Each diamond has a base, 98 arms and a join. Only `build_file` is timed.
  Warm and opaque-edit runs prime a fresh cache first. The edit changes only
  the base proof. All three phases verify the project after timing.
- Omega uses 100 weighted bounds. The two times sum the per-problem costs
  of proof generation and kernel admission separately within each sample.

See the [retirement record](../../docs/kernel/elab-v2-retirement.md) for the final paired measurements.

### Historical release run on master `b59efe0ce` with the benchmark changes

**K1 unified** · AMD EPYC 9V74 80-Core Processor · rustc 1.100.1 (20ddd0171 2026-11-25) · 1 warmup, median of 3

| Component | Workload | Time (ms) | Throughput | Peak RSS (MiB) | Additional measurement |
|---|---|---:|---:|---:|---|
| k1 | 10000 defs | 11.462 | 872428 decls/s | 6.7 | — |
| k1-arena | 10000 defs | 5.348 | 1869719 decls/s | 3.5 | — |
| k1 | 100000 defs | 95.562 | 1046446 decls/s | 54.2 | — |
| k1-arena | 100000 defs | 21.608 | 4627933 decls/s | 17.5 | — |
| k1 | Corpus (132 decls) | 63.378 | 2083 decls/s | 3.3 | — |
| k1-arena | Corpus (132 decls) | 57.219 | 2307 decls/s | 4.3 | — |
| syntax-v2 | 10000 functions | 20.688 | 17.35 MB/s | 13.0 | — |
| syntax-v2 | Wave 1+2 (20 files) | 1.990 | 31.96 MB/s | 2.4 | — |
| elab-v2 | 10000 functions | 28.115 | 355680 decls/s | 12.4 | Rollback 25748 ns |
| elab-v2-arena | 10000 functions | 7.432 | 1345573 decls/s | 7.6 | Rollback 12018 ns |
| elab-v2 | 100000 functions | 286.730 | 348760 decls/s | 98.0 | Rollback 26760 ns |
| elab-v2-arena | 100000 functions | 93.401 | 1070654 decls/s | 55.3 | Rollback 14992 ns |
| k1-modules | 100 files, cold | 277.817 | — | 3.7 | 100 rebuilt |
| k1-modules | 100 files, warm | 74.677 | — | 4.4 | 0 rebuilt |
| k1-modules | 100 files, opaque edit | 38.358 | — | 4.0 | 1 rebuilt |
| k1-omega | 100 solve + emit | 9.350 | — | 2.7 | Kernel check 257.107 ms |

## Interdependent workloads

Quick also runs the 10,000-declaration tier. To run just the new cases at
10,000 and 100,000 declarations in sequence, use

```sh
cargo run --release -p heather-k1-bench -- --mathlib --json
```

These rows time one wall-clock pass each, excluding input generation and
result destruction. Repeat the process for independent samples. RSS is live
process memory with results retained. Peak is Linux VmHWM (JSON peak_kib),
including previous rows, generation, and allocator retention. Neither is a
per-case allocation count. Missing procfs values are null.

- `math.instance` times 32 checked queries against 256 or 2,560 base
  instances. Two intermediate classes require the same base dictionary.
  Every candidate shares the first key and the oldest matches the second.
- `math.simp` times 32 proof-producing simplifications against as many
  checked parameterized theorems. All share one function head. Each goal
  must reach the last rule. Both table cases exclude registration.
- `math.single` parses, elaborates, checks and collects a single file with
  implicit arguments, Nat matches, chain and tree edges and equality proofs.
  It sums `math.parse`, `math.elab` (Module::extend_with including arena checks
  and collection), and AST destruction. RSS sampling is outside the timers.
  `math.export` converts checked arena declarations to K1 declarations.
  `math.encode` writes one wire file. `math.replay` and `math.arena` decode
  and check those identical bytes with four million nodes and eight million
  vector elements allowed. Arena teardown happens inside its replay API.
- `store.open` validates the K1DB directory in memory. Packing is untimed
  and the segment stays resident across both replays. Each type and body
  uses its own one-axiom wire envelope to allow independent decoding.
  `store.lookup` checks both slices for 1,000 seeded random IDs with
  replacement. `store.decode1k` repeats those accesses and deserializes
  the expressions. `store.decodeAll` does the same for every row in order.
  Each starts with the open directory. None performs kernel checking or
  disk I/O. Declaration rates for these rows count records processed.
- `math.cold` builds ten equal source units in a fresh segment cache under
  this crate. Eight siblings import a common root and the final unit uses
  all eight. `math.warm` reloads the unchanged snapshot. `math.opaque`
  changes one opaque root body and verifies a changed proof hash, identical
  interface and exactly one rebuilt unit. Cold refers to the module cache
  only. The OS page cache is uncontrolled.
- After each DAG build, the corresponding `.k1` and `.arena` rows time full
  verification of the same pinned files in that order. Both include lazy
  reads, checksum checks, relocation, kernel checking and teardown. Each
  counts all declarations once, including opaque proofs, regardless of
  build misses. Neither fills the body cache. RSS is process-wide after
  each operation and includes memory retained from earlier rows.

Declarations/s counts newly checked local declarations, excluding repeated
imports. The warm cache and simp queries add none. As with other rows,
unused rates are zero.

### Release sample

AMD EPYC 9V74, rustc 1.100.1, one process per mode on base `a320f2f34`
with this harness. Cells give elapsed µs / live RSS KiB. Quick runs the
other suites first. Compare within a column.

| Case | Quick 10k | Mathlib 10k | Mathlib 100k |
|---|---:|---:|---:|
| `math.parse` | 22780.953 / 30412 | 21654.181 / 23844 | 539285.045 / 247512 |
| `math.elab` | 170895.272 / 44280 | 178746.989 / 43400 | 1842892.787 / 437352 |
| `math.single` | 198659.672 / 35532 | 203830.648 / 28908 | 2422799.703 / 292428 |
| `math.encode` | 35937.155 / 37772 | 41420.678 / 33484 | 583837.612 / 307948 |
| `math.replay` | 51987.563 / 37988 | 62277.995 / 32388 | 564637.362 / 333260 |
| `math.arena` | 47067.727 / 38736 | 51930.931 / 34192 | 472761.281 / 333260 |
| `store.open` | 353.782 / 38736 | 354.183 / 34192 | 3779.626 / 333260 |
| `store.lookup` | 460.863 / 38736 | 651.711 / 34192 | 578.861 / 333260 |
| `store.decode1k` | 2151.546 / 38736 | 2101.561 / 34192 | 2217.986 / 333260 |
| `store.decodeAll` | 20401.516 / 39608 | 20900.938 / 34820 | 212998.609 / 349052 |
| `math.cold` | 147596.910 / 61048 | 148760.625 / 56716 | 1450098.060 / 522024 |
| `math.warm` | 35413.185 / 61072 | 71420.996 / 56844 | 383070.027 / 456380 |
| `math.opaque` | 50868.538 / 61072 | 47399.456 / 57032 | 485083.781 / 459392 |

## Adversarial four-point suite

Run on Linux with procfs and a writable crate directory. The benchmark uses
private temporary project and wire directories there and removes them on exit.

```sh
cargo run --release -p heather-k1-bench -- --scale-suite
cargo run --release -p heather-k1-bench -- --scale-suite --json
cargo run --release -p heather-k1-bench -- --scale-full
```

Full doubles the project, competing instance and warm live prefix grids and
raises synthetic replay to 32,768 declarations. The depth and checker-limit
probes and pinned full corpora stay fixed. See [the measured report](SCALE_REPORT.md)
for inputs, phase boundaries, flags, and projection caveats.

Each point uses a fresh process and a 64 MiB worker stack. Input construction
and the discarded warmup are outside the timer. The median covers five samples
(three if warmup took at least 50 ms). Peak RSS includes setup and all samples.
Replay fuel is measured separately after the serial wall measurements.

JSON contains one object per curve. Each point gives the actual size `n`,
median `ns`, `peak_kib`, declaration count, wire or segment `bytes`, registry
sidecar bytes, fuel, checked module count, snapshot node count and a limit code.
Unused counters are zero. Project sizes count active files only. Per-declaration
rates are emitted when declarations are counted. Limit 1 means the telescope
cap and 2 means depth or rewrite budget exhaustion. These curves have null
time exponents. Expected negative queries are timed through rejection.
Unexpected errors stop the suite.
