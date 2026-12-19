# K1 scaling benchmarks

Run from the workspace root on an idle machine. Compare the same build profile,
CPU and mode across revisions. No external dependencies or input files.

```sh
cargo run --release -p heather-k1-bench -- --quick
cargo run --release -p heather-k1-bench -- --full --json
cargo run --release -p heather-k1-bench -- --million
cargo test -p heather-k1-bench
```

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
  `math.replay` decodes and checks the same declarations from wire bytes.
  Encoding is untimed. Replay allows four million nodes and eight million
  vector elements for this generated input.
- `math.cold` builds ten equal source units in a fresh segment cache under
  this crate. Eight siblings import a common root and the final unit uses
  all eight. `math.warm` reloads the unchanged snapshot. `math.opaque`
  changes one opaque root body and verifies a changed proof hash, identical
  interface and exactly one rebuilt unit. Cold refers to the module cache
  only. The OS page cache is uncontrolled.

Declarations/s counts newly checked local declarations, excluding repeated
imports. The warm cache and simp queries add none. As with other rows,
unused rates are zero. The module and tactic sources are compiled by path
to keep the workspace lockfile unchanged.
