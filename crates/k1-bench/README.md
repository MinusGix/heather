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
