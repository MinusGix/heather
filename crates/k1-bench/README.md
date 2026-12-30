# Programs of growing size

`src/lib.rs` has the core list of programs (`CASES`). Each can be written at any
size: n definitions, a record with n fields, a chain of n rewrites, and so on.
They show how the cost of each construct grows, before a real program finds out.

Two things use the core list:

- `cargo build --release -p heather-k1-bench` followed by
  `scripts/capped target/release/heather-k1-bench` times them (JSON output for
  `scripts/perf`). Each size is twice the last, until one takes too long or
  Heather refuses it. It also times projects of many files.
- `crates/k1-corpus/tests/growth.rs` counts their steps, which are the same on
  every machine, and fails when one rises.

## Fast scaling & cost-per-unit suites

For fast iteration on asymptotic cliffs AND constant-factor costs (`µs/unit`,
`steps/unit`, `B/unit`, `MB/s`, and per-phase multi-module breakdown), build in
release mode and run with `--suite` and `--table`:

```sh
cargo build --release -p heather-k1-bench
MEMORY_GIB=16 CPU_SECONDS=120 scripts/capped \
  target/release/heather-k1-bench --suite micro,scale,projects --table --limit 150
```

Suites:

- `micro` (`src/micro.rs`): pure-Rust subsystem benchmarks (`k1-arena`,
  `k1-omega`, wire codecs) with zero stdlib startup.
- `scale` (`src/scale.rs`): end-to-end Heather benchmarks targeting DAG sharing,
  unary-number cliffs, tactic pathologies, elaborator per-decl floor, and kernel
  evaluation. Uses `Opened::extend` against `target/k1-cache` (override with
  `--cache DIR`) so stdlib imports load in a fraction of a second.
- `projects` (`src/scale.rs`): multi-module project builds (`chain`, `fan-in`,
  `instances-across-modules`, `tactic-in-leaf`) with phase percentages
  (`plan%`, `load%`, `write%`), incremental edit times, and on-disk `KB/module`.
- `core`: the legacy `CASES` + `PROJECTS` list.

Use `--only PAT` to filter by benchmark name, `--limit MS` to cap per-size
runtime, and omit `--table` for structured JSON output.

`src/library.rs` loads modules of `lib/` into both kernels, for the core
programs and for tests.
