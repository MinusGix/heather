# Programs of growing size

`src/lib.rs` has a list of programs. Each can be written at any size: n
definitions, a record with n fields, a chain of n rewrites, and so on. They
show how the cost of each construct grows, before a real program finds out.

Two things use the list:

- `cargo run --release -p heather-k1-bench` times them. Each size is twice the
  last, until one takes too long or Heather refuses it. It also times projects
  of many files. `scripts/perf` runs it and draws the slopes. Use `--only NAME`
  for some of the programs, and `--limit MS` for when to stop.
- `crates/k1-corpus/tests/growth.rs` counts their steps, which are the same on
  every machine, and fails when one rises.

Add a program here when a construct costs more than it should.

`src/library.rs` loads modules of `lib/` into both kernels, for these programs
and for tests.
