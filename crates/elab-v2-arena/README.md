# Declaration-local elaboration, stage 1

The open builder owns a flat vector of nodes and direct metavariable slots.
Each declaration (including a whole inductive block) resets that scratch.
After solving, only reachable roots are copied to an interning
`k1_arena::Arena` with 24-byte nodes and 4-byte expression IDs. Its
`add` and `add_ind` transactions discard checker scratch and promote
generated signatures. Failed declarations publish no names, instances,
signatures or callbacks. Caller-supplied nodes precede the kernel checkpoint
and can remain allocated after rejection.

`Module::extend_with` passes `Checked::Term` or `Checked::Block` to the
sink. Keep IDs with their owning module. `Module::len` counts kernel slots,
including generated recursors. The optional `Module::reference` converts
ordinary declarations for differential tests. Checking and storage never
construct a reference environment or Arc expressions.

## Supported fragment

- Monomorphic positional calls, typed lambdas, implicit pattern assignment,
  Nat elimination and equality. Local lets share their values under
  binders. A lambda application keeps even unused annotations and proofs
  subject to kernel checking.
- One small unindexed inductive per block, uniform parameters, direct
  recursive fields, exhaustive flat constructor matches with field
  binders or wildcards, and structs with dependent projections. Projections
  lower to recursors with earlier observations substituted into the motive.
- Instance arguments are resolved after ordinary constraints, with saved
  locals first. A flat trie indexes the class and up to seven argument
  heads. A heap merges matching leaves newest first. Failed candidates
  roll back assignments and allocations. Repeated classes must decrease.
- Zonking follows function and solution edges iteratively, memoizing each
  bare alias before applying arguments. Assignment and rollback invalidate
  the ID memo. Tests query all prefixes in descending order at 10k and 20k
  and bound growth of fuel and node/memo counts by 2.2×. A separate
  200-hop test checks saturation with two different arguments.

Stage 2 needs universe inference, general conversion and deferred
constraints, indexed/mutual families, nested patterns, recursive function
lowering, tactics and corpus parity. Recursor motives here live in Sort 0.
The iterative spine guarantee covers zonking. Other traversals, including
signature import and root copying, still have depth and fuel limits.
Instance search has no module graph or shared subgoal cache.

## Release measurements

Linux AMD EPYC 9V74, Cargo 1.100.1. Independent medians of five fresh
processes per size and engine, interleaved on the same host. Prior uses
the unchanged sources and example from `d54ceff46` built separately
against the same dependencies. Both arena runs matched all reference
declarations structurally at both sizes in separate verify processes.

| Decls | Engine | Wall ms | Decls/s | Peak KiB | Retained KiB |
|---:|---|---:|---:|---:|---:|
| 10,000 | elab-v2 | 177.275 | 56,410 | 44,704 | 44,704 |
| 10,000 | prior arena + k1::Env | 71.993 | 138,902 | 44,280 | 44,280 |
| 10,000 | direct arena | 90.931 | 109,974 | 33,716 | 33,716 |
| 100,000 | elab-v2 | 1,957.946 | 51,074 | 428,524 | 428,524 |
| 100,000 | prior arena + k1::Env | 817.754 | 122,286 | 428,164 | 428,164 |
| 100,000 | direct arena | 1,053.730 | 94,901 | 302,344 | 302,344 |

Wall time includes module construction, elaboration, checking and collecting
declarations. Generation, parsing, RSS sampling and destruction are excluded.
Peak and retained are Linux VmHWM and VmRSS immediately after elaboration,
with source, AST, module and declarations live. At 100k the direct backend
saved 29.4% of process RSS against the prior arena at 28.9% more wall time.
Frontend coverage and checking work differ between engines.

The shared-head benchmark registers 10k instances of Leaf(0,i), then times
10k query declarations. The diamond goes through Top(i) to Left(i) and
Right(i), each requiring Leaf(0,i). Setup and parsing are excluded.
Five-run medians were 34.543 ms (289,495 queries/s) and 145.442 ms
(68,756 queries/s), respectively.

Run from this crate. The lockfile override keeps the workspace lockfile
unchanged while the new dependency is confined to this crate.

```sh
mkdir -p target
cp ../../Cargo.lock target/Cargo.lock
export CARGO_RESOLVER_LOCKFILE_PATH="$PWD/target/Cargo.lock"
export CARGO_TARGET_DIR="$PWD/target"
cargo test -p heather-elab-v2-arena
cargo clippy -p heather-elab-v2-arena --all-targets -- -D warnings
cargo build --release -p heather-elab-v2-arena --example single
for n in 10000 100000; do
  for mode in verify old new; do
    target/release/examples/single "$mode" "$n"
  done
done
for mode in shared diamond; do
  target/release/examples/single "$mode" 10000
done
```
