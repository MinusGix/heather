# Declaration-local elaboration, stage 2

The open builder owns a flat vector of nodes and direct metavariable slots.
Each declaration (including a whole inductive block) resets that scratch.
After solving, only reachable roots are copied to an interning
`k1_arena::Arena` with 24-byte nodes and 4-byte expression IDs. Its
`add`, `add_ind` and `add_coind` transactions discard checker scratch and promote
generated signatures. Failed declarations publish no names, instances,
signatures or callbacks. The kernel checkpoint follows input export.
If a rejected declaration added nodes, the module replays its journal of
committed roots and blocks in allocation order, preserving published IDs.
This recovery costs a prefix recheck and temporarily holds two arenas.

`Module::extend_with` passes `Checked::Term`, `Checked::Block` or `Checked::Coind` to the
sink. Keep IDs with their owning module. `Module::len` counts kernel slots,
including generated recursors. The optional `Module::reference` converts
ordinary declarations for differential tests. Checking and storage never
construct a reference environment or Arc expressions.

## Supported fragment

- Monomorphic positional calls, typed lambdas, implicit pattern assignment,
  Nat elimination and equality. Local lets share their values under
  binders. A lambda application keeps even unused annotations and proofs
  subject to kernel checking.
- Universe holes in `Sort(_)` and `Sort(?u)`, natural offsets and binary
  `max`. Level equality isolates a single hole plus offset and checks for
  cycles after substitution. Export requires closed levels.
- Pattern solutions pass an occurs check including abstracted domains.
  Equal spines of the same hole need no assignment. Blocked non-pattern
  equations watch their term holes, including those in arguments. The
  assignment trail drives retries. Backtracking undoes watches, retired
  equations and both kinds of assignments.
- One small inductive per block with uniform parameters, arrow indices,
  explicit indexed constructor results and direct recursive fields.
  Flat matches support wildcards and optional trailing induction hypotheses
  with a constant motive. Struct projections lower to checked recursors.
- Small coinductive families with independent observations, direct
  recursion, projections and goal-directed `corec`. State types are
  independent of the indices. K1 checks the steps in declaration order.
- Instance arguments are resolved after ordinary constraints, with saved
  locals first. A flat trie indexes the class and up to seven argument
  heads. A heap merges matching leaves newest first. Failed candidates
  roll back assignments and allocations. Repeated classes must decrease.
- Zonking follows function and solution edges iteratively, memoizing each
  bare alias before applying arguments. Assignment and rollback invalidate
  the ID memo. Tests query all prefixes in descending order at 10k and 20k
  and bound growth of fuel and node/memo counts by 2.2×. A separate
  200-hop test checks saturation with two different arguments.

## Stage 3 gaps

Universe-polymorphic headers and instantiation, general max constraints,
general conversion, dependent match motives, mutual families, nested
patterns, recursive function lowering, tactics and corpus parity remain
open. Recursor motives and corecursor states live in Sort 0.
The iterative spine guarantee covers zonking. Other traversals, including
signature import and root copying, still have depth and fuel limits.
Instance search has no module graph or shared subgoal cache.

## Stage 2 release measurements

Linux AMD EPYC 9V74, Cargo 1.100.1. Five fresh processes per size and
build, interleaved with the unchanged Stage 1 build from `62906439a`.
Independent medians use the same timing boundaries as below. Peak and
retained RSS agreed. Separate `verify` runs matched every declaration
against elab-v2 at both sizes.

| Decls | Build | Wall ms | Peak KiB |
|---:|---|---:|---:|
| 10,000 | Stage 1 | 85.549 | 33,780 |
| 10,000 | Stage 2 | 77.183 | 32,832 |
| 100,000 | Stage 1 | 994.299 | 302,176 |
| 100,000 | Stage 2 | 934.071 | 296,372 |

## Stage 1 release measurements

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
