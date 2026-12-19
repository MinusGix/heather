# Declaration-local elaboration spike

This sibling crate uses the syntax-v2 AST and the same K1 checker and
declaration sink as elab-v2. Only the boundary imports and exports K1
expressions. The open representation is a vector of nodes with u32 edges.
Each metavariable is a direct slot closed over the local telescope. Its
arguments are applications, so substitution also acts on those arguments.
Assignment inverts a distinct-variable spine and abstracts the result.
Zonking memoizes by expression index. Assignment and rollback discard the
memo before further reads. Failed comparisons undo tentative assignments.
No syntax node owns its children.

Only K1-checked declarations enter the module or callback. The spike
delegates checking inferred implicit domains and Refl endpoint conversion
to K1 at publication. It handles monomorphic declarations, positional
calls, typed lambdas and a two-arm Nat match with constant motive.
It has bounded recursive traversals, structural unification and no
deferred constraints, universe inference, general conversion, typeclass
search, tactics or general match compiler. The binary equality shorthand
assumes a small carrier. Invalid terms can fail late and valid programs
outside the fragment can fail early.

## Single-file experiment

Base `4a80210c7`, Linux AMD EPYC 9V74, Cargo 1.100.1, release profile.
The generator copies `k1-bench/src/mathlib.rs::single` including both
ancestor references, Nat elimination and implicit identity calls.
The separate verify run compared every K1 declaration structurally,
including bodies and reducibility, with zero differences at both sizes.

Each row reports independent medians from five fresh processes with a
warm build and alternating order. The clock covers `math.elab` including
module construction, checking and collecting declarations. It excludes
source generation, parsing, RSS sampling and destruction. Peak and live
RSS are Linux VmHWM and VmRSS in KiB immediately after elaboration with
source, AST, module and declarations live. These are process totals.

| Decls | Engine | ms | decls/s | Peak KiB | Live KiB |
|---:|---|---:|---:|---:|---:|
| 10,000 | elab-v2 | 180.950 | 55,264 | 44,640 | 44,640 |
| 10,000 | arena | 75.650 | 132,188 | 44,292 | 44,292 |
| 100,000 | elab-v2 | 1,813.183 | 55,152 | 428,444 | 428,444 |
| 100,000 | arena | 773.543 | 129,275 | 428,152 | 428,152 |

Reproduce from the repository root with

```sh
cargo build --release -p heather-elab-v2-arena --example single
for n in 10000 100000; do
  target/release/examples/single verify "$n"
  for mode in old new new old old new new old old new; do
    target/release/examples/single "$mode" "$n"
  done
done
```

Physical Rust lines including comments and blank lines total 854.
The frontend has 321, the K1 bridge 58 and the arena plus solver 249
before the test module. Unit and integration tests add 145 and the
benchmark adds 81. At this base elab-v2/src has 3,544 lines, including
1,613 in solve.rs (990 before tests).

The 2.39× and 2.34× speedups justify a staged port. RSS is essentially
flat. This experiment changes both representation and how much work the
frontend performs, especially for matches, implicit checking and conversion.
It cannot attribute the gain to storage alone. Before a full migration,
compare equivalent solver features on the corpus, include invalid inputs,
and test long shared application spines beyond this spike's depth limit.
