# Declaration-local elaboration

The open builder owns a flat vector of nodes and direct metavariable slots.
Each declaration (including a whole inductive block) resets that scratch.
After solving, only reachable roots are copied to a
`k1_arena::Arena` with 24-byte nodes and 4-byte expression IDs. The
module checkpoints before exporting inputs. On rejection, `add_checked`
rewinds terms automatically. Export and block errors rewind explicitly.
Recovery is constant in the
committed prefix and removes only new inputs. Failed declarations
publish no names, instances, signatures or callbacks.

`Module::extend_with` passes `Checked::Term`, `Checked::Block` or `Checked::Coind` to the
sink. Keep IDs with their owning module. `Module::len` counts kernel slots,
including generated recursors. The optional `Module::reference` converts
the `CheckedTerm` payload for differential tests. It carries the declaration
and its universe arity together because interned type roots can be shared. The bridge reads nontrivial
universe arguments through the kernel's public export of individual leaves.
A module starts without a reference environment. The first tactic builds
a K1 view of the checked prefix. Later tactics synchronize just the missing
slots. Ordinary declarations never update that view. The default arena
enables interning when the initial file successfully installs omega.
`Module::with_interning(false)` disables this automatic choice. Use
`Module::with_interning(true)` to select sharing up front for large
computations in a multi-file project.

The solver uses K1 tag discriminants. One exhaustive table in `solve.rs`
specifies the children and binder depths used for traversal, comparison
and copying in both directions. Metavariables stay local. Recursors cross
the bridge as constants with the motive or state level appended to their
family arguments. The bridge test round-trips every entry in `Tag::ALL`.

Errors expose a UTF-8 byte `span`, a `message` and `is_resource_error()`.
Expression errors keep their innermost span. Deferred checks fall back to
the enclosing declaration when no more specific location is available.
When a body’s inferred and expected types are both equalities and
all metavariables are solved, the arena kernel decides endpoint conversion
at publication. Nested expressions still use elaborator conversion.

## Cutover syntax

`class Order<A: Setoid>` is a class that needs another. `bounds.rs` adds the needs of
a bound that nothing else gives, and `Search::without_needs` finds them for a type.

`class X<C> extends ToNat<C> as base` adds an initial dictionary field named
`base`. Omitting the tag uses the parent family name. The constructor takes
this field as an instance argument. A named field can override the default.
A child dictionary supplies parent evidence in instance search, coerces to
its parent and supports inherited methods.

Load `OPERATOR_PRELUDE` as ordinary source to opt into the four classes
`Not`, `And`, `Or` and `Ord`. Their methods are `not`, `and`, `or` and `le`.
Provide instances for the desired carriers. Explicit designations take
precedence. Projects with their own logical connectives pay no extra slots.

`omega()` and `le_unique()` recognize equality of Nat order proofs.
`cutsat(bound, ...)` checks intermediate Nat bounds before the goal.
Signed `iLe` uses cross sums or the imported constructor case definition.
Equalities under matching `OfNat` or `NegSucc` constructors lift Nat proofs.
For `rSame` on like-signed `MkRat` fractions the ring producer checks the
cross products. Every candidate is checked against the original goal.

Telescope export iterates over the domains. Closed declarations still have
to fit K1's nesting limit, including their result and body. The limit belongs
to the running thread (`crates/k1/src/nesting.rs`): 160 on an ordinary stack,
4,000 on the larger stacks that `heather` gives its threads. It only bounds
stack use, so raising it can't make a wrong proof pass.

## Wave 1

`cargo test -p heather-elab-v2-arena --test wave1_arena` parses each
of the seven unmodified files in `../k1-corpus/wave1` into a fresh module.
All 99 declarations pass, counting each checked block once. Each test
asserts the number of callbacks so skipped declarations fail the test.

## Arena benchmarks

Run these commands from the workspace root on Linux. If you set
`CARGO_TARGET_DIR`, substitute that directory for `target`.

```sh
cargo build --release -p heather-elab-v2-arena --examples
python3 crates/elab-v2-arena/examples/medians.py target/release/examples --quick --parity
python3 crates/elab-v2-arena/examples/medians.py target/release/examples
target/release/examples/single verify 10000
target/release/examples/single verify 100000
```

The driver runs seven rounds of fresh arena processes. It measures single
and rollback at 10k and 100k declarations, five feature workloads at 5k
each and all seven Wave 1 files. `--quick` runs one round without 100k.
`--parity` skips feature workloads, retaining the historical workload
selection without comparing engines.

Each row gives the workload, size or file, and engine followed by median
milliseconds, declarations per second and (for single and Wave 1) peak
Linux VmHWM in KiB. Rollback reports only nanoseconds per rejection
(median of 11 attempts against a checked prefix). For example,
`target/release/examples/wave1 new logic 11` times 11 iterations and
reports the median. Each iteration includes a fresh module, elaboration,
checking and collection. Parsing and destruction are outside the timer.

`single verify` checks the exported `step0` definition against a hand-built
K1 expression for `ident(Nat, x)`, compares batch and individual exports,
and replays the wire stream through the independent K1 kernel. Both
exports share the same conversion code. There is no second elaborator.

See [the retirement record](../../docs/kernel/elab-v2-retirement.md)
for pre-retirement comparisons and the baseline revision. The release
tables below describe historical builds.

## Blocks and corpus coverage

Defaults are elaborated in the declaration's lexical scope with only
the preceding parameters available. K1 checks even unused values before
publication. Closed defaults survive across files and are applied to the
actual prefix on a call. A bare reference keeps its explicit parameters.

Assignments introduce a new immutable version of a local `var` or `mut`
function parameter. A caller retains its original argument. A statement
`if` returns the visible state as Unit, a single value or a
right-nested Sigma. Branch-local bindings stay local.
K1 checks discarded assignments and unused local proofs.

`&mut` ([lend.rs](src/lend.rs)) is a new version too. `Module` keeps, for each function and class
field, which parameters are lent, and importers get that with the interface. A call that
lends runs before the rest of its statement: its places get their new values, and the call
then stands for its answer. The claims and proofs of theorems use the same functions.
A block, `if` or `match` whose arms change variables and also has a value ends in `ending`,
which gathers both. A call written without `&mut` is an ordinary one.

`while` and `for` become the library's `Loop` ([loops.rs](src/loops.rs)), so
they need `std::core::loop` in scope. The state holds the variables that the
body assigns, in the order of their declarations. Each loop is published before
its function as `f::loop`, closed over what it uses, with its
unfolding equation `f::loop_eq`. A `for` goes over a number from zero, a list from
its head, or an Option zero or one times. In a function with `decreases`, a
recursive call inside a loop has to give the same value in every round. The loop
then takes that value as an argument.

A test ([condition.rs](src/condition.rs)) is a Bool, a decidable proposition or a
Nat. Its arms, and the body of a loop, get what it says as hypotheses.

The corpus tests check all 74 files and 812 source declarations in
Waves 1–5, five selfcheck files with 140 declarations, all 13 standalone
corpus files and `tests/data.hthr`. They also replay the
exported streams through K1. Save `Module::len()` before an
extension and call `Module::reference_batch(start, &batch)` on the
collected callbacks for wire export. This preserves the universe arity
of each slot even if interning shares the same type between declarations.

## Tactics

The bridge handles `omega`, `rw`, `rewrite`, `rw_then`, `rewrite_exact`,
`calc`, `linarith_chain`, `simp`, `nat_ring`, `finite_cases`, `frame`, `expose`,
`unfold_eq`, `ext_sigma`, `ext_pi`, `chain_eq` and `congr_args`. Surface
arguments are elaborated locally. The producer receives solved terms
with rigid universe parameters. Proofs come back through arena checking.
For local rewrites, the producer can work under fresh hypotheses for
the rules and continuation. The bridge substitutes the actual arguments
before returning the proof. If matching fails, it retries with the original
terms and reports diagnostics in the original context.

After successful omega search, a short application of an installed law
can replace a refutation certificate. The reference kernel checks that
candidate against the closed goal. On failure the bridge keeps the
original certificate. The arena kernel checks the resulting open proof
in its enclosing declaration, including unused local bindings.

The first arithmetic installation stages the producer's declarations
and preflights them together with the client in a disposable arena.
A successful installation emits the helpers before the client. Failed
proofs leave the checked prefix and callback stream untouched.

## Supported fragment

- Lexical namespaces, shadowable `Type`, generated syntax heads, angle
  arguments, named constructor fields and receiver calls. Function-valued
  fields take precedence over methods in the family's namespace.
- Equality transport with `J` and legacy proof-first `j`, Unit, Empty,
  Squash and their eliminators. Lambda binders can use a known Pi domain.
- Dependent pairs via `Sigma`, tuples and `.fst` / `.snd`, strict equality
  (`SEq`, `SRefl`) and `SEmpty` with `ElimSEmpty`.
- Universe parameters on functions, axioms, theorems and nominal blocks.
  Calls infer levels or accept an explicit list, as in `@id.[u](A, x)`.
  Unconstrained type parameters in angle brackets generalize at the end
  of the declaration. Explicitly declared levels remain rigid.
- Positional calls, typed lambdas, implicit pattern assignment,
  Nat elimination and equality. Nat literals accept decimal, hexadecimal
  (`0x`), binary (`0b`) and octal (`0o`) digits with optional underscore
  separators, at any size. Local lets share their values under
  binders. A lambda application keeps even unused annotations and proofs
  subject to kernel checking.
- An argument that fails to check while its type still has unknowns waits. It is
  tried again whenever some of them are solved, and its first error is reported
  if that never helps. A failed try leaves nothing behind (`tried`, `postpone`,
  `settle`).
- A type settles the class instances it can before anything is checked against
  it, and so does a comparison that failed (`resolve_known`). Otherwise two
  equal uses of an operator look different, and both sides are unfolded.
- The expected type picks the constructor when types share a name, even if the
  bare name already means another one here.
- A solution may not mention variables its hole can't see. Holes inside it are
  narrowed first, where that removes the variable (`prune`).
- A comparison that gets expensive, in one step or in many, is given to the
  kernel if it has no holes and no free variables (`ask.rs`).
- Universe holes in `Sort(_)` and `Sort(?u)`, natural offsets and binary
  `max`. Level equality isolates a single hole plus offset and checks for
  cycles after substitution. Against a constant bound, each variable
  whose offset reaches the bound must be zero. Export rejects unsolved holes.
- Checking and unification use metered head reduction for transparent
  definitions, beta redexes, Nat elimination and inductive recursors.
  Theorems stay opaque. Conversion leaves original terms intact for K1.
- Pattern solutions pass an occurs check including abstracted domains.
  Equal spines of the same hole need no assignment. Blocked non-pattern
  equations watch their term holes, including those in arguments. The
  assignment trail drives retries. Backtracking undoes watches, retired
  equations and both kinds of assignments.
- Mutual inductives share a parameter telescope and support arrow
  indices, explicit indexed results and recursive fields under Pi. Matches
  accept explicit motives (a tuple for mutual blocks) or abstract variable
  indices and the scrutinee from the expected type. Each induction
  hypothesis uses its recursive field's member, indices and value. Supply
  IHs after the fields or with `with (...)`. Struct fields lower to primitive
  projections. A struct match applies its single branch to those projections.
  K1 checks dependent motives using definitional η.
- Bare field names bind unless they name a constructor of the field's
  normalized type. Earlier tests refine dependent field types. If the
  carrier stays stuck, an ambiguous constructor name is rejected. Bare
  IH names always bind. Nat literal patterns split on Zero and Succ.
- Nested patterns use first-match order. A row with no test in the chosen
  column follows every constructor. Each source arm must be selected at
  least once. With an inferred motive and a single index on a single member,
  two different constructors in that index rule a constructor out. This works
  for `Zero` and `Succ` and for the values of a plain enumeration. The generated
  motive returns Unit at the goal level in impossible cases, with a Triv minor.
  Unknown indices still require coverage.
- A match on several values splits the first one that a row tests, then the
  others inside each branch. Values that aren't variables are bound first.
  Recursion descends on the first split. Rows may name a whole value.
- A split also refines the types of the fields beside it, so in
  `ask(flag(b), k)` the function `k` takes what `flag` answers with. A later row
  that names a value of an indexed family keeps the value it named.
- Recursion may go to a part of a part, as in `Cons(a, Cons(b, rest))`, also
  through a function field.
- `P ∧ Q`, `P ∨ Q` and `P ↔ Q` are `And`, `Or` and `Iff` from `std::core::logic`.
  Without that module `P ↔ Q` is a pair of `P → Q` and `Q → P`.
- `class C<K> { add as +: K → K → K }` gives `+` a meaning at every type with a
  `C` (`src/operators.rs`).
- An arm that names the matched value gets the constructor it matched, also
  in a recursive fold. A call under a function field, as in
  `next(|b| bind(k(b), f))`, uses that field's hypothesis.
- An argument waits when it is `_`, or a lambda whose parameter types are not
  known yet. A variable stands for it until the later arguments and the goal
  have been used. An argument that is still unknown then is an error.
- A record's parents are ordinary fields, unlike a class's, which are found
  by instance search. Projection and update take the shortest path to an
  inherited field.
- Coinductive families have independent observations and direct
  recursion. Step types use the chosen index-independent state and the
  checked field signatures. Conversion reduces saturated projections of
  matching corecursors. A recursive observation constructs a suspended
  corecursor at the declared next indices. Bare corecursors never unfold
  and conversion does not use coinductive eta.
- Instance arguments are resolved after ordinary constraints, with saved
  locals first. A flat trie indexes the class and up to seven argument
  heads. A heap merges matching leaves newest first. Failed candidates
  roll back assignments and allocations. Repeated classes must decrease
  in size, with aliases unfolded.
- Zonking follows function and solution edges iteratively, memoizing each
  bare alias before applying arguments. Assignment and rollback invalidate
  the ID memo. Tests query all prefixes in descending order at 10k and 20k
  and bound growth of fuel and node/memo counts by 2.2×. A separate
  200-hop test checks saturation with two different arguments.

## Current limits

General max constraints remain open. Checked matches support explicit
generalization of multiple parameters and structural recursion on a
non-final argument. Direct positional recursive calls generalize changing
explicit accumulators and can apply the result to further arguments.
In a direct recursive Nat match the parent denotes Zero or Succ of the
current predecessor. Index discrimination
is limited to the outer Nat constructor. Non-variable scrutinees need explicit motives for dependency.
The iterative spine guarantee covers zonking. Other traversals, including
signature import and root copying, still have depth and fuel limits.
Instance search has no module graph or shared subgoal cache.

## Phase 2 release measurements

Seven interleaved rounds on CPU 2 of an AMD EPYC 9V74, Rust 1.100.1.
Times are medians in milliseconds except rollback (nanoseconds). Peak RSS
is in KiB. The 10k and 100k declaration diffs matched in full.

| Workload | Arena | elab-v2 | Arena RSS | elab-v2 RSS |
|---|---:|---:|---:|---:|
| 10k | 50.005 | 178.927 | 33116 | 45904 |
| Rollback 10k | 962 | 4196 | — | — |
| 100k | 552.984 | 2082.504 | 308764 | 438128 |
| Rollback 100k | 942 | 4297 | — | — |
| pair | 0.967 | 1.793 | 2364 | 2452 |
| erased | 0.150 | 0.160 | 2080 | 2056 |
| location | 6.584 | 6.750 | 2620 | 2676 |
| option_result | 0.264 | 0.463 | 2104 | 2176 |
| relation_function | 0.395 | 0.453 | 2172 | 2220 |
| certified_lookup | 15.340 | 15.624 | 4468 | 3076 |
| logic | 6.889 | 8.713 | 3004 | 3032 |

Repeated signature imports paid for a kernel graph export even for a
single polymorphic constant. A declaration now caches up to 32 raw leaves
and instantiates their levels at each use. The bounded node cache starts
at 128 nodes, with direct keys for common spines and full equality on hits.
Large terms also reuse common variable nodes during export. Applying that
last change to small declarations slowed the synthetic run. The final
100k speedup was 3.77× with 29.5% less RSS. The peak for certified_lookup
fell 10.1% from DV but remains above elab-v2. The small timing gaps on
location and certified_lookup can vary between runs.

## Historical core parity release measurements

The release comparison uses seven rounds pinned to CPU 2 on an AMD EPYC
9V74 with Rust 1.100.1. Engine order alternates each round. Each Wave 1
process checks its file 11 times. Rollback measures 11 rejections against
an already checked prefix. The table reports medians across processes.

Elapsed times are milliseconds except for rollback, which uses nanoseconds.
RSS is peak process memory in KiB. Speedup divides elab-v2 time by arena time.

| Workload | Arena | elab-v2 | Speedup | Arena RSS | elab-v2 RSS |
|---|---:|---:|---:|---:|---:|
| 10k | 51.949 | 188.402 | 3.63× | 33116 | 45860 |
| Rollback 10k | 921 | 4186 | 4.55× | — | — |
| 100k | 572.843 | 2052.127 | 3.58× | 308780 | 438164 |
| Rollback 100k | 932 | 4296 | 4.61× | — | — |
| pair | 1.160 | 1.815 | 1.56× | 2344 | 2452 |
| erased | 0.152 | 0.162 | 1.07× | 1996 | 2144 |
| location | 6.907 | 6.801 | 0.98× | 2600 | 2720 |
| option_result | 0.254 | 0.457 | 1.80× | 2028 | 2204 |
| relation_function | 0.467 | 0.448 | 0.96× | 2092 | 2252 |
| certified_lookup | 17.277 | 15.504 | 0.90× | 4972 | 3080 |
| logic | 7.339 | 8.741 | 1.19× | 3104 | 3016 |

All seven files checked in both engines. The 10k and 100k runs matched
every reference declaration. At 100k the arena used 29.5% less peak RSS.

Repeated substitutions in `certified_lookup` rebuilt large application
spines. Once a declaration reaches 512 nodes, a bounded 64 KiB cache
stores candidate IDs. Checking the current node at an ID handles both
hash collisions and rollback. Peak RSS fell 33.8% from the historical
7,508 KiB to 4,972 KiB. It still exceeds the reference engine's peak.
A useful next measurement is the cost of repeated polymorphic signature
imports in `step_sound` and `lookup_sound`.

## Historical Wave 1 release measurements

Seven interleaved rounds on an AMD EPYC 9V74 pinned to CPU 2, Rust
1.100.1. Each Wave 1 process used 11 iterations. Columns report medians
across processes. RSS is peak KiB. Both engines checked all seven files.

| File | Arena ms | Decls/s | RSS | elab-v2 ms | Decls/s | RSS |
|---|---:|---:|---:|---:|---:|---:|
| pair | 0.927 | 3237 | 2548 | 1.840 | 1631 | 2368 |
| erased | 0.118 | 16961 | 1936 | 0.163 | 12251 | 2068 |
| location | 6.408 | 1405 | 2616 | 6.789 | 1326 | 2656 |
| option_result | 0.156 | 32050 | 1940 | 0.454 | 11012 | 2116 |
| relation_function | 0.354 | 8463 | 2060 | 0.455 | 6591 | 2152 |
| certified_lookup | 16.708 | 718 | 7508 | 16.071 | 747 | 3004 |
| logic | 5.409 | 12017 | 3268 | 8.831 | 7360 | 2960 |

At 100k the arena took 502.861 ms and 308,704 KiB versus 2,147.709 ms
and 438,100 KiB for elab-v2. Verification matched all declarations at
10k and 100k. The synthetic speedup does not generalize to every file.
In particular, certified_lookup used 2.5 times the memory of elab-v2.
The core parity measurements above supersede these figures.

| Workload | Base ea7e1003d | Arena | elab-v2 |
|---|---:|---:|---:|
| Single 10k ms | 54.433 | 49.461 | 186.670 |
| Single 100k ms | 551.861 | 502.861 | 2147.709 |
| Rollback 10k ns | 821 | 802 | 4286 |
| Rollback 100k ns | 812 | 812 | 4336 |
| Nested 5k ms | 39.057 | 38.337 | 59.762 |
| Match 5k ms | 55.273 | 57.772 | 107.459 |
| Mutual 5k ms | 79.832 | 82.388 | 68.552 |
| Observe 5k ms | 25.460 | 25.545 | 31.926 |
| Coind 5k ms | 42.672 | 43.153 | 52.105 |

## Stage 4 release measurements

Seven interleaved rounds of fresh release processes on one AMD EPYC 9V74
host, pinned to CPU 2 with Rust 1.100.1. Master is `6b6f712c0`. The
elab-v2 engine is from the same revision. Values are independent medians.
`single verify` matched every declaration at both sizes. Wall time includes
module creation, elaboration, checking and collection. Peak RSS uses
Linux VmHWM with source and AST live. Failed declaration time is the
median of 11 rejected extensions per process after prefix construction.
It includes elaboration and rejection. The arena rollback cost is
independent of prefix size for this fixed rejected declaration.

| Decls | Build | Wall ms | Decls/s | Peak KiB | Failed decl ns |
|---:|---|---:|---:|---:|---:|
| 10,000 | Master | 93.856 | 106,546 | 33,320 | 1,132 |
| 10,000 | Stage 4 | 102.527 | 97,535 | 33,348 | 1,132 |
| 10,000 | elab-v2 | 201.550 | 49,615 | 45,608 | 4,266 |
| 100,000 | Master | 1,264.374 | 79,091 | 301,368 | 1,122 |
| 100,000 | Stage 4 | 1,270.309 | 78,721 | 300,960 | 1,112 |
| 100,000 | elab-v2 | 2,304.370 | 43,396 | 436,500 | 4,376 |

Feature workloads use 5,000 declarations each. Cells show ms and decls/s.
Master rejected the dependent match and projection cast in smoke tests.

| Workload | Master | Stage 4 | elab-v2 |
|---|---:|---:|---:|
| Nested match | 32.337 / 154,622 | 36.965 / 135,264 | 69.371 / 72,076 |
| Nested dependent match | unsupported | 58.677 / 85,213 | 120.629 / 41,449 |
| Mutual IndBlock | 176.909 / 28,263 | 187.301 / 26,695 | 85.771 / 58,295 |
| Stream projections | 20.496 / 243,949 | 22.595 / 221,284 | 37.217 / 134,349 |
| Stream projection conversion | unsupported | 42.631 / 117,286 | 56.667 / 88,235 |

A mutual block counts as one accepted declaration. The two stream
workloads alternate corecursor definitions with readers or dependent
casts. Feature setup and parsing are outside the timer. Stage 4 took
0.47% longer than master at 100k and 9.24% longer at 10k. Mutual blocks
were the slowest feature relative to elab-v2.

## Stage 3 release measurements

Seven interleaved fresh processes per build, size and timing mode on the
same Linux host, pinned to CPU 2. The baseline was built at `e9fb11acd`.
Release `single verify` matched all declarations at both sizes. Values
are independent medians. Rollback measures a failed extension, including
elaboration and kernel rejection, using the median of 11 attempts per
process. It excludes setup of the committed prefix.

| Decls | Build | Wall ms | Peak KiB | Retained KiB | Rollback ns |
|---:|---|---:|---:|---:|---:|
| 10,000 | Master | 121.582 | 33,952 | 33,452 | 1,222 |
| 10,000 | Stage 3 | 115.092 | 33,308 | 33,308 | 1,131 |
| 100,000 | Master | 1,677.562 | 301,412 | 301,412 | 1,202 |
| 100,000 | Stage 3 | 1,679.489 | 300,920 | 300,920 | 1,122 |

At 100k the wall medians differed by 0.11%. Individual runs ranged from
1.50 to 2.32 seconds on master and 1.40 to 1.76 seconds on Stage 3.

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
