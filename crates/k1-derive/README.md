# Typed K1 derivations

Both builders take `(&heather_k1::Env, ind_id: u32)` and return
`Result<heather_k1::Decl, Error>`. Pass the **family** ID from a checked block.
They build binders and applications in a fresh `k1_arena::Arena`, export the
type and body, and call `Env::check_decl` without modifying the prefix.
Publish the result with `Env::add` and retain it with its source prefix for replay.
No parser, name lookup or extra globals are required.

## Signatures

```text
Dec P   = (R : Sort 0) → (P → R) → ((P → Empty 0) → R) → R
DecEq T = (x y : T) → Dec (Id T x y)

derive_decidable_eq  : (A : Sort u) → DecEq A → DecEq (T A)
derive_ext           : (A : Sort u) → (a b : S A) →
                       Id F₁ (π₁ a) (π₁ b) → … → Id (S A) a b
```

Repeat the parameter prefix in order for multiple type parameters. Omit it
for closed types. The transparent comparison uses a continuation encoding
of a decision with small result type. Supply a result type and handlers
for equality and refutation. There is no dependency on a particular Bool.
The outer recursor supplies recursive comparisons. Equal constructors use
identity elimination (`J`) to combine field paths. A negative result projects
a hypothetical path to the disputed field or transports unit into an empty
constructor fiber. The opaque extensionality proof uses both case splits and
the same path composition. Projections are recursor terms in field order.

| Target or field | Decision | Extensionality |
|---|---|---|
| Single non-indexed family, zero or more constructors | Yes, including empty enums | Exactly one constructor |
| Direct uniform recursion (nominal Nat, List, trees) | Yes | No |
| Bare type parameter (Option, records) | Caller supplies its decision | Yes |
| Primitive Nat or earlier closed monomorphic nominal family | Inlined recursively | Yes |
| Other closed non-function types | Unsupported | Yes |
| Dependent fields, applied open types, functions, higher-order recursion, mutual blocks, indices or coinduction | Rejected | Rejected |

K1 rejects negative occurrences before a family ID exists. Builders limit
inputs to eight type parameters, sixteen fields per constructor, four levels
of nested nominal fields and a cumulative budget of 4096 (one plus squared
constructor count per expanded family). Arena emission and kernel resource
limits can also return errors. All proof terms use ordinary K1 rules.

For K1DB use `target_type_hash(&block)` with a derivation kind and builder
version. The hash covers normalized K1 v1 input including field order and
universe levels. Compare the full block and dependency identities on a hit.
Globals in emitted declarations are absolute, so preserve the target ID and
prefix or relocate them before rechecking. This crate owns no database state.

## Source and module cache

```text
inductive Color { Red, Blue }
generate decidable_eq(Color);
theorem choose(x: Color, y: Color): Nat =
    Color::decidable_eq(x, y, Nat, |p: x == y| 1, |q: (x == y) -> Empty| 0);

struct Point { x: Nat, y: Nat }
generate ext(Point);
theorem same(a: Point, b: Point, p: a.x == b.x, q: a.y == b.y): a == b =
    Point::ext(a, b, p, q);
```

The elaborator recognizes the parser's generator markers, resolves the family,
and passes its checked prefix to the typed builder. It keeps accepted arena
roots until the next request and extends a reference environment incrementally.
The arena checks the imported term before publishing its name and registry row.
Closed field aliases reducing to Nat or a supported nominal family also work.
Unknown generators, malformed requests, unsupported targets and duplicate names
return errors without publishing a declaration.

K1DB stores the transparent definition or opaque proof in the module's
`.k1s`. The `.k1r` entry uses table `derive::decidable_eq` or `derive::ext`,
the target name as head, the output slot and the little-endian
`target_type_hash` padded on the right with zeros to 32 bytes. Opening a
segment checks this row against the actual local or relocated imported block.
The module key includes the builder version and imported target hashes.
Normal source and dependency checks remain in effect. The cache operates at
module granularity, so unrelated edits can still trigger a rebuild. A change
in import numbering forces recompilation of modules with derivations.

## Release benchmark

```sh
cargo test --release -p heather-elab-v2-arena --test bench -- --ignored --nocapture
```

The ignored integration test lives in the elaborator crate so it can use both
frontends without adding a dependency to the builder. Each batch alternates
two-Nat-field structs with extensionality and two-constructor enums with
decidable equality. Each target gets one derived declaration. The benchmark
checks that all paths produce equal target blocks, result types and transparency
flags. It replays every encoded batch in a fresh reference kernel.

* **Direct** builds blocks and declarations through the typed API, including
  builder checks and publication with `Env::add`.
* **Generate** parses targets and directives with syntax-v2 and runs the full
  elab-v2-arena integration, including prefix replay and arena checking.
* **Source** parses the same targets with explicit case splits and J proofs,
  then elaborates and checks them through elab-v2-arena.

Input strings are prepared before timing. Build includes checking, export
where needed and wire encoding. Replay times `heather_k1::wire::replay`.
Throughput counts derived declarations per total second. Each row shows
the sample with median total time, with columns rounded independently.

Linux x86-64, AMD EPYC 9V74 80-Core Processor, four-CPU cgroup quota,
rustc 1.100.1 (20ddd0171 2026-11-25), release profile, one benchmark thread.
One warmup and five measured samples per path and size, rotating execution
order. Whole-process peak RSS was 68,200 KiB across all runs.

| Targets | Path | Build ms | Replay ms | Total ms | Decls/s | Wire bytes |
|---:|---|---:|---:|---:|---:|---:|
| 100 | Direct | 25.731 | 8.047 | 33.777 | 2960.6 | 115062 |
| 100 | Generate | 40.795 | 9.008 | 49.803 | 2007.9 | 115112 |
| 100 | Source | 20.622 | 7.823 | 28.446 | 3515.4 | 142719 |
| 1000 | Direct | 285.955 | 94.228 | 380.183 | 2630.3 | 1150512 |
| 1000 | Generate | 448.773 | 103.208 | 551.981 | 1811.7 | 1151012 |
| 1000 | Source | 232.695 | 87.141 | 319.835 | 3126.6 | 1426904 |

Explicit source was fastest at both sizes. Typed output was about 19% smaller
on the wire. These results measure fresh builds and exclude K1DB cache hits.
