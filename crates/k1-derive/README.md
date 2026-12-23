# Typed K1 derivations

The reference builders take `(&heather_k1::Env, ind_id: u32)` and return
`Result<heather_k1::Decl, Error>`. Pass the **family** ID from a checked block.
They build binders and applications in a fresh `k1_arena::Arena`, export the
type and body, and call `Env::check_decl` without modifying the prefix.
Publish the result with `Env::add` and retain it with its source prefix for replay.
No parser, name lookup or extra globals are required.

For a checked arena prefix, call `derive_decidable_eq_arena` or
`derive_ext_arena` with a mutable arena, an `ArenaTarget` and a fuel limit.
Pass the family ID and the corresponding original K1 block from that prefix.
The arena exposes the signature but keeps constructor metadata private.
Use `prefix: None` for primitive Nat, bare parameters and direct recursion.
For closed fields requiring reduction or inference, supply `Some(&env)`
covering the globals before the block. Without it those fields return
`UnsupportedField`.

The arena builders **publish** the declaration and return its slot and
arena roots. They lower directly into the destination, share nodes within
each root even when global interning is off, and check once with
`Arena::add_checked`. Emission or check failure rewinds the unpublished
inputs. The builder takes its own checkpoint, superseding any caller mark.
Export roots only when a reference declaration is needed for wire encoding.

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
the same path composition. For η records, the generator applies
each branch to primitive projections in field order. Ordinary inductives
continue to use recursors.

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
version. The hash covers normalized K1 v2 input including field order and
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

The elaborator indexes accepted blocks by their first slot and exports the
requested block for its payload hash and constructor metadata. It publishes
the name and registry row after the arena check succeeds. It retains accepted
roots so that closed field aliases and earlier nominal fields can request
a reference prefix lazily. That fallback replays through the declaration
before the target, reusing any prefix already replayed.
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
scripts/test --release -p heather-elab-v2-arena --test bench -- --ignored --nocapture
```

The ignored integration test lives in the elaborator crate so it can use both
frontends without adding a dependency to the builder. Each batch alternates
two-Nat-field structs with extensionality and two-constructor enums with
decidable equality. Each target gets one derived declaration. The benchmark
checks that all paths produce equal target blocks, result types and transparency
flags. It replays every encoded batch in a fresh reference kernel.

* **Direct** originally checked the derived declaration with both
  `Env::check_decl` and `Env::add`. The arena run imports the block fields,
  checks the block with `add_ind`, publishes the derivation in the same
  arena and exports its roots.
* **Generate** parses targets and directives with syntax-v2 and runs the full
  elab-v2-arena integration. The original path replayed the prefix, checked
  the proof in the reference kernel and imported it for arena checking.
  The benchmark targets now use the arena directly.
* **Source** parses the same targets with explicit case splits and J proofs,
  then elaborates and checks them through elab-v2-arena.

Input strings are prepared before timing. Build includes checking, export
where needed and wire encoding. Replay times `heather_k1::wire::replay`.
Throughput counts derived declarations per total second. Each row shows
the sample with median total time, with columns rounded independently.

### Same-machine comparison

Linux x86-64, Intel Xeon Platinum 8573C, four-CPU cgroup quota,
rustc 1.100.1 (20ddd0171 2026-11-25), release profile, one benchmark thread.
Each run used one warmup and five measured samples per path and size,
rotating execution order. Peak RSS is Linux VmHWM for the entire test
process across both sizes and all three paths. Compilation is outside the
timings. These are fresh builds without K1DB cache hits.

#### Before at `0128158e9`

Peak RSS was 83,588 KiB.

| Targets | Path | Build ms | Replay ms | Total ms | Decls/s | Wire bytes |
|---:|---|---:|---:|---:|---:|---:|
| 100 | Direct | 42.995 | 12.431 | 55.426 | 1804.2 | 115062 |
| 100 | Generate | 61.818 | 13.042 | 74.860 | 1335.8 | 115112 |
| 100 | Source | 25.587 | 10.487 | 36.074 | 2772.1 | 142719 |
| 1000 | Direct | 394.914 | 154.773 | 549.687 | 1819.2 | 1150512 |
| 1000 | Generate | 666.457 | 156.330 | 822.787 | 1215.4 | 1151012 |
| 1000 | Source | 291.034 | 145.377 | 436.411 | 2291.4 | 1426904 |

#### After arena checking

Peak RSS was 79,584 KiB.

| Targets | Path | Build ms | Replay ms | Total ms | Decls/s | Wire bytes |
|---:|---|---:|---:|---:|---:|---:|
| 100 | Direct | 22.789 | 15.633 | 38.422 | 2602.7 | 115062 |
| 100 | Generate | 19.313 | 14.411 | 33.724 | 2965.3 | 115112 |
| 100 | Source | 25.043 | 17.565 | 42.608 | 2347.0 | 142719 |
| 1000 | Direct | 225.710 | 165.445 | 391.156 | 2556.5 | 1150512 |
| 1000 | Generate | 231.657 | 146.780 | 378.437 | 2642.5 | 1151012 |
| 1000 | Source | 324.982 | 146.724 | 471.706 | 2120.0 | 1426904 |

At 1,000 targets total time fell 28.8% for direct and 54.0% for generate.
In the after run they took 17.1% and 19.8% less time than explicit source,
respectively. Direct wire output stayed 19.37% smaller than source.
The unchanged source timings also varied between runs, so small differences
between direct and generate should be interpreted cautiously.

### Historical GO baseline at `2efda3049`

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
