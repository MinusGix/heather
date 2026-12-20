# Checking a file graph

```sh
heather-k1 check [--root <dir>] <entry.hthr> [--wire-out <out.k1>]
```

The entry is a filesystem path relative to the working directory or absolute.
The import root defaults to its containing directory. With `--root lib`,
`import std::core::bool;` selects `lib/std/core/bool.hthr`. Use `self::foo`
for a sibling or `super::foo` for a file one directory up. Imports must
stay under the root after symlink resolution.

Discovery visits reachable files in source-order depth-first postorder.
The CLI extends one elab-v2-arena module per project. A shared dependency is
checked once and appears once in the output wire stream. All earlier
declarations are visible, including those of earlier siblings. Declare
`namespace Foo { ... }` to use `Foo::name`. Paths do not introduce namespaces.

A qualified header such as `fn A::B::f` opens the same scope for its
signature and body as two nested namespaces. Both spellings publish the same
slots, including any generated constructors and projections.

## Imported tactics

Use `register tactic A::step;` for a checked equality lemma or a closed
`Tac<Expr>` or `Tac<Bool>` program. An importer can call `by step(...)`.
The standard four-argument `bool_taut` entry is recognized by its signature.
`by bool_taut()` uses local Boolean variables as atoms. Explicit arguments
select the atoms to reify.

`register GrindRule A::step;` adds a constant-headed equality to the default
rewrite group. Use `register grind_arith A::step;` to select a named group.
`by grind(arith)` uses that group and `by grind()` uses all groups.
Ordinary `register grind` entries retain their table and eligible equalities
also participate in rewriting. The left-hand constant supplies the trigger.
The sidecar stores the target slot and typed metadata. Each importer uses
its own relocated registry view and records the tables it reads.

## Incremental builds

For flat functions, theorems, axioms, inductives (including mutual blocks),
structs and coinductive records, call
`heather_k1_modules::build_file(cache, entry, root)`. It uses the same
discovery and resolves relative names before the K1DB batch build.
`Build::checked` lists segment misses. The builder replays dependency
signatures and transparent definitions into each missing module's context.
Opaque proof changes with unchanged interfaces leave consumer segments valid.
The `K1DB/modules9/elab3` cache key covers the linked slot order and spacing that affects
generic arguments or bind arrows. Nominal interfaces include
the declaration tokens without trivia, the canonical K1 block and generated
signatures. Each constant has a slot. Families precede constructors and
`Family::rec` slots. Coinductive families precede `Family::field` slots and
`Family::corec`. The first family owns the block returned by `Segment::body`.
Both segment verifiers check whole blocks and skip imported opaque proofs.

Row zero records where tactics installed helper blocks and the kind of each
helper. Each declaration's flags record which local blocks have been installed
so far. This lets warm loads detect a missing block even if its layout was
also removed, without decoding opaque proofs. The current format expects 59 omega
slots, seven Acc support slots and 12 NatOrder slots. The Acc family,
constructor and recursor share a nominal block. Each measured function owns
its step, definition and opaque equation. The reserved module `#tactics`
gives siblings stable names such as `#omega/0` and `#order/0` for linking.
On a miss, the builder replays imported arithmetic tactics to restore the
elaborator state. It stages sibling prefixes so structural addition, NatOrder
and omega retain their original meanings. Both verifiers share one copy of
each block and check duplicate rows against it.

Nonempty registry deltas live in digest-named `.k1r` files published before
the segment. Old deltas remain available to readers of previous slot layouts.
Clear the cache when no builds or readers are active to reclaim them.

Use a trusted local cache. The CLI checks from source on each invocation
and supports the full elab-v2-arena declaration set.

Run `cargo run --release -p heather-k1-modules --example multi_file` on Linux.
Each diamond has a base, N−2 independent arms and one entry, with two
declarations per file. Each fresh process measures discovery and segment
build followed by full K1 replay. Throughput uses all replayed declarations
and total time. Peak RSS comes from VmHWM. Cold starts with an empty segment
cache, warm retains it, and edit changes only the base theorem proof.

Set `K1_NOMINAL=1` on the same release command to add a parameterized list
and stream to every arm and use full arena replay. In this mode throughput
counts published constant slots, including generated ones.
