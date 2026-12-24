# Semantic module images

> **History.** This describes the toolchain before 19 December 2026 (tag `legacy-final-2026-12`).
> Checked modules are kept as [`crates/k1-modules/README.md`](../../crates/k1-modules/README.md) says.

Status: accepted design, Stage 3 in-memory boundary implemented; persistent
format and loader integration remain Stage 4. Owner:
`issues/semantic-module-images.md`.

## 1. Problem and target

Heather's declaration cache remembers that a finished kernel declaration was
accepted. A hit still parses the source, resolves every name, elaborates every
surface declaration, runs the elaborator's conversion and weak-head oracles,
reconstructs generated definitions and every frontend registry, walks and
hashes the resulting kernel syntax, and only then skips the final kernel gate.

That was the right first cache when the final gate dominated whole-file time.
It is no longer sufficient. The standard arithmetic closure used by Omega has
573 declarations and takes about 173 seconds both with 570 fresh kernel checks
and with 573 cache hits. Five Omega acceptance binaries now account for more
than half of the full suite's reported target CPU time, mostly by rebuilding
the same semantic prefix.

The target is an incremental compilation boundary:

1. an unchanged imported module is installed from its already-elaborated
   semantic image without parsing or surface elaboration;
2. a changed suffix elaborates against exactly the world the ordinary source
   path would have produced;
3. the first persistent implementation does not trust the image for theorem
   soundness; imported kernel bindings are rechecked before metadata is made
   visible;
4. theorem proof changes do not invalidate consumers when their statements
   are unchanged; and
5. the same representation supports CLI checks, a resident daemon, tests,
   parallel module scheduling, and eventually Heather's compiler.

This design does not claim to make a newly changed theorem cheap. It removes
unchanged dependency work. Kernel and elaborator optimization for the changed
root remain independent, measured work.

## 2. The semantic world

An `Elaborator` mixes two different lifetimes today.

Committed program state:

- kernel context `psi` and its delta-unfolding view `delta_psi`;
- module scopes, globals, surface signatures, and name indexes;
- nominal types, constructors, tags, and generated definitions;
- classes, instances, designations, and derived dictionaries;
- representations, implementations, obligations, and access paths;
- assumption provenance; and
- checked meta-program definitions and slot registrations.

Transient session state:

- the current declaration attempt and instance scope;
- generated-source and implementation-provenance modes;
- pending derived instances;
- warnings and Omega success/failure reports;
- pushed meta binders and resolution depth;
- conversion memos and metrics;
- lint profile, fuel, and the installed kernel gate.

A semantic image contains the first list and none of the second. This is the
same boundary already used by `SessionCheckpoint` for transactional rollback;
the first stage makes it an explicit, testable value instead of keeping it an
implementation detail of the failure path.

Configuration is supplied by the session which forks or installs an image.
Diagnostics belong only to work performed by that session. A cache oracle is
never inherited implicitly: installing one is an explicit trust decision by
the caller.

## 3. Two image forms

### 3.1 In-memory semantic prefix

`SemanticImage` is an opaque, clonable snapshot of all committed state. A new
elaborator fork starts with fresh transient state and an isolated copy-on-write
semantic suffix.

This stage establishes completeness and isolation. It is immediately useful
to resident processes and speculative sessions, but it does not cross a
process boundary and therefore does not by itself solve repeated Cargo test
binaries or fresh CLI invocations.

### 3.2 Persistent module delta

A disk image stores the semantic delta contributed by one module, not a dump
of the whole `Elaborator`. Its logical payload is:

- kernel bindings appended by the module, in commit order;
- module scope and name/index additions;
- additions to every nominal, trait, representation, provenance, generated-
  definition, and meta-program registry; and
- enough checked surface schema to support the features which deliberately
  re-lower a declaration at an instantiation site.

Scratch fields have no encoding because they are not semantic facts. Module
deltas compose in loader dependency order to produce the same accumulated
world as the source path.

The first format may require the exact ordered dependency-interface vector.
That makes absolute global positions stable and avoids a premature relocation
format. A later format may encode global references by interface hash and
relink them into the current telescope; the existing Merkle identity already
defines the position-independent name for that work.

## 4. Identity and invalidation

An image header contains:

- an image-format version;
- the *producing build*: an elaborator-semantics fingerprint covering the
  image schema and frontend code which constructs its metadata, and the
  existing kernel-semantics fingerprint, hashed together
  (`SemanticsIdentity`);
- the exact source digest;
- the ordered dependency interface hashes;
- the module's resulting interface hash; and
- every checking option that can change elaborated output or acceptance.

The source digest selects a reusable elaboration result. The resulting
interface hash controls downstream invalidation. These are deliberately
different identities: editing a theorem proof changes its source/image but,
because theorem bodies are opaque downstream, does not change the theorem's
interface or invalidate consumers.

The producing build is a third identity, and since 2026-09-04 it is **not
part of the content-addressed key** (`ModuleCacheKey` names *what* was
elaborated; the header names *who* did). A reader chooses an
`ImageFreshness`:

- `Exact` (default, and every final verification): an image another build
  wrote is an ordinary miss, rebuilt and overwritten. A warm run under this
  policy proves the current frontend still produces this world.
- `AcceptStale` (`heather check --accept-stale-images`; `scripts/test
  --fast` through `HEATHER_SEMANTIC_IMAGES=accept-stale`): images from any
  build this reader can decode are replayed, kernel-rechecked exactly as
  fresh ones are, and reported per module. Sound by construction — the
  reader's kernel re-judges every binding — but the current frontend is not
  exercised on the unchanged module, which is precisely the coverage the
  exact lane restores. The reader recomputes the interface projection
  rather than trusting the writer's, so downstream keys chain from one
  build's projection.

Before this split every edit to the compiler's Rust sources made every
image cold; the fingerprint hashes source text, so a comment counted.

Definitions include their bodies in their interfaces because conversion may
delta-unfold them. Inductive and registry-producing declarations include the
semantic declarations and generated definitions that consumers observe.

No identity is based on an allocation address. Pointer identity may accelerate
one in-process operation but never changes image bytes or cache identity.

## 5. Trust boundary

The initial persistent loader treats disk bytes as untrusted acceleration
data.

1. Decode with bounds and reject malformed or unsupported images.
2. Match all header identities before using the payload.
3. Starting from the already-accepted dependency world, recheck every stored
   kernel binding in order at its declared layer — or, for a stored
   definition, let the installed declaration gate vouch for it: the binding
   is the one the source gate asked about over the same Ψ, so a
   content-addressed verdict store answers the replay's question as it
   answers the source path's (`docs/kernel/parallel-kernel-gate-design.md` §5.3,
   2026-09-17). Without a gate, or on a miss, the kernel runs.
4. Keep frontend metadata quarantined until every binding succeeds.
5. Atomically commit the validated delta.

Frontend metadata can influence which term later elaboration constructs, but
that term still faces the ordinary kernel gate. Corrupt metadata can cause a
diagnostic, rejection, or tool failure; it cannot establish a false theorem.
Structural cross-checks between metadata and kernel bindings remain desirable
for robustness and determinism, not as the root theorem-soundness argument.

This deliberately leaves performance on the table if imported kernel checks
become expensive again. The existing trust ladder remains available:

- recheck from the stored term;
- replay recorded kernel search decisions;
- trust a content-addressed local verdict (`heather check --cache` does,
  for stored definitions as for source declarations); and
- run a fresh or replay-verified final build.

The safe recheck rung lands first. Omega's equal cold/warm measurements say it
can still remove the dominant cost.

## 6. In-memory representation

The eventual committed world is immutable and shared. An elaboration session
has an immutable base plus a small mutable overlay for the module or
transaction it is building. Successful module completion freezes the overlay;
failure drops it.

A simple parent-linked map for every lookup risks making resolution linear in
import depth. Acceptable implementation shapes are immutable base tables plus
one current overlay, or lazily flattened indexes cached by world identity.
Persistent data structures are justified only if measurement shows that the
base-plus-overlay shape is insufficient.

`GlobalCtx` already shares its binding vector, but copy-on-write appends copy
the vector when a fork first commits. The registry tables are less persistent:
several derived `Clone`s copy maps, strings, vectors, provenance paths, and
stored surface AST. Stage 2 moves these behind the same explicit committed-
world boundary rather than relying on the accidental cost of `derive(Clone)`.

The first Stage 2 slice uses two-level copy-on-write. A `SemanticImage` and
all of its forks share one `CommittedWorld`; detaching that small world copies
only handles, because each durable registry is independently shared. The first
write to a particular registry then detaches just that registry. Temporary
stored-syntax resolution scopes live on the elaboration session, not in the
shared `Names` registry.

This is an ownership implementation of the base/overlay boundary. Stage 2b's
first conversion makes `Names` a sequence of immutable module-sized layers
plus one mutable current-module delta. Image capture seals that delta by
sharing it and starts restored suffixes empty; name resolution streams across
the layers without constructing a flattened candidate table. Re-entering one
module keeps one layer, so lookup depth follows the module closure rather than
REPL/source-chunk count.

Ψ now uses persistent, bounded chunks. Full 64-binding chunks are sealed and
shared; a snapshot shares its at-most-63-binding tail, so a subsequent append
copies at most that bounded tail. Absolute lookup remains O(1) by quotient and
remainder into fixed-width chunks. This also bounds the
cost of the ordinary `psi`/`delta_psi` sharing after each declaration—the flat
vector could recopy a growing suffix repeatedly, not merely once at image
restore. Exact/debug rendering deliberately exposes only the logical binding
sequence, never chunk boundaries, because that rendering participates in
elaboration and cache identity.

The remaining registries still detach as whole tables on first mutation.
Later Stage 2b slices apply the measured layering shape where table size
warrants it; measurements must continue to distinguish O(1) image/fork
creation, lookup depth, and first-write detachment.

## 7. Loader and compiler architecture

The CLI loader resolves the module DAG and, for each node:

1. computes source and ordered dependency identities;
2. loads and validates a matching image when present;
3. otherwise elaborates source normally and freezes the successful delta;
4. publishes the resulting interface hash; and
5. continues with dependents.

Independent ready nodes may later compile in parallel against immutable
dependency worlds. Within-module parallel declaration checking is separate and
requires an explicit dependency/name prepass; it is not part of this design's
first implementation.

A resident daemon retains accepted semantic worlds in memory. Editor, agent,
and command sessions become isolated suffixes over a pinned prefix image. A
kernel or elaborator fingerprint change restarts the resident world rather
than attempting live migration.

## 8. Meta execution and compilation

Module images remove repeated meta-program elaboration, but a newly invoked
meta program may still execute through the general evaluator. Checked
elaboration-time programs may eventually compile to bytecode or native code:
their output is an ordinary generated kernel term and is checked normally, so
the accelerator need not join the theorem-soundness core.

This distinction is important for Heather-in-Heather. The kernel evaluator
used for conversion stays conservative and trusted. Generators, analyzers,
Omega reconstruction, and compiler passes may be aggressively accelerated
above it because their products remain proof-carrying.

## 9. Staging

### Stage 1 — explicit committed image

- Promote the transaction checkpoint's complete committed state into opaque
  `SemanticImage`.
- Fork an elaborator with fresh transient state and caller-controlled policy.
- Prove isolated suffixes and exact downstream equivalence against a fresh
  source closure.

This stage defines the boundary. It does not claim a cross-process speedup.

### Stage 2 — immutable base and module overlay

- Move committed state behind an explicitly shared world.
- Accumulate new module facts in an overlay and freeze atomically.
- Measure snapshot, first suffix commit, and lookup costs as the world grows.

Stage 2a is complete: explicit shared world, independently shared registries,
session-local resolution scopes, atomic pointer rollback, and behavioral plus
ownership tests. Stage 2b has converted the name registry to shared
module-sized deltas, converted Ψ to bounded persistent chunks, and added
image-fork/first-declaration benchmark cases. Provenance is now sealed into
shared image layers as well. Nominal type and generated-definition indexes
likewise use correlated immutable layers. The other registries remain to be
evaluated and converted selectively.

### Stage 3 — module deltas and safe reload

- Extract the exact delta for one successful module.
- Install it into an identical dependency world in memory.
- Recheck stored kernel bindings before committing metadata.
- Differentially compare source-built and image-built worlds and downstream
  elaboration.

Stage 3 records logical commit operations while a module elaborates; it does
not diff private hash tables after the fact and does not expose their runtime
layering as an artifact schema. The ordered Ψ extension is captured directly,
while registry events retain the same correlated payloads consumed by their
existing infallible commit points. A successful module freezes the journal;
failure discards it with the ordinary session transaction.

Replay has two phases. First, kernel bindings are checked sequentially against
an already-accepted dependency prefix, with frontend metadata quarantined.
Only after every binding passes are the logical registry events installed into
a private committed-world candidate and published atomically. The kernel API
therefore includes an explicit global-context-extension judgment whose
presupposition is a well-formed prefix; rechecking that prefix would defeat the
module boundary.

The remaining whole-table trait, representation, and meta-program COW is not a
Stage 3 prerequisite. Initial replay may pay it. End-to-end module-loading and
trait-resolution measurements decide whether those registries are layered or
indexed later; their current storage must not leak into `ModuleDelta`.

The in-memory slice is implemented. `elab_module_delta` wraps a complete
module in one committed-state transaction and journals ordinary globals,
generated definitions and all of their inverse/guard indexes, nominal types
and names, trait entries, derived dictionaries, representation/implementation
entries and obligations, designed access paths, provenance, and meta-program
definitions/slot claims. Nested generated transactions mark and truncate that
same journal on failure.

Stage 3 is hardened around one semantic-commit seam. Source elaboration and
replay call the same commit operations; those operations both update the live
registry and, only while extracting a delta, append the corresponding logical
event. Event payload construction is lazy, so ordinary source elaboration and
replay do not clone registry values merely because journaling exists. An
ordinary test scans the elaborator source tree for direct calls to the durable
registry mutation primitives outside this seam. This is a maintenance tripwire,
not a type-system proof: adding a new registry or a new mutation primitive must
also extend the event schema, replay match, and tripwire list.

The hardening differential tests assert downstream behavior rather than only
comparing the stored Ψ suffix. They force a canonical derived dictionary, a
meta-program slot, and a representation implementation with designed access
paths and obligation rows, then compare source-built and replay-built kernel
contexts exactly after a consumer module. This found a real omitted-state bug:
the generated-definition forward/reverse binding map was journaled, but its
type-code guard, recursive `Wf` slot pair, and family-level indexes were not.
Replay therefore produced convertible but much larger unfolded annotations.
Those correlated indexes are now explicit events through the same commit seam.

Stage 4a now gives that logical delta a process-independent wire form. The
codec is manual and exhaustive over kernel levels, contexts, substitutions,
types, terms (including all code-recursion branches), the semantically live
surface AST, and every journal event payload. This is deliberate schema code,
not a derived general-purpose deserializer: a new enum constructor makes the
codec fail to compile until its stable tag and fields are chosen.

The decoder is total under caller-selectable byte, node, sequence, string and
nesting budgets. It rejects truncation, trailing bytes, unknown tags, invalid
booleans/UTF-8, impossible parallel tables, dangling absolute Ψ positions and
duplicate correlated registry entries before a delta can reach replay. Replay
also preflights each operation against the accepted dependency world's live
registries, so hostile bytes cannot turn an infallible commit assertion into a
panic. The decoded delta remains inert; the existing ordered kernel-extension
judgment and candidate-world swap are still the only publication path.

Kernel terms and types are written as a DAG, not a tree
(`module_image::Share`). The elaborator's terms share subterms freely, one
`Arc` under many parents, and a tree encoding wrote and decoded each shared
subterm once per path to it: on 2026-10-27 the tactic modules' images were
about 110 MB, `native_build`'s 133 MB, and replaying the tactic family cost
every library-gate child about 30 CPU-s and 2.4 GB before it reached its
own modules (`issues/library-gate-native-cold-rail.md`). A term or type is
now written once; a later occurrence of an equal one is a `SHARED` byte and
the index the reader gave the first (indices count decoded nodes in the
order they end, terms and types apart), and the reader hands back the same
`Arc`. Equal means structurally equal: each node gets a canonical number from
its shallow encoding with its children as their numbers, so the bytes are a
function of the terms and not of how one process happened to share memory.
That is what lets an interface hash, or `same_proof`'s comparison of a kept
proof's bytes with a fresh encoding, compare encodings made by different
processes. The writer memoises canonical numbers by allocation, holding the
`Arc` so no address is reused during the encoding, which keeps it linear in
the DAG. A sealed proof's bytes are kept and decoded apart from the image,
so each one is its own sharing scope. The node budget charges a reference as
one node, so it now bounds the DAG.

The dependency Ψ itself is intentionally absent from the bytes. The envelope
records its binding count and the ordered loader-supplied interface hashes,
while decoding requires the caller to provide the already accepted logical
prefix. This makes it impossible for an image to bless its own dependencies
and avoids duplicating the dependency world in every module artifact.

`ModuleDependencyIdentity` carries the loader-supplied ordered interface
identity; replay also compares the complete logical kernel prefix, so an
independently rebuilt but equal dependency world is accepted while a merely
same-sized or allocation-related world is not. Replay checks the ordered Ψ
suffix — as one `check_global_ctx_extension` call on an inline pool, or
statement-by-statement with each definition body queued to the kernel
worker pool (`docs/kernel/parallel-kernel-gate-design.md` §5.3) — constructs
metadata in a private candidate, and swaps the committed world only after
success. The delta remains
opaque and process-local. Bounds-checked decoding, semantic/kernel/source
fingerprints, and structural validation of decoded event payloads belong to
Stage 4 rather than being smuggled into this representation.

### Stage 4 — persistent format and CLI cache

- **Done (4a):** add the versioned bounded semantic encoding, inert decode,
  structural validation, deterministic round trips and hostile-input tests.
- **Done (4b baseline):** the loader-owned cache key covers module name, exact
  source digest, build-derived parser/elaborator/kernel semantics, and the
  complete ordered accepted-module prefix required by v1's absolute Ψ
  positions. The CLI performs bounded load, inert decode, kernel-checked
  replay, ordinary diagnostic-preserving rebuild on a miss or rejection, and
  unique-temporary-sibling plus atomic-rename publication. Corrupt artifacts
  are reported and rebuilt rather than trusted or made fatal. The envelope
  also carries source-bounded warning spans and structured fixes, so replayed
  diagnostics are byte-identical to cold diagnostics.
- **Done (4b interface projection):** result identity is a separate semantic
  projection rather than a hash of replay bytes. It canonicalizes source
  spans, erases opaque theorem/axiom proof blocks and their provenance edges,
  and retains statements, transparent function bodies, names, scopes and the
  frontend registries consulted by dependent elaboration. Proof-only and
  layout-only edits therefore rebuild their own source image without
  invalidating consumers; transparent-body and theorem-statement edits do.
- Keep generated/mutated suffixes outside the imported image boundary.

Stage 4 must preserve a sharper boundary than the process-local `ModuleDelta`:

- Decode is total and budgeted. Counts, string lengths, nesting depth, binding
  mass, and event payloads are bounded before allocation; malformed bytes,
  duplicate correlated entries, invalid absolute positions, and dangling
  registry references return cache misses/errors rather than panicking.
- Decoded metadata remains a quarantined candidate until identity checks,
  structural validation, and the complete ordered kernel-extension judgment
  succeed. Publication remains one committed-world swap.
- The loader computes source and ordered dependency-interface identities from
  the resolved module graph. Image bytes may state those identities but never
  choose or bless them.
- Format v1 deliberately retains absolute Ψ positions and therefore requires
  the exact ordered dependency interface. Relocatable references are a later
  format, justified only when the loader needs composition over a differently
  positioned but interface-equivalent prefix.
- Cache writes use a temporary sibling plus atomic rename, and a format
  mismatch is an ordinary rebuild, not recovery logic; a semantics-fingerprint
  mismatch is a rebuild under `Exact` and a reported replay under
  `AcceptStale` (§4).

### Stage 5 — resident and parallel consumers

- **In progress:** read-only proof inspection (`heather axioms` and
  `heather obligations`) reuses the same bounded, kernel-checked semantic
  module images as `heather check`. These commands do not enable the separate
  trusted declaration-cache gate merely because module replay is requested.
- **Done (shared consumer boundary):** cache-aware closure state is a library
  `SemanticSession`, not CLI-loop state. It owns exact-prefix identities,
  bounded load/replay/publication, warning envelopes, post-error cache
  disablement and non-fatal notices; callers retain presentation, stopping
  and trust-rung policy. A fresh-consumer integration test reconstructs the
  same Ψ from a previous session's image.
- **Done (first test consumers):** `semantic_test_base` loads explicit ordered
  fixture closures beneath `target/semantic-test-images`, returns an ordinary
  in-process elaborator sealed with `NoGate`, and loudly rebuilds corrupt
  images. The x86 target and four Omega shards use it; profiling switches keep
  their old source-only paths, and `omega_div_mod` remains the full-source
  Omega backstop. Dedicated prefix-only warmup targets run before these
  acceptance shards under their own process rails, so cold image creation and
  a large fresh suffix cannot accidentally combine past one CPU limit.
- Reuse accepted worlds in a daemon and across several consumers in one
  process.
- Schedule independent module nodes in parallel.
- Add replay/trusted quick modes only as separately reviewed trust rungs.

## 10. Performance priorities after the image boundary

Image construction is no longer the dominant performance problem. The
prelude fixture currently measures an approximately 88 ns world clone, 385 ns
image fork, and 8.33 microseconds from a fork through its first ordinary
declaration, against about 222 microseconds to rebuild the prelude. The
remaining work therefore separates three costs instead of treating all of
them as "image performance":

1. **First-write detachment.** Add a growth fixture for the first declaration
   which mutates each durable registry. Convert registries selectively from
   those measurements. Provenance is first: every ordinary declaration writes
   it, its entries contain dependency paths and inherited-axiom maps, and its
   whole-table clone may be deeper than the pointer-heavy type indexes.
2. **Dependency replay.** Finish module deltas and safe loading soon enough to
   stop parsing, elaborating, and regenerating unchanged dependencies. A disk
   artifact remains acceleration input rather than a proof verdict; the first
   rung rechecks imported kernel bindings before exposing their metadata.
3. **New-proof cost.** Large x86 and Omega declarations are dominated by
   elaboration, conversion, normalization, and the final kernel gate. Registry
   persistence cannot turn a 96-second isolated theorem target into a fast
   one. Add conversion hit/miss, evaluation, allocation, and repeated-query
   attribution before changing kernel algorithms.

The provisional registry order is provenance, nominal types, traits,
representations, then meta-programs. It is not a mandate to apply one data
structure mechanically. In particular, trait resolution already has queries
which scan candidate tables; its persistent representation should be designed
with secondary indexes by class/member so it improves normal elaboration as
well as suffix detachment. Provenance measurements likewise separate map
detachment from inherited-path construction, since layering fixes only the
former.

Once provenance and the measured large registries are bounded, prefer moving
to Stage 3 over polishing tiny registries whose first-write cost is lost in
noise. In parallel, kernel optimizations should favor untrusted, intra-check
memoization and structural sharing. Persistent admission through
`KernelGate` is a distinct trusted-cache rung and must not be introduced as an
incidental performance optimization.

The first registry-specific growth measurement validated this method. With
whole-table provenance COW, a fixed first suffix declaration grew from 11.15
microseconds over 16 imported declarations to 116.19 microseconds over 1,024
(fitted slope 0.56). Sealing provenance into immutable image layers made the
same four-point family 9.90, 10.49, 10.51, and 10.06 microseconds (slope
0.00). This family remains untracked until a stable full frontend recording;
the before/after run establishes the removed dependency on imported-prefix
size, not a permanent absolute baseline.

The nominal-type probe justified the next conversion, but with a smaller
effect. A fixed one-constructor suffix inductive grew from 14.27 microseconds
over 4 imported types to 64.14 microseconds over 256 (slope 0.36). Layering
both the correlated nominal indexes and the generated-definition registry
reduced the 256-type point to 29.60 microseconds and the fitted slope to 0.16,
inside the declared flatness band. The residual movement is retained in the
fixture: generated work and nominal tags still change with the imported world,
so this result is bounded first-write cost rather than a claim that an
inductive is context-independent.

Stage 3's first end-to-end numbers make the next priority unambiguous. In a
release quick probe, `logic.hthr` took 10.25 ms from source and 1.62 ms through
safe replay (6.3x). The full nine-module Omega dependency closure took 78.119 s
to elaborate and journal from source versus 0.376 s to recheck and replay all
577 bindings (207.5x). Replay by module was logic 2 ms, bool 4 ms, nat 4 ms,
option/pair below 1 ms, list 48 ms, algebra 75 ms, int 150 ms, and omega 92 ms.
These are one-run directional measurements, not recorded regression baselines,
but they put the entire safe replay below half a second. No deferred registry
rewrite is presently named by this workload; attribution should revisit them
only if a larger closure or lookup-heavy changed suffix makes one visible.

## 11. Verification and performance gates

Correctness tests must cover ordinary declarations, an inductive with generated
definitions, stored surface re-lowering, traits/instances/designations,
representations, meta-program dispatch, provenance, and failed suffix rollback.
Every source-built/image-built pair must leave byte-identical kernel terms and
the same observable registry behavior.

Performance attribution precedes persistent-format optimization. Record per
module and top declarations for parse, elaborator work, cache hashing, imported
binding recheck, and final gate. The forcing workloads are the Omega arithmetic
prefix and one unrelated standard-library closure. The target is unchanged
dependency loading in seconds rather than minutes; changed-root measurements
remain attributed separately so an import win cannot hide a regression in new
code.

One ungated front-to-back acceptance remains for every shared image family.
Mutation and generated-term controls always operate in a fresh suffix and face
the real kernel.
