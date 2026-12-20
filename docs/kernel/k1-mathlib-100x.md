# K1 at mathlib × 100

Proposal against `20f86819e`. Design for 10,000,000 checked entries, hundreds of
millions of source lines and proof nodes, and repeated edits in a resident
workspace. Count generated heads separately from source declarations. The unit
of acceptance is one source declaration including **all** its generated heads.
The unit of addressability is a head. The unit of reuse is a checked result
plus the reads that justified it.

## 1. What to measure

The supplied [k1-bench](../../crates/k1-bench/README.md) release baseline
([lane F](k1-lanes.md)) gives these scale checks. The last column is linear
arithmetic on the same synthetic input, **not a library forecast**.

| Workload | Reference | At 10M |
|---|---:|---:|
| Growing K1-ref prefix, shared Nat axioms | 97.9 MiB RSS at 1M, ~0.15 ms/1k | ~979 MiB, ~1.5 s of append |
| Parse | 1.2M declarations/s | 8.33 s |
| Wire decode and replay of a definition chain | 1.3M declarations/s | 7.69 s |

RSS includes earlier cases and allocator retention. Append measures intervals.
None measures a 10M-entry dependent proof corpus. Preserve the harness's
release profile, medians, drop costs and CPU when comparing revisions. Add
cold process/cold files, cold process/warm files and warm daemon runs on the
same closure. Report source bytes, distinct nodes by section, level offsets,
p50/p99 query time, candidate counts, δ reads, rebuilt gates, peak private
bytes, RSS, major faults and actual bytes read. Separate parse, elaborate,
kernel, serialization and installation time. Benchmark a deep chain, a wide
diamond, a huge shared class head and one proof edit at the diamond root.

Three existing boundaries matter.

* [Cache v1](../infrastructure/cache-v1-design.md) skips a kernel gate after
  elaboration. Keep structural hashing and explicit trust policy. Substituting
  a whole dependency build hash at every reference would destroy cutoff.
* [Interface cutoff](../infrastructure/module-interface-cutoff-design.md)
  relocates Ψ positions and observes names and registries. K1 uses absolute
  prefix slots today. Replace relocation with local reference tables and
  refine registry observations to queries, including misses.
* [Semantic images](../infrastructure/semantic-module-images-design.md)
  restore frontend state and require rechecking untrusted imports. Preserve
  that split. A digest authenticates bytes relative to a known root. It
  cannot establish that a theorem was checked.

## 2. Stable references and immutable files

### Three kinds of identity

1. Assign a package lineage a persistent 128-bit namespace in the lockfile.
   Different co-installed versions need distinct namespaces. Pin dependencies
   by content separately. A symbol key S is SHA-256 over domain `K1.sym.1`,
   namespace, canonical module path, qualified binding name and generated
   role/name. Encode each field as u64 little-endian length then bytes, use
   exact UTF-8 identifiers and separately framed path components. Use the
   same framing with distinct domains throughout. Reject duplicate identities,
   ambiguous namespaces and equal keys with unequal descriptors. Renames
   require rebinding. Package enumeration order and source offsets never enter S.
2. In each immutable segment, `Const(u32)` indexes a local array of 32-byte
   S values, including local heads. Assign slots by deterministic first use.
   At link time resolve through the pinned manifest's sorted S directory
   (48 bytes per row, S plus four u32s for pack, segment, row and owning
   module). Cache a pair of u32s (loaded segment handle, row) per touched
   slot. Resolve in O(log N) cold and O(1) linked. Compare symbols across
   arenas by resolved identity in one snapshot. Never compare naked slots.
3. Topologically number tasks within one snapshot for scheduling and visibility
   checks only. A worker sees imports and earlier local exports, never every
   lower-numbered task. Recompute ranks freely. Adding package Z before A
   changes neither A's bytes nor B's slot 7 referring to A.f. If Z becomes
   visible and shadows f, invalidate the affected name lookup.

Use immutable sorted directory runs with a bounded number per size tier,
tombstones and newest-wins lookup. The single-run bound above becomes
O(sum of log run sizes) before compaction. Compact in the background.
Pack numbers are snapshot handles. A manifest maps them to content digests.
Pin old manifests while readers live. Copy unchanged segments verbatim on
compaction, replace directory locations atomically, then reclaim unreachable
packs after the last pin. A stale handle must fail a generation check.

### Proposed binary ABI, version 2

All sizes in bytes. Integers are unsigned little-endian unless marked i32.
Offsets are from the file start, array indices from zero. Reserved and unused
fields are zero. Optional u32 indices use `0xffffffff` for absence. Split at
declaration boundaries before exhausting any local index space. Reject an
oversized single block with a resource error. No Rust enum layout on disk.

| Record | Size | Byte offsets |
|---|---:|---|
| Pack header | 64 | 0 magic ASCII `K1PACK02`, 8 version u16, 10 class u8 (0 interface, 1 definition, 2 proof, 3 index, 4 build), 11 flags u8, 12 section count u32, 16 file length u64, 24 directory offset u64, 32 directory SHA-256 |
| Section descriptor | 64 | 0 segment u32, 4 section kind u16, 6 stride u16, 8 offset u64, 16 byte length u64, 24 count u64, 32 SHA-256 of section |
| Interface row | 32 | 0 symbol slot u32, 4 type ExprId, 8 universe arity u16, 10 kind u8, 11 transparency u8, 12 height u32, 16 nominal record index u32, 20 first index key u32, 24 key count u32, 28 frontend record index u32 |
| Index key | 16 | 0 head slot u32 (absent for wildcard), 4 trie root u32, 8 priority i32, 12 registry u8 (0 instance, 1 simp), 13 flags u8, 14 reserved u16 |
| Frontend record | 16 | 0 name byte start u32, 4 UTF-8 length u32, 8 first parameter u32, 12 parameter count u32 |
| Parameter | 12 | 0 name start u32, 4 length u32, 8 binder mode u8, 9 reserved ×3 |
| Body locator in build pack | 16 | 0 pack u32, 4 segment u32, 8 root ExprId, 12 class u8, 13 reserved ×3 |
| Digest sidecar per head | 64 | 0 public digest I, 32 unfolding digest U (zero for non-unfoldable heads) |

Section kinds 1–12 in order are symbols, rows, expressions, levels, offsets,
level arguments, nominal records, index keys, frontend records, parameters,
UTF-8 bytes and nominal payload bytes. Kinds 13–16 are locators, digests,
trie nodes and postings. Stride 1 for byte blobs. Key by (segment, kind).
Interface kind codes 0–8 follow [Kind](../../crates/k1/src/lib.rs) in source
order at this revision, frozen for v2. Transparency 0 means sealed, 1 means
δ-enabled, legal only and always for Kind::Def. Universe binders are positional
0 through arity−1. Nominal records are 16 bytes (u32 source block byte start,
byte length, first local output row, output count). Encode the source
IndBlock/CoIndDecl in [nominal.rs](../../crates/k1/src/nominal.rs) field order
with u32 vector lengths, u16 member indices and universe arities,
u8 field tags Plain=0/Rec=1, and u32 expression and level IDs. Reconstruct
and compare generated signatures and rules as a block, including recursor
and projection targets. An ordinary source reference cannot enter the
pending block. Generated intra-block links use output ordinal.

Put the directory at 64, align sections to 64 bytes and start independently
mapped segments at 4096-byte boundaries. Group small modules into segments
with per-module row ranges. Target 64 KiB of payload per body segment, allow
larger dedicated segments for large declarations. Separate files for types,
reducible values and opaque proofs. Body segments own their symbols, nodes
and levels. No interface edge points into a body arena. A parallel locator
array in the snapshot binds each row to the current body or absent pack.
Changing one proof can replace its locator and proof segment without rewriting
the interface. Digest sidecars are versioned independently.

On warm import read the manifest, directory and requested interface slices.
Open a definition segment only on δ or checking its owner, a proof segment
only on checking its owner. Verify touched sections against a pinned trusted
directory before use. Never hash a whole proof pack at startup. Neighboring
bytes can fault in with a segment and OS readahead. Measure logical opens
separately from physical reads. Cap mapped windows with a pin-aware LRU,
apply backpressure when all are pinned. No file descriptor or mapping per
module.

Check magic, version, manifest binding of header and directory, unique kinds,
stride × count, bounds, alignment, disjoint ranges, tag invariants, references
and aggregate budgets with checked arithmetic. Reject truncation, cycles,
unknown tags and noncanonical levels. Quarantine a bad artifact and rebuild
from source or fail closed. Keep mmap ownership outside the unsafe-free
reference crate. Map only immutable files protected against concurrent
mutation or truncation. Otherwise copy into owned buffers before validation.
Publish via temporary files, sync files, rename and sync the manifest
directory last. A crash may leave orphan packs, never a partially trusted root.

## 3. Flat expressions and the memory budget

[Expr](../../crates/k1/src/expr.rs) wraps `Arc<Data>` with a cached u64 loose
bound and u64 hash. Its custom Drop already drains unique children iteratively.
[K1 wire v2](../../crates/k1/src/wire.rs) shares structurally equal expressions,
uses backward IDs and reconstructs owned expressions. Keep it as an
interchange oracle. For the mapped database
use **the same arrays on wire, in a builder and in a mapped reader**.

| Array | Stride | Fields |
|---|---:|---|
| Expr | 24 | 0 tag u8, 1 reserved ×3, 4 loose u32, 8 a u32, 12 b u32, 16 c u32, 20 d u32 |
| Level | 16 | 0 floor u64, 8 first offset u32, 12 count u32 |
| Offset | 16 | 0 parameter u16, 2 reserved ×6, 8 increment u64 |
| Level argument | 4 | 0 LevelId u32 |

Freeze tags 0–29 and operand order from v1's `nodes!`. Ordinary operands
are earlier ExprIds (including all four ElimNat children). Var uses a for
the index, Const uses a for symbol slot and b,c for argument start,count.
Sort, Unit, Triv, Empty and SEmpty use a for LevelId. NatLit uses a,b low
then high. Nat and Zero have no operands. Validate sorted unique parameters,
scope and increments ≤ floor as in [level.rs](../../crates/k1/src/level.rs).
Recompute loose bottom-up as max child requirement, subtracting one
saturating under the second operand of Pi, Lam and Sigma. Var requires
index + 1. Reject Var(u32::MAX) as a resource limit
because its loose bound would require 33 bits. Reject nonclosed
roots where required. Validate telescope domains at their own depth.
Meter depth and cumulative work even on shared DAGs.

Introduce `view(arena,id)`, `intern(node)`, `map_children`, `subst` and
`freeze(roots)`. A live reference pairs a pinned arena with its u32 id.
For cross-arena substitution, import visited subgraphs into worker scratch
with a memo keyed by source arena and id, remapping symbols and levels.
Include binder depth and substitution identity in transformation memos.
Never persist a scratch handle. Keep elaborator metas in a disjoint tagged
scratch space in place of [solve.rs](../../crates/elab-v2/src/solve.rs)'s
temporary global suffix. Zonk and reject unsolved slots before sealing.
Freeze reachable nodes in postorder. The writer needs no pointer fixups or
node decoding on reload. Use safe checked byte views, byte swaps on big-endian
hosts. Drop scratch by resetting lengths and releasing slabs. Zero recursive
drops, O(number of slabs) releases, plus OS page-table work on unmap.

### Example at 10,000,000 rows

A sizing fixture, not measured averages. Assume one local symbol per row
plus two imported slots amortized, eight distinct signature nodes per row,
80 body nodes per row averaged over **all** rows. Give signatures one level,
0.25 offsets and two arguments per row, bodies two levels, one offset and
four arguments. Count each symbol slot once across all segments.

| Component | Bytes per row | Total bytes |
|---|---:|---:|
| Interface rows | 32 | 320,000,000 |
| Sorted directory | 48 | 480,000,000 |
| Symbols | 3 × 32 | 960,000,000 |
| Signature expressions and level data | 8 × 24 + 16 + 4 + 8 = 220 | 2,200,000,000 |
| Body expressions and level data | 80 × 24 + 32 + 16 + 16 = 1,984 | 19,840,000,000 |
| Locators and digest pairs | 16 + 64 | 800,000,000 |
| **Subtotal** | **2,460** | **24,600,000,000 (~22.91 GiB)** |

Rows alone are 305.18 MiB. All linked slots add at most 240,000,000 bytes
for dense pairs in this fixture. Names, parameters, nominal payloads, indexes,
alignment, manifests, dependency logs, allocator and OS overhead are additional.
For example 100M observations at 72 bytes each add 7.2 GB before reverse
indexes. Budget separately for 16 workers × 64 MiB scratch = 1 GiB, spill
or lower concurrency on pressure. Mapping the subtotal does not imply that
RSS. A fully resident million-axiom benchmark cannot price these bodies.

For comparison, with a 40-byte Node, 16 bytes of metadata and two 8-byte
Arc counters on a 64-bit build, 880M separately allocated Data nodes would
cost 63.36 GB before allocator rounding and vector buffers versus 21.12 GB
of flat node records. Verify sizes with the target compiler. Sharing changes
both node counts. Every ten extra body nodes per row cost another 2.4 GB.

Start with append-only arenas and reuse existing handles. Optional per-segment
structural interning uses a transient 16-byte bucket (hash64, id32, reserved32)
at ≤75% load, full tuple comparison on hits, canonical level/list contents
and interned child IDs. Expected O(nodes + operands) construction, potentially
quadratic under collisions. Cap probes and fall back to appending, preserving
structural equality on unequal IDs. At 880M nodes a global table would take
at least 18.77 GB in decimal units even before rounding capacity, require
synchronization and tie unrelated lifetimes together. Prefer module-local
dedup and release the table at freeze. A measured 25% reduction of 800M
body nodes saves 4.8 GB on disk. Keep cached structural hashes in optional
scratch side arrays. Equal hashes never prove term equality.

## 4. Cutoff as a record of reads

Maintain separate frontend and kernel receipts. Find a candidate by S,
phase, schema and implementation version, effective options, assumption
policy and own input digest (source slice plus parser state for frontend,
canonical source Decl including body for kernel). Validate its observed
inputs against the new world. Include resource policy when reproducing
bounded results. Store successful results only.

* **I(S)** hashes kind, universe arity, transparency, canonical checked
  type and nominal rule data. Hash node tags and semantic operands bottom-up,
  substituting S for every slot, normalized level contents for IDs and local
  ordinals for block-internal links. Ignore sharing, hints, coordinates,
  filenames and proof bytes. Record separate frontend facts for names,
  parameter modes, scope, generated bindings and registry entries.
* **U(S)** for a transparent Def hashes its canonical level-abstracted body
  with symbolic references. This is syntactic after representation
  normalization. Two convertible programs can have different U. Never
  normalize the library to compute U. Nested δ reads carry their own edges.
* **Acceptance** binds the exact checked input, observed dependencies and
  exported result. Keep a separate build/provenance graph for source,
  axiom closure and audit. Require all providers accepted under current
  policy before publication. Update provenance independently of caller
  typing. If assumptions are themselves queried, track that separate query.

An observation is 72 bytes (0 kind u8, 1 phase u8, 2 reserved ×6, 8 subject
digest, 40 result digest). Subject is S or a framed lookup request including
scope identity. Keep request bytes so lookup can be repeated in a new scope.
Record I on reference, U **only when consuming a δ step**, and ordered
results for name and index queries, including empty answers. Capture reads
from WHNF, type inference, level instantiation, generated-rule checks,
unification and failed alternatives. Rollback never erases reads. A memo hit
must replay its read set or reference a validated receipt. Missing trace
coverage disables precise reuse for that phase. Recheck instead.

| Edit with other inputs fixed | Consequence after checking the producer |
|---|---|
| Replace an opaque theorem proof, same statement | No U exists. Change proof storage and acceptance only. **0 caller visits**, even for an instance theorem with unchanged registration. |
| Repack a Def or change source with identical U and I | No caller work. |
| Change U(f) only | Visit only δ subscribers of f. A type-only user of f stays valid. If g unfolds to f and a caller reduced both, its own f edge fires even if U(g) stayed fixed. |
| Change type, transparency, rule or visible candidates | Notify matching interface or lookup subscribers, including prior misses. Stop at unchanged outputs. |
| New proof fails | Reject the new snapshot. Keep the prior snapshot explicitly stale. Never silently reuse the old proof for the edited input. |

K1 [checks opaque definitions then drops their values](../../crates/k1/src/lib.rs).
[elab-v2](../../crates/elab-v2/src/lib.rs) sets reducible for Fn. Enforce
opacity in frontend APIs too. A future proof-opening operation like the
older stack's `opened` requires an explicit proof dependency and forfeits
zero-caller cutoff for those clients.

Keep a reverse multimap from (kind, subject) to receipt IDs. For registry
edits route changed keys to potentially overlapping queries via head and
wildcard subscriptions, then compare actual ordered answers. Track visibility
changes on import edits. Replace subscriptions atomically even if outputs
match. A warm edit starts at changed source roots, compares exported facts
and enqueues only changed subjects. With expected constant-time indexes cost
is O(changed bytes + notified edges + reads revalidated + query and check
work). No closure scan for a proof edit. On a cold install or lost reverse
index reconstruct from forward receipts before using push invalidation.
A ubiquitous changed signature can still cost the whole graph.

### Parallel verification and trust

Build a module import DAG, reject cycles, then schedule ready modules against
pinned import views. Preserve source order for frontend state inside a module.
For already elaborated batches extract all references from signatures,
bodies and nominal payloads, validate earlier-only visibility and contract
each legal nominal block to one task. Reject other cycles and forward edges
even if an alternate topological ordering exists. Validate dependency lists
against input terms on untrusted replay. Warm trusted receipts can supply
these lists without opening proof pages.

Use [Env::check_decl](../../crates/k1/src/lib.rs)'s check-before-publish
split behind a read-only environment view. Workers share checked dependencies,
have private pending entries, budgets, traces and arenas, and return sealed
deltas. Batch up to 64 ready small tasks per dispatch, isolate large ones.
A coordinator installs successes into a private snapshot, decrements reverse
indegrees and releases successors. Publish module exports and registries
atomically in canonical source/import order. No mutable GlobalPool replay,
prefix cloning or rewriting millions of Const nodes. Cancel descendants of
a failure and select diagnostics in stable source order. Assign per-task fuel
and deterministic aggregate quotas before dispatch, never race for the last
unit of shared fuel. Retain serial shared-fuel semantics for v1 replay.

For V tasks and E edges the ready queue and adjacency lists cost O(V+E)
work and space. Stream active module frontiers and keep cold edges on disk.
At 10M tasks and 100M edges one CSR direction with u64 starts and u32 targets
takes 480,000,008 bytes. A greedy P-worker schedule costs O(W/P + L) under
ideal memory and I/O, W including scheduling and L the weighted critical
path. A chain remains serial. Bound outstanding scratch and faulting reads.

First persistent loader always rechecks source declarations, regenerates
nominal rules and validates or reconstructs frontend exports before exposure.
Only a resident accepted snapshot or explicitly trusted local receipt store
may skip those gates. Remote bytes, self-asserted hashes and untrusted traces
never confer acceptance. In exact audit mode rebuild from source and compare
canonical exports, query results and gate outcomes. Zero caller work applies
to incremental reuse, not an independent audit.

## 5. Search and conversion without whole-library traversal

[Instance search](../../crates/elab-v2/src/instance.rs) tries local instances
in reverse order, then a reverse vector per constant head with speculative
unification. Keep locals first and preserve the repeated-head decrease check.
Add a shared discrimination trie format for global instances and future simp
rules. Index instance conclusions after telescope removal and simp left sides
after orientation. Partition by registry and rigid head S. A wildcard head
lives in a separate always-consulted partition.

Use preorder tokens for rigid applications (head and argument count), rigid
constructors and a wildcard consuming one subtree. Cap discrimination at
eight tokens, emitting a terminal candidate list for the remaining suffix.
Treat variables, metas, reducible or computationally unstable subterms and
unsupported shapes conservatively as wildcards. Query metas must explore
all compatible branches. When a rigid mismatch is not provably stable under
the configured conversion, include the broader bucket. A false negative
changes elaboration. Always verify candidates with ordinary matching,
unification and side conditions. Check generated simp proofs in K1.

* Trie node, 24 bytes, six u32s at 0,4,8,12,16,20 for token kind
  (0 wildcard, 1 symbol, 2 constructor, 3 root), payload (local slot or
  constructor tag), arity, first child, child count and posting-list index.
  Children are contiguous and sorted by semantic token, including resolved
  symbol key. A missing list uses the absent sentinel.
* Posting, 16 bytes, u32 candidate slot at 0, i32 priority at 4, u32 source
  ordinal at 8, u32 flags at 12 (bit 0 reverse rewrite). Prefix each list
  with a 16-byte sentinel posting (absent slot, count in the ordinal field,
  remaining fields zero). Validate ranges and acyclic child runs.
* Maintain a persistent directory from (registry, head) to contributing
  module roots. Path-copy changed directory paths, share unchanged subtrees,
  filter by import visibility and deduplicate diamonds by S and rule role.
  Seek only requested partitions. Merge sorted posting streams by descending
  priority, later visible module then later source ordinal, with S as final
  tie-breaker. Default equal priorities preserve reverse registration order.
  Memoize by partition versions, scope and query shape. Record the semantic
  ordered candidate list for cutoff, including its empty case.

With H partitions, T visited nodes, fanout F, R contributing streams and K
postings examined, directory lookup and merge cost O(log H + R + T log(F+2)
+ K log(R+2)) plus visibility, deduplication and candidate checks. Include
stream discovery in R even for empty streams. Wildcards can visit the entire
partition. Maintain a work limit and return resource exhaustion, never a
spurious no-instance answer. Compare against exhaustive search on ambiguous,
newly inserted, deleted and all-wildcard examples.

### Definitional height is a hint

[reduce.rs](../../crates/k1/src/reduce.rs) unfolds Kind::Def at the head.
Keep K1's conversion rules authoritative. Declare sealed heads at height 0.
For a transparent definition store 1 + max height of direct transparent
references in its body, empty max 0, saturating at u32::MAX. Compute at
build time in DAG order. Heights may go stale across edits. Never propagate
a body edit through the graph merely to refresh them.

Try identity and sound typed congruence first, then local β, ι and projection
steps. For two different transparent heads prefer the higher one, tie by S.
A failed same-head argument comparison is inconclusive for a function that
ignores its argument. Resume full typed conversion including η and irrelevance.
Never unfold a sealed proof. Restrictive elaborator modes may postpone δ,
but must fall back before concluding mismatch. Inspect only reachable heads,
never scan a namespace for definitions. A genuinely long δ chain still costs
its length plus substitution work.

Keep height out of I and out of observable search decisions. Use it only
for speculative positive kernel equality checks with a separate bounded
budget. On failure or timeout discard the attempt and run the deterministic
reference path with its original budget. Keep δ observations from attempted
reads. Require reference replay for acceptance when a successful shortcut
could alter a bounded outcome. For exact fuel parity or candidate selection use the reference path
alone. Do not cache negative results from heuristics. Bound query memos by
worker memory and key them by snapshot, context, terms, universes and mode.

## 6. Heather-in-Heather replacement boundaries

Specify pure operations over finite sequences first. Run the Rust and Heather
implementations on the same serialized operations. Replace one component at
a time after proving refinement to its specification. Keep a slow independent
interpreter and counterexample fixtures throughout bootstrap.

| Boundary | First implementation and replacement | Proof and differential gate |
|---|---|---|
| Parser | Preserve [syntax-v2](../../crates/syntax-v2/src/lib.rs) lex, parse_decl and parse_file returning tokens, borrowed symbol slices, byte spans, roots, node arrays and errors. Specify grammar with total combinators, generate a deterministic table for the common grammar. Use Earley as a bounded ambiguity oracle. | Prove token coverage, valid UTF-8 boundaries, well-scoped arena IDs, progress on recovery, grammar acceptance and deterministic disambiguation. Compare malformed input and mutual roots too. |
| Arena | empty, append, view, intern, freeze, import over immutable vectors, then packed buffers | Prove backward edges, level and binder invariants, decode/encode round trip and equality of unfolded trees under remapping. Force all hashes equal in tests. Prove substitution commutes with freeze. |
| Solver | fresh, find, union, assign, watch, mark, rollback, commit over persistent maps, then a trailed forest | Prove partition equivalence, acyclic scoped assignments and exact restoration of solutions, levels, watchers and suspended equations. Compare nested failed branches and occurs checks. |
| Trie | insert, remove, query, merge over ordered lists, then serialized tries | Prove every applicable rule survives filtering and final ordered matches equal exhaustive search, including wildcard overlap, duplicates and visibility. |
| Checker | check_one(view,decl), check_batch(graph), publish over a sequential fold, then ready queues | Prove weakening under unused extensions, read-set sufficiency, disjoint publication commutation and serial equivalence for accepted exports. Test random schedules, malicious cycles and cancellation. |

For incremental parsing checkpoint lexer state and parser stack at complete
declaration boundaries. Reparse from the preceding valid checkpoint until
state and remaining input agree, rebase spans and symbol slices, and prove
equivalence to full parse including diagnostics. Fall back to EOF for an
unterminated token. Deterministic table parsing is linear for bounded work
per token. General Earley recognition can take O(n³) time and O(n²) chart
space. Cap the oracle and keep it off the ordinary import path.

Union-find handles meta aliases only. Higher-order solutions still require
typed telescope checks. Use union by size without path compression for
O(log n) worst-case find and union on arrays. Trail every mutation, including
queue cursors if speculative draining is introduced. Marks cost O(1),
rollback O(writes since mark). Retain outer undo records on nested commit.
Use persistent versions for simultaneously live branches. Never roll back
the dependency recorder or refund spent fuel.

A verified scheduler depends on a specified sequential checker. A verified
arena depends on a validated byte reader. Keep file ownership, process
isolation and durability outside the mathematical claims. Until proofs and
bootstrap checks land, replay exports through the independent reference path.

## 7. Ship in response to measured scale

These are review points in **real module counts**, independent of the 10M
entry sizing fixture. Advance a step early if its measured bottleneck appears.
Keep the previous path available for differential tests.

| When | Build | Exit evidence |
|---|---|---|
| Now | Instrument actual reads and page opens, add a symbol resolver and arena view alongside K1-ref, implement a tiny two-package fixture and sequential receipt validator. Start parser and arena specifications. | Reorder packages with byte-identical consumers. Edit a sealed proof with zero caller visits. Change a transparent body with exactly the recorded δ users notified. Reject an invalid replacement. |
| 10k modules | Freeze v2 arrays, split packs, implement bounded mapping and exact cold replay, checkpoint parsing and serialize module-local trie roots. | Compare v1 and v2 checked exports. Warm signature-only import opens zero body segments. Reject corrupt offsets, stale manifests and dangling generated heads. Measure interning on/off. |
| 100k modules | Persist reverse observations, add scoped partition directories, parallel batch checks, undo-trail and trie refinement tests. | Compare warm edits to full rebuilds including negative lookups. Measure 1/2/4/8-worker speedup and memory on chains and diamonds. Repeat with randomized completion order. |
| 1M modules | Compact directory runs and packs online, stream graph frontiers, verify incremental parser and parallel publication refinements. Consider distributed execution only after single-host I/O or memory saturates. | Run the 10M-entry closure under a stated RAM cap. Exercise reader pins, interrupted publication, low disk space and worker loss. Report cold and warm costs and exact replay agreement. |

The first useful benchmark is a four-client edit fixture. One client mentions
an opaque theorem, one names f without unfolding it, one reduces f directly
and one reduces g then f. A proof-only edit should schedule just its owner.
A U-only change to f should schedule f and the last two clients, assuming
g's own check never unfolded f. Count actual visits and segment opens so
a full-library validation pass cannot masquerade as cutoff.
