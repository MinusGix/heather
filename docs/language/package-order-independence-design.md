# Order-independent declarations across files

**Status: decided design (2026-12-13); Stages 0–3 landed.** Promoted from the
2026-09-22 proposal after the Stage 0 empirical audit of `lib/` and
`crates/elab`. Issue: `issues/package-order-independence.md`. Follow-up waves
(unified demand-first cache, `--only` demand cones, daemon lazy umbrella,
unused-import lint, `common`-closure cycles, scoped registries):
`docs/language/modules-and-demand-roadmap.md`. Related:
`issues/lazy-closure-module-loading.md` (closed),
`issues/theory-modules-after-their-tactics.md`, and
`docs/language/module-paths-design.md`.

---

## 1. Goal and cycle scope

Neither the order of declarations within a file nor the order of files in an
import graph should constrain how Heather code is organized:

- **No artificial file-cycle boundary in the compiler.** Any files reachable
  through `import` edges may mutually import one another; only **declaration**
  cycles are checked and classified (§4).
- **Folders / `<pkg>.hthr` are orthogonal to order.** Hierarchical package
  roots (`<pkg>.hthr` + `<pkg>/`, `docs/language/module-paths-design.md`) own
  namespacing, directory layout, and `pkg` visibility. They do **not** create
  an order-independence boundary, because the real cycle pain in `lib/std`
  lives *across* folders (`num/nat` ↔ `data/list` ↔ `algebra` ↔ `tactic`).
- **Imports still decide visibility and reachability.** A file still writes
  `import …` for what it can name, and the loader follows `import` edges from
  the checked target — stopping at visited files instead of rejecting
  back-edges. Checking a small client therefore never parses unrelated parts of
  `lib/std` (e.g. `arch/`, `os/`, `machine/`, `analysis/`).
- **Layering hygiene stays outside the typechecker.** Keeping `lib/std` free of
  dependencies on `lib/http` or `lib/native` is already enforced by `-L` search
  paths and library lints, without baking crate-cycle restrictions into the
  elaborator.

In-file and cross-file order independence are **one mechanism**: a reachable
file graph elaborates as a single demand-driven declaration graph whose files
provide lexical scopes and module paths.

---

## 2. Stage 0 empirical audit (`lib/` and `crates/elab`)

All six open questions from the 2026-09-22 proposal were checked against the
repository (`5eac30e13`; `lib/std` is 294 files / 182,552 LOC):

| Item kind across `lib/` (excl. `lib/_tests`) | Count |
|---|---|
| `theorem` (ordinary + `evidence` + `csimp`) | 19,144 |
| `fn` (incl. `partial fn`, `meta fn`) | 16,387 |
| `instance` | 461 (19 with ops / lambdas / class constraints in head) |
| `data` / `struct` / `codata` / `interface` | 197 |
| `evidence theorem` | 156 |
| `runtime fn` (`Item::Prefixed`) | 133 |
| `register def` | 129 |
| `class` | 124 |
| `designation` | 115 |
| `decreases` clauses | 107 |
| `generate` (`Item::Generate`) | 23 |
| `meta fn` | 6 |
| `datarepr` | 4 |
| `laid record` (`Item::PrefixedRecord`) | 3 |
| `csimp theorem` | 1 |

Key findings that shaped the design:

1. **Theorem bodies are already leaves (with one tracked exception).**
   `crates/elab/src/declarations.rs` binds every `theorem` with `body: None` in
   Ψ (completely opaque to δ). Only data-carrying theorems
   (`sealing::carries_data(&lifted_psi, &stmt)` in `crates/elab/src/sealing.rs`,
   e.g. `Decidable` or `Sigma` witnesses) keep a sealed proof opened on a stuck
   elimination, and `carries_data` is a function of the **elaborated statement
   alone**. Ordinary proposition theorems are therefore guaranteed leaves of
   the demand graph.
2. **Instance heads *do* use resolution in `lib/std`.** Nineteen instances use
   operators, lambdas, or class constraints in their heads — notably
   `instance(k: Nat) Cmp<SInt(k + 1)>` (`lib/std/bitvec/sint.hthr`) and
   `instance(n: Nat) SubNat<Fin(n + 1)>` (`lib/std/num/bounded.hthr`), where
   `k + 1` requires `designation + at Nat := Nat::add`. A blind "elaborate all
   instance heads first with resolution disabled" phase would break `lib/std`.
   Instead, registries are **syntactically head-indexed** and demanded through
   the same query stack (§5).
3. **Metaprogramming items (`generate`, `runtime fn`, `laid record`) emit
   declarations dynamically.** `ast::Item` includes `Prefixed`,
   `PrefixedRecord`, and `Generate` (159 items in `lib/`). Demand-driven name
   resolution must include lazy expansion hooks for these items (§3).
4. **`Elaborator` is already cleanly split for nested queries and workers.**
   `crates/elab/src/lib.rs` separates `committed: Rc<CommittedWorld>` (CoW
   shared state: Ψ, δΨ, `Names`, registries), `pass: ModulePass`,
   `attempt: DeclAttempt` (scratch state for one declaration), and
   `scope: DynamicScope` (§7).
5. **All ambient registries form a small closed set.** Every registry effect in
   Heather is an event in `DeltaEvent` (`crates/elab/src/module_delta.rs`), and
   almost all are naturally head-indexed (§5).
6. **`common` prelude cannot skip "its transitive closure" once `std` cycles.**
   Today `lib/std/core/common.hthr` imports `ordered_field` and skips files in
   `common`'s transitive closure to avoid file cycles. Once `nat`, `list`, and
   `algebra` cycle, that closure would swallow half of `std`; §7 replaces it
   with a simple self-only exclusion.

---

## 3. Name resolution fixpoint and generator hooks

Before any declaration elaborates, the loader collects the reachable file graph
(following `import`, `export import`, `export M::{…}`, and qualified module
paths, stopping at visited files instead of rejecting cycles) and parses each
file into an AST.

### 3.1 Static symbol table and monotone visibility fixpoint

Each parsed file `F` yields an initial static export table:
- `Decl` (`fn`, `theorem`, `axiom`, `register def`), `Inductive` (+ its
  constructors and record fields), `Class`, `Datarepr`, `Prefixed` (its primary
  stem `f`), and `PrefixedRecord` (its primary stem `T`), each tagged with its
  `Visibility` (`pub` / `pkg` / `priv`).
- Import/re-export directives (`import M`, `import M::{…}`, `export M::{…}`,
  `export import M`, `import M for tactics`, relative `self::`/`super::`
  resolved to canonical module names).

Because Heather's `Names` regime (`docs/language/modules-design.md` §4) is
**monotone and never shadows** (two distinct visible origins for one name is
always an ambiguity error, never ordered shadowing), resolving `export import`
and `export M::{…}` across cyclic files is a small, terminating least
fixpoint over the file graph, completely independent of file traversal order.

### 3.2 Lazy expansion hooks for `Prefixed`, `PrefixedRecord`, and `Generate`

Static parsing covers ~99% of `lib/`. The three item forms that synthesize
additional declarations are handled lazily on demand:

- **`Item::Prefixed` (`runtime fn f`, `regex def r`) and `Item::PrefixedRecord`
  (`laid record T`)**: register their primary stem (`f` / `T`) plus a **prefix
  owner hook** (`f::*` / `T::*`, since companions live under `f::program`,
  `f::ext`, `T::decode`, etc.). Looking up `f` or `f::…` demands expansion of
  only that prefixed item; unrelated lookups in the same file never run it.
- **`Item::Generate` (`generate g(args);`)**: registered as a **pending
  generator hook** on its owning file `F`. Whenever a name lookup in `F` misses
  `F`'s static symbols (or when `F` is expanded for an unqualified import,
  `export import F`, or a registry query that has no static hit in `F` and `F`
  still has pending `generate` items), the demand engine runs `F`'s pending
  `generate` items (which demand `g` and `args` through the normal demand
  stack), splices their emitted `Item`s into `F`'s symbol and registry-head
  tables, and retries the lookup.

Files without `generate` items (over 95% of `lib/`) pay zero generator
overhead. A generator whose execution demands a name that only that same
generator produces is caught as a cycle on the demand stack.

---

## 4. Queries, the demand stack, and cycle classification

Elaboration is driven by **demand queries** over canonical item IDs `(module,
item_id)`:

- **`sig(D)`**: elaborate `D`'s type/signature (and universe parameters),
  bind its name/type in `CommittedWorld`, and — for a `theorem` — record
  `carries_data(&psi, &stmt)` from the elaborated statement.
- **`body(D)`**: elaborate `D`'s definiens/proof, check it against the kernel
  gate, and commit its body (for `fn`) or sealed proof (for a `carries_data`
  `theorem`).
- **`inductive_group(G)`**: elaborate an inductive or mutual inductive SCC
  (parameters, constructors, recursor/elim lowering).
- **`registry_item(R)`**: elaborate an `instance`, `designation`, `evidence`,
  `register def`, `datarepr`, `impl`, or `csimp` item (splitting `instance`
  into `inst_head(I)` and `inst_body(I)` so resolution only demands the head
  to match, and the body only when the instance is selected or checked).
- **`expand_gen(G)`**: run a `Generate` / `Prefixed` / `PrefixedRecord` item
  and splice its synthesized declarations.

Dependent types mean `sig(X)` may demand `body(Y)` when `X`'s type computes
with `Y` (e.g., `Fin(n + 1)` demands `Nat::add`). Every active query sits on
the **demand stack**, which classifies every cycle:

| Cycle on demand stack | Meaning | Outcome |
|---|---|---|
| `body(X) → sig(Y) → …` touching `sig(X)` only | ordinary forward reference | valid: `sig` commits before `body` |
| `body(X) → body(Y) → … → body(X)` (ordinary `fn`s) | mutual recursion | lower as one mutual group (§6) |
| `inductive(A) → inductive(B) → … → inductive(A)` | mutual inductive family | lower as one mutual inductive group (§6) |
| `sig(X) → … → sig(X)` (direct or via `body(Y)`) | cyclic type / signature | error naming the exact demand chain with spans |
| `inst_head(I) → … → inst_head(I)` | cyclic instance head | error naming the demand chain with spans |
| `expand_gen(G) → … → expand_gen(G)` | cyclic generator | error naming the demand chain with spans |

**Theorem leaves:** Because an ordinary proposition `theorem` (`!carries_data`)
binds `body: None` in Ψ, no `sig` or `body` query ever demands its proof body —
referencing the theorem demands only `sig(T)`. Its `body(T)` query is queued as
a top-level leaf obligation to be checked once its file is checked (and in
Stage 3, in parallel). A data-carrying `theorem` (`carries_data`) has its body
demanded only if a stuck elimination actually attempts to unseal it, or at
top-level verification.

---

## 5. Head-indexed ambient registries

Every ambient registry event in Heather comes from `DeltaEvent`
(`crates/elab/src/module_delta.rs` lines 359–431). Instead of elaborating all
461 instances / 115 designations / 156 evidence rules upfront with resolution
disabled (which §2 showed would break heads like `instance(k: Nat) Cmp<SInt(k
+ 1)>`), the parser builds a lightweight **syntactic registry head index** per
file:

| Registry item | Syntactic index key(s) | When demanded |
|---|---|---|
| `class C` | `C` | Name lookup for `C` or any `instance C<…>` |
| `instance C<T>(…)` | `(C, head_of(T))` (with wildcard bucket for type vars / lambdas like `λ A => Result<A, E>`) | Instance resolution for class `C` at carrier `T` |
| `designation op at T` | `(fixity, op, T)` (plus class bucket when `T` is a class, e.g. `<= at Cmp`) | Operator resolution for `(fixity, op)` at carrier `T` |
| `evidence theorem` | Head predicate of return type (or wildcard bucket) | Evidence search for that predicate |
| `register def x: T` | Head type `T` (e.g. `FrameRule`, `GrindRule`, `LoopPass`) | Tactic / host query for registry `T` |
| `datarepr N for S` | Spec type head `S` and repr name `N` | Name lookup or datarepr lookup for `S` |
| `impl f for Rp` | `(f, Rp)` | Cost-basis lookup for `(f, Rp)` |
| `csimp theorem` | LHS function head | Untrusted evaluator (`crates/run`) only — never needed during elaboration |
| `meta fn` / `tactic` | `(module, name)` and tactic `Slot` | Tactic / elaborator-slot invocation |

For canonical parents, the child supplies the operation indices too.
When assembling `Child<Nat>(f)` that extends `Base<Nat>(f)`, demand a
later `Base<Nat>(f)` for inherited fields and agreement checks. Skip a
direct `Base<Nat>(g)` whose operation head differs, since it may itself
use the child. Generic binders and unknown heads still match. Subclass
and scoped candidates retain their existing visibility and search rules.

**Why this solves `Cmp<SInt(k + 1)>` cleanly:**
1. Resolving `Cmp<SInt(8)>` queries the `(Cmp, SInt)` + `(Cmp, *)` buckets in
   the current visibility closure and demands `inst_head` for
   `instance(k: Nat) Cmp<SInt(k + 1)>`.
2. Elaborating `k + 1` in that head resolves `(+ at Nat)`, which queries the
   `(Infix, "+", Nat)` bucket and demands `designation + at Nat := Nat::add`
   and `sig(Nat::add)` on the same demand stack.
3. No cycle occurs, no unrelated instances are elaborated, and any genuine
   instance-head cycle is caught directly on the demand stack.

**Transitivity policy:** Initially, ambient registries keep today's scope rule
(ordinary `import` exposes registries transitively across the import closure;
`import … for tactics` does not leak registries into the ordinary world).
Tightening registry isolation later is an independent visibility choice and
does not affect the head-indexed demand mechanism.

---

## 6. Mutual recursion without source order

Order independence removes the two source-order inputs currently read by
`docs/language/recursion/mutual-recursion-design.md` and
`docs/inductives/mutual-inductive-design.md`:

1. **Group formation:** Adjacency stops mattering.
   - **Mutual inductives** are SCCs of size > 1 in the inductive type/field
     reference graph (within a file or across mutually importing files).
   - **Mutual functions** (`decreases` groups and structural groups over a
     mutual inductive family) are SCCs of size > 1 discovered on the body
     demand stack (with a fast syntactic pre-check inside each file so obvious
     groups lower cleanly without wasted tentative work).
2. **Same-measure rank replaces vertical declaration order:**
   Today `crates/elab/src/measure.rs` sets `rank = n - 1 - i` from source
   order, allowing an earlier function to call a later one at an unchanged
   measure. Under order independence:
   - Extract the **same-measure call edges** inside the SCC (calls where the
     callee's measure is not strictly smaller than the caller's, e.g.,
     `parse_expr(ts) → parse_term(ts)`).
   - Topologically sort the SCC along those same-measure edges: if `a` calls
     `b` at the same measure, `a` gets strictly higher rank than `b`
     (`rank(a) > rank(b)`).
   - **Acyclic same-measure edges ⇒ valid rank assigned automatically** (zero
     annotations, zero dependence on vertical order; ties broken deterministically
     by canonical item key).
   - **Cyclic same-measure edges ⇒ refusal** naming the exact cycle of
     same-measure calls and asking for a strictly decreasing measure (no
     vertical ordering could have made such a cycle terminate anyway).

---

## 7. `Elaborator` state, error recovery, canonical Ψ, and `common`

### 7.1 Nested demand frames on `Elaborator`

`Elaborator` (`crates/elab/src/lib.rs`) already partitions its state cleanly:
- `committed: Rc<CommittedWorld>` — monotonic committed Ψ, δΨ, `Names`,
  registries (CoW `Rc`).
- `attempt: DeclAttempt` — scratch state for one declaration.
- `scope: DynamicScope` — dynamic-extent elaboration flags/context.
- `pass: ModulePass` — kernel gate pool, delta journal, diagnostics.

In serial demand-driven elaboration (Stage 1), fulfilling a recursive demand
for item `Y` in module `M_Y` while elaborating `X` in `M_X`:
1. Swaps out `(attempt, scope, active_module_scope)` onto a Rust stack frame
   (installing a fresh `DeclAttempt`, default `DynamicScope`, and `M_Y`'s
   visibility `Scope`).
2. Elaborates `Y` transactionally into `committed` (rolling back `committed` on
   failure via existing `Rc::clone` snapshot / `session_transaction`).
3. Restores `X`'s `(attempt, scope, active_module_scope)` and returns `Y`'s
   committed binding/status to `X`.

Because `committed` grows strictly monotonically (appending globals/inductives
to Ψ never invalidates indices `X` has already resolved in Ψ), `X` continues
seamlessly after `Y` commits.

### 7.2 Error recovery via query poisoning

Each demand node holds a state machine:
`Unvisited → Active(stack_depth) → Committed(result) | Poisoned(diag_id)`.

- When a query fails, its transaction rolls back, its diagnostic is recorded
  once, and its node transitions to `Poisoned(diag_id)`.
- Any subsequent query demanding a `Poisoned` node receives a `Poisoned`
  sentinel and aborts silently without emitting secondary "unknown name" or
  spurious type-mismatch noise.
- Independent declarations in the checked targets continue elaborating and
  report their own diagnostics.

### 7.3 Canonical Ψ order

The kernel (`crates/kernel`) does not change: Ψ remains an ordered telescope.
To keep Ψ positions, verdict keys, and `--timings` deterministic across
schedules and worker counts:
- Every checked target drives its own top-level items in deterministic
  `(canonical_module_path, item_span.start)` order, and each demand query
  visits its sub-demands deterministically.
- For Stage 3 parallel leaf theorem checking, leaf theorems elaborate against
  a frozen snapshot of `Rc<CommittedWorld>` (where Ψ is already fixed for all
  signatures and definitions) and commit their opaque bindings / diagnostics in
  canonical `(canonical_module_path, item_span.start)` order — the exact same
  submission-order determinism discipline already used by the deferred kernel
  gate (`docs/kernel/parallel-kernel-gate-design.md`).

### 7.4 `prelude` and `common` prelude

- **Built-in `prelude`** (`crates/elab/src/prelude.rs`) remains the fixed root
  layer constructed before any Heather file.
- **`common` prelude** (`lib/std/core/common.hthr`): Today the loader skips
  auto-importing `common` into every file in `common`'s transitive import
  closure solely to prevent file cycles. Under cycle-tolerant imports, that
  closure would expand across `std`. Instead:
  - Every file **except `common` itself** (and files compiled with
    `--no-prelude`) implicitly imports `common`.
  - Heather's existing `Names` rule (*a file's own declaration beats an
    unlisted imported name*, and re-exporting a file's own declaration through
    `common` resolves to the exact same canonical declaration) prevents
    self-collisions inside `logic.hthr`, `bool.hthr`, `nat.hthr`, `list.hthr`,
    etc.
  - Any foundation file that intentionally wants a minimal bare namespace can
    opt out explicitly if needed.

---

## 8. Unified caching and parallelism (subsuming #2 Tier B)

Whole-file semantic images (`.hmi`) store one contiguous slice of Ψ keyed by an
ordered vector of dependency interface hashes. Cyclic files interleave their
declarations in Ψ (e.g. `Nat` → `List` → `Nat::to_digits` → `List::sum`), so a
cyclic closure cannot be cached as one contiguous `.hmi` slice per file.

The natural replacement unifies **order independence (#4)**, **incremental
invalidation**, and **lazy umbrella loading (#2 Tier B,
`issues/lazy-closure-module-loading.md`)**:

- **Unit of caching: `DeclRecord` (one declaration or mutual SCC).**
  - **Key:** `(canonical_item_id, normalized_item_source_hash,
    sorted_demanded_hashes)` where `sorted_demanded_hashes` records the exact
    signature/body/registry hashes demanded during that item's elaboration
    (using the `direct_dependencies` + `Names` lookup recording already present
    in `crates/elab`).
  - **Payload:** Relocatable kernel bindings, sealed proof (if `carries_data`),
    and the item's `DeltaEvent` slice — reusing the relocation and encoding
    machinery already built in `crates/elab/src/module_relocate.rs` and
    `crates/elab/src/module_image.rs`.
- **Consequences:**
  1. **Cyclic and acyclic files use one cache model.**
  2. **True declaration-level invalidation:** Editing one theorem in a
     2,500-line file (`nat.hthr`) invalidates only that theorem and items that
     actually demanded it.
  3. **Lazy ordinary umbrella replay for free:** Importing `import parser;`,
     `import words;`, or `import tactics;` only decodes and relocates the
     `DeclRecord`s actually demanded by the client (plus matching head-indexed
     registries). Unused modules and declarations in the umbrella are never
     replayed into Ψ.
  4. **Zero regression during Stage 1:** Acyclic files keep using existing
     `.hmi` module images throughout Stage 1 while the demand-driven elaborator
     lands and stabilizes; Stage 2 introduces `DeclRecord` caching cleanly.

### Checking replay across edits

A named dependency must match its qualified name, kernel hash and call
signature. Only unnamed bindings can relocate by hash alone. Two functions
can have equal bodies today and diverge after an edit. Even when the kernel
binding stays equal, renaming a parameter or changing a default can change
what an unchanged caller means. The replay signature includes parameter
metadata and visibility. It excludes source positions and proof bodies.
The same signature participates in the upstream digest for whole SCC hits.

The digest also covers the visible module scopes in canonical name order.
A facade can change its reexports without adding a single kernel binding.
After an exact miss, the declaration fingerprint checks the external origins
visible through those imports as well as the symbols in the current demand
index. A facade in the same cycle may expose a declaration from outside
it, including one whose bare name is shadowed in the client. When the
origin is also in the cycle, qualified calls depend on the facade's
export table even if another import keeps the same definition available.
`facade_edits_agree_with_cold_checks` exercises both paths with a
removed, redirected or ambiguous export, then restores the original facade.

The CLI and language server open a module's `mod-*.hscc` directory on the
first lookup in that module. The directory maps each source slice's
SHA-256 to a length and payload hash. The reader checks the directory
checksum, build identity and file bounds, then reads requested payloads
from the same open file. A bad directory gives a cache miss. Damage in
one payload leaves other records usable. Lookup still checks the module
and source text, static fingerprint and dependencies. A second language
server pass can reuse decoded records with a fresh binding index.

Each payload has its own term-sharing table, dependency slots and
warnings. Whole-SCC and exact hits keep their shared encoding. The older
per-module format misses once and is replaced on publication. Partial
updates copy other checked payloads without deserializing them, giving
newly demanded items priority at the 4,096-record limit. The
[small module benchmark](../../perf/README.md#small-module-edits) tracks
both decoding work and the space cost of that independence.

Each payload puts its dependency slots after the length-prefixed terms.
Demand lookup verifies the bytes, jumps over the terms, and resolves the
slots first. A changed live binding still rejects the payload before
decoding the term tree. When a scheduling key is available, the reader decodes
the record once and checks its positions, source, module and static
fingerprint. Only then can it suggest missing keys as scheduling hints.

Anonymous bindings, such as intermediates emitted by an inductive, can
carry the key of the declaration that produced them. Publication derives
these hints from the binding ranges of records in the same capture.
The key only suggests what to try first. The anonymous binding still
has to match by hash. When several bindings match, prefer the original
position if it is still anonymous and has the required hash. Otherwise
the first match can change references inside an opened proof even on
exact replay. If every missing slot lacks a key, lookup misses without
decoding the terms.

Per-module payloads use slot tag 2 for an anonymous binding with an owner.
Readers still accept tag 0 without an owner and tag 1 for a named binding.
Republishing a record can add missing hints. Older readers reject the new
tag as a cache miss. Exact and whole-SCC snapshots keep their encoding.

**Dependency order on edits.** The driver tries the suggested keys in
their recorded binding order. Each key must identify an unvisited local
declaration in a reachable module with suitable visibility. This path
only replays cached records. It never starts fresh elaboration, probes a
generator or reports an active edge as a cycle. Each speculative miss
leaves the item unvisited. Successfully replayed prerequisites stay
committed, just as they would after a normal demand.

After switching back to the caller, the driver repeats the full lookup
against the live bindings, including hash and static fingerprint checks.
The usual relocation, opened-proof, event and kernel checks still decide
replay. On a miss the normal demand driver can discover the current
dependencies. It tries hints once between actual demands and bounds
speculative recursion at 64 edges.

**Functional induction.** Generating branch equations pauses demand, so
the enclosing item requests the Boolean lemmas the equations need while
it can still suspend. For structural recursion this item is the first
proof that needs the principle. A partial import can lack those lemmas
even when a cold check has already loaded the whole Boolean library.

A measured function builds its principle with its own body. Before
elaboration the file index collects explicit `induct f(…)` and `f::induct`
references. For tactics such as `verify_loop()` that select a call, the
index also looks for local measured functions and lifted runners such
as `f::run` in the statement. This keeps unrelated measured functions
from loading the helpers. The set enters the module fingerprint so adding
the first use invalidates records captured without the principle.

A full target check can publish one cumulative `mod-*.patch.hscc`
beside the full store. Both this patch and an exact edit describe the
current order with runs. Each run copies a range of the original target
at a signed source offset, or consumes an inline record. Gaps omit old
records. An insertion can move a whole suffix with one run. The reader
checks the output count, bounds and increasing, non-overlapping ranges.

A record can inherit its payload only after successful replay with matching
dependency identities and proof capture mode. Each inherited payload keeps
its original binding positions for relocation through its own dependency
slots. A later edit computes shifts relative to the stored bytes, even for
an earlier inline replacement. Readers ignore a damaged patch or one whose
directory hash names a different generation. Reordering retained records,
omitting or inlining more than a quarter of the original count, or exceeding
the 1 MiB patch limit causes full publication.

**Exact replay and undo.** A full single-target demand check can record
its exact key and bundle checksum inside the checksummed module directory.
The two stores must come from the same check. After a small edit, the new
exact key can refer directly to that full snapshot. Each edit includes
current scopes and aliases. For a directory-based edit, the full target
directory supplies original ordinals. All upstream records and replacements
from the mutable module patch are included inline.

This keeps the read path to two files. An exact hit verifies both checksums
and the base identity, reconstructs declaration order and spans, then uses
the usual dependency checks and kernel gate. Neither the current module
store nor intermediate edits participate in undo. A missing or damaged
base causes a miss. Rebuilding an existing exact key writes a full snapshot.

Unused-import warnings are finalized after the item records are captured.
When present, an exact snapshot stores them separately in scope order and
appends them after replaying the item's diagnostics. An edit carries its
own module diagnostics, so a changed import cannot inherit a warning from
the base. Older snapshots can only restore the warnings they recorded.

The standalone formats are unchanged. Older patches and exact edits miss
once and rebuild. The writer keeps full snapshots for small bases (fewer
than 16 target records), multiple targets, or edits over the quarter-module
budget. Upstream records count toward the inline limit for directory-based edits.
An edit must use less than half the bytes of its base, and both files
together must fit the image byte limit. The trade-off is that replay
decodes the full base, including the superseded declarations. The module
benchmark counts both physical decodes.

**Single proof edits over cyclic imports.** When the upstream records
outnumber a quarter of the target records, inlining them would defeat
compaction. A successful full snapshot with one target of at least 16
records can save a bounded source hint (`mod-*.proof`, up to 4 MiB of
source plus the exact key and checksum). The next check recomputes the
old exact key with the current upstream identities and lint profile,
checks both parses and written paths, and requires byte equality outside
one theorem body. The base must be a full, current-build bundle with the
recorded checksum. Review, meaning checks and partial targets stay on
their existing paths.

The driver maps the previous commit order to current items by module,
span and source key. Each replay still checks the static fingerprint,
binding hashes, opened proofs, events and kernel verdicts. The changed
proof runs fresh and can demand additional declarations. A failed
cache-only step ends ordered replay. The ordinary root pass always runs
to completion, skipping already committed items. An ordered edit stores
ordinals across the full base (encoded with an empty target selector).
Only records successfully replayed from that base with matching
dependencies can be copied. This leaves independent module files alone.

When an additional demand shifts a replayed producer, the driver prefers
its new binding position for later anonymous dependencies. That position
must still be anonymous and match the required full or opaque hash.
Otherwise ordinary lookup applies. A consumer of a moved anonymous
binding is stored inline with its new positions so an exact hit can
disambiguate duplicate hashes without the driver's relocation map.

The static fingerprint includes the ordered targets of `use instance`.
Swapping two directives can change which dictionary wins. Its recorded
event names the dictionary without recording a kernel dependency on its
type. Likewise a generator can read a sibling by name and emit a literal
without leaving a reference in the term. The driver only reuses these
items in an uninterrupted verified prefix before the changed proof.
Required generators and directives after the edit run normally, then
ordered replay resumes. A built-in `register def` elaborates an ordinary
value. Its demand record carries a dispatch tag in the source key so the
driver can replay it in order. The driver resolves the prefix in the
current scope on each attempt. A generator named `register` can emit
the same registration event and still needs to run after the edit.
The generator test in `crates/cli/tests/check.rs`
covers both sides of the proof, a broken edit, undo, hint corruption and
changes to a sibling read by the generator.

**Resident checks.** The daemon caches the cyclic graph when the strict
walk encounters an import cycle. It checks directory modification times
and source bytes on reuse. Changes to imports or written paths restart
the strict walk. Body changes preserve the graph structure but invalidate
weak references to the old snapshot. An unchanged graph can reuse a
resident exact plan for the same store, profiles and targets while its
exact file stamp matches.

The daemon keeps proof checkpoints for one target and its cyclic import
closure at a time. A full check can save the world immediately before
each of the first 24 eligible theorem roots. The checkpoints share the
prepared files, scopes, demand index, original sources and binding hashes.
Each remembers its own item statuses. The driver discards checkpoints on
a parallel retry and publishes them only after the gate accepts the
complete check. A change to another saved theorem can reuse the same
closure if all surrounding bytes still match the original. Memory
pressure evicts the checkpoints.

When another process checked the original, the daemon can reconstruct
these worlds on opening the file or receiving the first edit. It matches
the original exact key against the current upstream closure and decodes
the full bundle. Each dependency must match at its original position.
Replay still checks openings and uses the kernel gate.

An eligible full snapshot may also name a static demand index. Each
target has one replaceable `.demand` file, capped at 16 MiB. Its digest
in the checksummed full bundle covers the index bytes, ordered source
texts, module names and lint profiles. A private declaration can move
without changing a public interface, so the exact source matters. The
index saves lookup and registry tables, qualified paths, imported item
positions, inductive heads and the members committed by each record.
The writer checks record source slices when mapping them to these items.
For an imported `register def`, this comparison uses the original syntax
without the dispatch tag. The ordered driver still resolves the prefix
and checks the complete key on replay.

For a contiguous original, the writer also runs the relocator once at
the original positions to check coverage of all references. It compares
the extensions with the checked world and stores the full and
interface-opaque binding hashes alongside a digest of each registration.
The file ends with the full bundle checksum so concurrent replacements
cannot mix the two snapshots.

Reconstruction recomputes the initial world's identities and checks names,
call signatures, assumption and interface status as bindings become live.
Each dependency must still select the right hash at the same position,
including anonymous duplicates. The daemon can then borrow the original
bindings and proofs, cloning just the events for installation. Both replay
paths check opened proofs, preflight events and use the same kernel gate.
Only isolated edits can reuse this positional table to write a compact
snapshot. A resumed demand pass keeps its own incremental hash index.

A matching index lets the daemon parse just the original target and
check its record slices. Only isolated attempts can use this preparation.
A new demand must stop before visiting an upstream item, since there is
no upstream syntax tree. A missing, stale or damaged index falls back to
preparing all files. Ordinary exact replay and readers of compact edits
do not require the index.

When isolation is unavailable, ordered replay can still save one verified
prefix before the edit or the first later target item that demand pulled
forward. Its position could otherwise shift when the body changes length.
This resumable checkpoint also keeps the relocation map, records,
warnings and import usage.

On a later request the loader checks upstream bytes, paths, edges,
profiles and SCC order before reusing the upstream plan. Both target
keys depend on the current text. Resuming requires the same prelude,
full bundle, theorem and single-body edit checks. The driver reparses
the target, checks recursive groups and explicit induction heads, and
restarts with a fresh demand stack. The changed proof and its suffix
run with serial theorem scheduling so a leaf retry cannot discard the
prefix statuses. The kernel gate still checks or vouches for each
replayed suffix binding, including equality checks on opened proofs.

After a successful ordered replay, the checkpoint remembers the ordinal
if every dependency mapped to its original position inside the saved
world. On resuming that same checkpoint, the driver can use those
positions directly. It still checks the source key, scope and registry
fingerprint, and runs the usual relocation and kernel checks. Any
dependency outside the prefix or at a different position requires a
fresh lookup. Even a producer with fixed dependencies can move when the
proof adds a demand, so replay records its new position for consumers.

For ordinary opaque theorems the daemon can also retain the suffix.
The original full check supplies the other records. A resumed check must
have copied each of them in order at the same binding positions. No later
record may have opened this proof. For a simple application inside the same braces,
the daemon compares all surrounding bytes and reparses just the declaration.
It rechecks grouping and induction heads, then checks the proof over a
private fork of the verified prefix. A new demand or a change in the
binding, registration or import contributions falls back to the module
driver. The check-only result includes shifted diagnostics. Its exact
snapshot references the original full bundle and inlines the new record
with fresh dependency hashes. No partial world escapes to a client.

A newly demanded target sibling outside that order must elaborate from
source. An erased proof can depend on the edited theorem without a
corresponding dependency in its kernel statement. Replaying such a
sibling while the theorem is active could hide a source cycle. The
daemon test in `crates/cli/tests/unified_demand_cache.rs` checks this
case against a separate cold check and a fresh process with the cache.

---

## 9. Staged implementation plan

Each stage is self-contained, testable against the full library gate, and
delivers standalone value:

### Stage 0 — Empirical audit & decided design *(done, 2026-12-13)*
- Audited `lib/` and `crates/elab` against all §10 open questions and promoted
  this document from proposal to decided design.

### Stage 1 — Serial demand-driven elaboration *(1a, 1b, 1c done, 2026-12-13)*
- **1a. Cycle-tolerant loader + visibility fixpoint + syntactic head index** *(done)*:
  - Added `crates/cli/src/loader.rs::load_cyclic_graph` with Tarjan SCCs.
  - Built `crates/elab/src/demand_index.rs` static symbol tables, monotone
    `Names` import/export fixpoint, and syntactic `RegistryHeadIndex` (§3, §5).
- **1b. Demand engine (in-file first, verified on full `lib/`)** *(done)*:
  - Implemented `crates/elab/src/demand.rs` demand queries, demand-stack cycle
    diagnostics, and query poisoning (§4, §7), wired into `elab_module_pass`
    and `check_module_pass`.
  - Replaced adjacency-based mutual grouping and source-order rank with
    SCC-based grouping and topological same-measure ranking (§6); updated
    `crates/elab/tests/mutual_recursion.rs`.
- **1c. Cross-file cyclic elaboration & CLI integration** *(done)*:
  - Implemented `Elaborator::elab_cyclic_modules` /
    `elab_cyclic_modules_with_profiles` across cyclic SCCs (with tactic-scoped
    demand queries, cross-file re-export publication, and per-module warning/error
    attribution) and wired cycle-tolerant SCC fallback into `heather check`
    while keeping the acyclic `.hmi` fast path untouched.
  - Deferred `lib/std` cyclic dogfooding (`nat` ↔ `list`/`algebra`,
    `ordered_field` ↔ `linarith for tactics`) until Stage 2 lands `DeclRecord`
    caching so warm `lib/std` `.hmi` replay stays fast throughout.

### Stage 2 — Declaration/SCC demand-keyed caching + lazy umbrella replay *(done, 2026-12-13)*
- Added `DeclRecord` (`crates/elab/src/decl_record.rs`), `module_relocate::collect_decl_dep_positions` / `relocate_decl_record_parts`, `module_image` decl-record & scope codecs, and `Elaborator::elab_cyclic_modules_cached` / `elab_modules_on_demand` / `replay_decl_record` / `replay_scc_records`.
- Added `crates/cache/src/decl_cache.rs` (`PsiHashIndex` with `(global_key, binding_hash)` disambiguation, `DeclRecordCache` under `<cache_dir>/decl-records/`, per-module record bundles `mod-<hash>.hscc`, `replay_exact_scc`, and `IncrementalDeclProvider` supporting both single-SCC incremental replay and multi-bundle lazy umbrella replay).
- Wired `DeclRecordCache` + hybrid acyclic-prefix `.hmi` replay into `heather check --cache` (`crates/cli/src/main.rs`), `daemon.rs`, and `world.rs`: warm exact hits replay the full SCC with zero parsing/elaboration/kernel-checks, and editing a single theorem in a cyclic SCC replays unchanged items across all files in the SCC and elaborates only the edited declaration.
- Wired automatic **lazy ordinary umbrella replay** into `heather check --cache` (`ModuleImageCache::peek_clean_interface`, `semantic::probe_clean_closure`, `crates/cli/tests/lazy_umbrella.rs`), closing `issues/lazy-closure-module-loading.md`: editing a client of `import parser;` replays only 9 demanded declarations (16 kernel bindings) out of 29 ordinary + 21 tactic-only modules, and unchanged demand hits run in 77ms wall / 35ms CPU (vs 174ms / 139ms eager).
- Dogfooded real cross-file cycles in `lib/std/analysis/real/real_fn.hthr` ↔ `closed_interval.hthr` (4-module cyclic SCC `[real_fn, sequence, supremum, closed_interval]`, proving `DerivOn::bounded_on_interval` and `DerivOn::mul_on_interval` using `UnifContOn::bounded`): warm exact replay in 0.24s (0 kernel-checked), incremental single-theorem edit replays 172/173 declarations across all 4 cyclic files.

### Stage 3 — Parallel leaf theorem elaboration *(done, 2026-12-13)*
- Added `crates/elab/src/parallel_theorems.rs` (zero `unsafe`, compile-time `Send + Sync` verified on `CommittedWorld`, `DemandIndex`, `DeferredLeafTheorem`, `WorkerConfig`, `LeafTheoremOutcome`) and `Elaborator::set_theorem_workers` / `HEATHER_THEOREM_WORKERS` (`DEFAULT_THEOREM_WORKERS` = `DEFAULT_KERNEL_WORKERS`).
- Three-phase execution across `elab_module_pass`, `check_module_pass`, and `elab_cyclic_modules_pass`:
  1. **Phase A (Spine):** Elaborates signatures, `fn`s, inductives, registries, and `carries_data` / `evidence` / `csimp` theorems serially; for eligible ordinary proposition leaf theorems (`!sealing::carries_data`), commits their opaque signature (`body: None`) at their canonical Ψ slot without per-declaration CoW clones and enqueues their proof body.
  2. **Phase B (Parallel):** Snapshots one frozen `Rc<CommittedWorld>` and checks all queued leaf proof bodies over `std::thread::scope` with O(1) `psi.prefix(job.abs)` + `psi_limit = Some(job.abs)` (preventing circular proofs by construction).
  3. **Phase C (Canonical commit):** Re-propagates transitive axiom provenance, splices warnings/diagnostics/omega reports/name lookups/`DeltaEvent`s/`ItemSlice`s/`DeclRecord`s in strict canonical queue order, falling back to `serially()` on failure for exact error-recovery parity.
- Verified bit-for-bit parity between width 1 and width 4 (`crates/elab/tests/parallel_theorems.rs`, `determinism::nat_suite_golden_hash`, `slice_replay::registry_layers_are_not_copied_per_declaration`).

---

## 10. Prior work

- **Rust**: order-free items and mutually referencing modules inside a crate,
  with a monotone fixpoint for import resolution before type checking.
- **Sixten / Sixty (Olle Fredriksson, "Query-based compiler architectures",
  2020)**: dependently typed language with query-based, incremental,
  order-free top-level declarations.
- **Salsa / rust-analyzer**: demand-driven query model with per-query
  dependency recording and invalidation.
- **Coq asynchronous proofs** (Barras, Tankink, Tassi, ITP 2015) and **Lean 4
  parallel proof elaboration**: parallel checking of opaque proof bodies over a
  committed signature world (Stage 3).
- **Cautionary**: GHC `hs-boot` and ML recursive modules treat compiled
  *module units* as the cycle boundary; keeping cycles at the *declaration*
  level avoids hand-written boot interfaces altogether.
