# Order-independent declarations across files

**Status: decided design (2026-12-13).** Promoted from the 2026-09-22 proposal
after the Stage 0 empirical audit of `lib/` and `crates/elab`. Issue:
`issues/package-order-independence.md`. Related:
`issues/lazy-closure-module-loading.md` (subsumed at declaration granularity in
Stage 2), `issues/theory-modules-after-their-tactics.md`, and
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
- **`Item::Generate` (`generate g(args);`)**. A generator can produce names
  the parser cannot predict. On a name miss, the demand engine remembers
  visible generators for the current attempt. A known dependency takes
  priority. If the attempt fails with no known dependency, the driver runs
  the pending generators and retries. A successful attempt discards those
  guesses. This lets a theorem use a generated lemma declared later while
  keeping optional name probes from running the generator during its own
  definition.

A local or `let` binding rules out a global type former before the global
lookup runs. Review-only proof alternatives and their builtin shadowing
checks inspect committed declarations without scheduling dependencies.
Ordinary references to known declarations still use the demand stack and
retain cycle diagnostics.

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

**Why this solves `Cmp<SInt(k + 1)>` cleanly:**
1. Resolving `Cmp<SInt(8)>` queries the `(Cmp, SInt)` + `(Cmp, *)` buckets in
   the current visibility closure and demands `inst_head` for
   `instance(k: Nat) Cmp<SInt(k + 1)>`.
2. Elaborating `k + 1` in that head resolves `(+ at Nat)`, which queries the
   `(Infix, "+", Nat)` bucket and demands `designation + at Nat := Nat::add`
   and `sig(Nat::add)` on the same demand stack.
3. No cycle occurs, no unrelated instances are elaborated, and any genuine
   instance-head cycle is caught directly on the demand stack.

**Canonical parents and arithmetic certificates.** Instance assembly
looks up parents before filling inherited fields or checking overrides.
It filters the class and carrier candidates by the heads of the parent's
instantiated operation indices. A parent for multiplication can depend on
an additive child without being required to construct it.

`ring` and `linarith` can prove a goal directly by unfolding it to integer
arithmetic. When that fails, the checker can request a later
`CommRingOfInt` or `OrderedField` instance for the goal's carrier and retry.
A rational inequality proved with explicit facts about the numerators can
still use the integer proof after the field instance becomes available.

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
- Added `crates/cache/src/decl_cache.rs` (`PsiHashIndex` with `(global_key, binding_hash)` disambiguation, `DeclRecordCache` under `<cache_dir>/decl-records/`, `replay_exact_scc`, and `IncrementalDeclProvider` supporting both single-SCC incremental replay and multi-bundle lazy umbrella replay).
- Wired `DeclRecordCache` into `heather check --cache` cyclic SCC elaboration: warm exact hits replay the full SCC with zero parsing/elaboration/kernel-checks, and editing a single theorem in a cyclic SCC replays unchanged items across all files in the SCC and elaborates only the edited declaration.
- Implemented demand-only umbrella replay (`Elaborator::elab_modules_on_demand` + `IncrementalDeclProvider::from_bundles`), proven to materialize only demanded declarations from cached umbrellas without loading unused modules or unused items into Ψ (`decl_cache::tests::lazy_umbrella_replay_materializes_only_demanded_declarations`).

#### Acyclic umbrella misses (2026-12-16)

The CLI and resident daemon share [the same projection](../../crates/cli/src/semantic/demand.rs).
An ordinary client of a re-exporting module can miss while its imports all
hit exact, verified images. Those images already contain item boundaries
and resolved references. Parsing the closure again with
`elab_modules_on_demand` would repeat the source work on every edit.

1. Seed demand with the last segments of identifiers in the client and
   extra lookups from its previous world record, if available. Keep all
   origins for a requested name. The optional checksummed scope and name
   summary lets the loader skip decoding an unused module of plain globals.
2. Walk modules and their items in reverse commit order. Keep registry
   entries, and follow the positions referenced by each selected
   [declaration record](../../crates/elab/src/module_demand.rs), including
   sealed proofs. Treat a module without item boundaries as one group.
   Keep the shared common prelude intact when it forms a canonical prefix.
3. Replay the selected groups in order over a temporary compact world.
   Each import retains its scope and the aliases whose origins are present.
   The normal kernel gate and metadata checks apply. During checking,
   record actual name lookups. A lookup of an omitted name widens the
   selection and retries once. Any unresolved demand, replay failure or
   client error takes the ordinary path for a complete diagnosis.
4. Move a successful client back to the full canonical coordinates before
   publication. Keep the original dependency key. The temporary world and
   partial imports never enter the resident cache. This publication omits
   the optional cross-world relocation record. Same-world edit replay and
   whole-image hits continue to work.

`skipped_import_bindings` in the JSON cache verdict counts omitted kernel
bindings. It excludes tactic-only deferrals. Whole-world consumers such
as `--deny-axioms`, glob exporters, clients with a wider tactic world,
stale-image mode, `--only`, and expectation checks keep their existing paths.

### Stage 3 — Parallel leaf theorem elaboration
- After signatures, `fn`s, and `carries_data` theorems commit, elaborate
  ordinary proposition `theorem` bodies in parallel across worker threads
  cloning `Rc<CommittedWorld>` (building on `PreparedModule::elaborate_in` and
  the deferred kernel gate), committing results in canonical order (§7.3).
- Measure whether the signature/`fn` spine is still a bottleneck before
  considering general parallel queries.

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
