---
title: Order-independent declarations within a package
status: closed
labels: [frontend,elaboration,modules,parallelism,caching,design]
area: language
created: 2026-09-22
updated: 2026-12-16
---

Make declaration order irrelevant within a package, across files as well as
within one: imports decide visibility and namespacing, not elaboration order.
Motivating case: the 2026-09-22 `std` namespacing refactor, where `nat.hthr`
cannot state `instance Cmp<Nat>` beside the kit that fills it or use `List`,
because `algebra` and `list` import `nat`. Import order is a known Lean pain
point; the kernel-visible order should be discovered, not written.

Design: `docs/language/package-order-independence-design.md` (status: decided
design, 2026-12-13). Key decisions from the Stage 0 empirical audit of `lib/`
and `crates/elab`:

- **No artificial file-cycle boundary in the compiler**: any reachable files
  may mutually import one another (`<pkg>.hthr` + `<pkg>/` remains orthogonal
  for namespacing and `pkg` visibility); only declaration cycles are errors.
- **Head-indexed ambient registries**: instead of a resolution-free Phase 1
  (which `instance(k: Nat) Cmp<SInt(k + 1)>` breaks via `+ at Nat`), all
  `DeltaEvent` registries are syntactically head-indexed and demanded through
  the same query stack, alongside lazy expansion hooks for `generate` /
  `Prefixed` / `PrefixedRecord`.
- **Mutual recursion**: SCC-based groups with topological ordering of
  same-measure call edges (no source-order rank tiebreak).
- **Theorem leaves**: non-`sealing::carries_data` theorems bind `body: None`
  and are guaranteed leaves, enabling Stage 3 parallel theorem elaboration over
  `Rc<CommittedWorld>`.
- **Unified caching (Stage 2)**: `DeclRecord` caching keyed on
  `(canonical_id, source_hash, demanded_hashes)` supports cyclic files,
  declaration-level invalidation, and lazy ordinary umbrella loading
  ([[lazy-closure-module-loading]]).

Staged rollout: Stage 1 (1a cycle-tolerant loader + visibility fixpoint +
syntactic head index → 1b in-file demand engine → 1c cross-file cyclic
elaboration + `lib/std` dogfooding) → Stage 2 (`DeclRecord` caching + lazy
umbrella replay) → Stage 3 (parallel leaf theorem checking).

## What it assumes from elsewhere

- **[[mutual-recursion-declarations]]** owns group formation and the rank
  rule. Assumed here: only that both currently read declaration order, which
  this proposal removes; the replacement is decided in the design pass.
- **[[declaration-slice-replay]]** owns per-declaration replay. Assumed here:
  only that declaration-level results are the direction caching is already
  moving.
- **[[parallel-kernel-gate]]** owns kernel parallelism. Assumed here: only its
  submission-order determinism discipline.

Independent of [[receiver-dispatch-coinciding-readings]], which fixes the
name clash that prompted this without any ordering change.

## Log

- 2026-12-13: Stage 0 & design pass (`7a99f4492`) + Stage 1a (`8655ba653`:
  `loader::load_cyclic_graph` with Tarjan SCCs, `DemandIndex` monotone
  visibility fixpoint, and syntactic `RegistryHeadIndex`).
- 2026-12-13: Stage 1b (`471d6cd64`) — in-file order-independent demand driver
  (`crates/elab/src/demand.rs`, `module_pass.rs::elab_item_demand`),
  non-adjacent mutual inductive/decreases/structural groups, and topological
  same-measure ranking (`measure.rs::topological_same_measure_ranks`). Zero
  per-declaration CoW copies for ordinary `fn`/`theorem`/`axiom` items.
- 2026-12-13: Stage 1c (`c720a4948`) — cross-file cyclic SCC elaboration
  (`Elaborator::elab_cyclic_modules` / `elab_cyclic_modules_with_profiles`),
  tactic-scoped demand queries (`import … for tactics;` across cycles without
  leaking into clients), cross-file re-export publication on commit, demand-driven
  `check_module_pass`, carrier-specific operator/instance demand, and CLI
  `heather check` cyclic SCC fallback (preserving the acyclic `.hmi` fast path
  untouched).
- 2026-12-13: Stage 2 (`984b1df77`) — `DeclRecord` demand-keyed caching and
  lazy umbrella replay (`crates/elab/src/decl_record.rs`,
  `crates/cache/src/decl_cache.rs`, `Elaborator::elab_cyclic_modules_cached`,
  `Elaborator::elab_modules_on_demand`, `Elaborator::replay_scc_records`).
- 2026-12-13: Stage 3 + CLI lazy umbrella wiring + `lib/std` cyclic dogfooding:
  - **Stage 3 (`crates/elab/src/parallel_theorems.rs`,
    `crates/elab/tests/parallel_theorems.rs`):** three-phase parallel leaf
    theorem elaboration over a frozen `Rc<CommittedWorld>` with O(1)
    `psi.prefix(job.abs)`, canonical provenance/warning/delta/`DeclRecord`
    commit, and bit-for-bit parity between width 1 and width 4 (`HEATHER_THEOREM_WORKERS`).
  - **CLI lazy ordinary umbrella replay & `lib/std` cyclic dogfooding:**
    automatic lazy umbrella replay in `heather check --cache`
    (`crates/cli/tests/lazy_umbrella.rs`), hybrid acyclic-prefix `.hmi` +
    cyclic `DeclRecordCache` in CLI/daemon/world, and real 4-module cyclic SCC
    dogfooding in `lib/std/analysis/real/real_fn.hthr` ↔ `closed_interval.hthr`
    (`DerivOn::bounded_on_interval` / `DerivOn::mul_on_interval`: warm exact
    replay 0.24s, single-theorem edit replays 172/173 items across all 4 files).
  - Fixed speculative kind-restricted `NotFound` probes (`lookup_inductive`)
    prematurely firing `Item::Generate` hooks in `sint.hthr`/`rat.hthr` by
    splitting targeted `check_prefixed_name` from `name_miss`-only
    `check_generators`.
  - Remaining follow-up (tracked separately in [[theory-modules-after-their-tactics]]):
    extending `scripts/lib-closures` / flat `include_str!` test harnesses if
    modules inside `common`'s closure (`nat`, `ordered_field`) ever adopt
    cycles.
- 2026-12-13: Closed after Waves A–C landed (`docs/language/modules-and-demand-roadmap.md`):
  unified demand-first `DeclRecordCache` + `CleanModuleStamp` + resident daemon
  `hot_demand`, `--only` demand-cone checking, `scripts/lib-closures` &
  `semantic_test_base` cyclic SCC support, scoped/non-transitive ambient
  registries (`import M hiding instances/designations` + `priv`/`pkg`),
  curated `std`/`data`/`analysis`/`locale` facades, and Stage 3 parallel leaf
  theorem optimization.
- 2026-12-16: Forward references now retain imported proof openings on both sides of a declaration reorder. Whole-module replay checks those witnesses and still publishes no source prefix. The slice replay regression exercises both elaboration paths with one and four workers.
