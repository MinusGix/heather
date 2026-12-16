---
title: Order-independent declarations within a package
status: open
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
- 2026-12-13: Stage 2 — `DeclRecord` demand-keyed caching and lazy umbrella
  replay (`crates/elab/src/decl_record.rs`, `crates/cache/src/decl_cache.rs`,
  `Elaborator::elab_cyclic_modules_cached`, `Elaborator::elab_modules_on_demand`,
  `Elaborator::replay_scc_records`). Wired into `heather check --cache` cyclic
  SCC path: warm exact SCC replay does zero parsing/elaboration/kernel checks;
  editing one theorem in a 3-file cyclic SCC replays 9/10 declarations across
  all files and elaborates only the 1 edited item. Multi-bundle
  `IncrementalDeclProvider::from_bundles` + `elab_modules_on_demand` replays
  only demanded declarations from cached umbrellas without touching unused
  modules or items. Next: `lib/std` cyclic dogfooding (`nat` ↔ `algebra`,
  `ordered_field` ↔ `linarith for tactics`) and Stage 3 (parallel leaf theorem
  checking over `Rc<CommittedWorld>`).
- 2026-12-16: Cold `import tactics;` blocked during [[lazy-closure-module-loading]] verification. Reproduced without a cache with `check lib/std/num/rat.hthr lib/std/tactic/solver_induct.hthr`. The speculative type-former lookup of local `den` during `record Rat` demands `generate decidable(Rat::Lt)`, which needs the unfinished record. With review lints even the check for a shadowed `rewrite` can start that cycle. Skipping the speculative lookup for locals avoids the cycle but leaves ordering failures in the evidence theorems and the `OrderedField<Rat>` instance. Separately, `solver_induct`'s later two-argument `first_of` shadows the imported generic function. Qualifying the five generic calls as `tactic::first_of<Expr>` checked in isolation. Recheck both and an actual `import tactics;` client from source when resolving demand ordering.
- 2026-12-16: Progress — the Rat, CReal and solver_induct modules now check from
  source. Local type-former probes and review lints no longer schedule
  generators. Unknown generator outputs are tried on a failed attempt,
  after known dependencies. Instance assembly requests canonical parents
  by carrier and operation indices. When integer proofs fail, ring and
  linarith can demand missing certificate instances. Numerator facts
  still work after the ordered field is present. The binary first_of
  helper is now the private Tac::or_report_both method.
  Forward references exposed partial image tables in order.hthr. Preserve
  slices in commit order, including opened proofs, and clear the entry
  scope so an edit cannot reuse them by source position. Covered by
  slice_replay, tactic_generate, order_independence and rat_tests.
