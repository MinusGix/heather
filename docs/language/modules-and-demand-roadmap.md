# Modules, Demand Elaboration & Caching Roadmap

**Status: living tracker (created 2026-12-13).** Tracks the follow-up waves
after landing hierarchical module paths ([`module-paths-design.md`](module-paths-design.md)),
cross-file order independence Stages 0–3
([`package-order-independence-design.md`](package-order-independence-design.md)),
`DeclRecordCache`, CLI lazy ordinary umbrella replay
(`issues/lazy-closure-module-loading.md`, closed), and `lib/std/analysis` cyclic
dogfooding (`real_fn.hthr` ↔ `closed_interval.hthr`).

Ordered strictly by **correctness first, then performance, then surface
ergonomics & cleanup**, so every wave de-risks and unlocks the next without
throwaway work.

---

## Wave A — Correctness Baseline + Immediate Dev-Loop Wins *(done, 2026-12-13)*

| # | Item | Goal & Results | Tracking / Code | Status |
|---|---|---|---|---|
| **A1** | **Full library gate sweep & Stage 3 benchmark** | Ran the ~460-module library gate under `HEATHER_THEOREM_WORKERS=4` and resolved all 5 real compiler edge cases uncovered: `ring.rs` demand-on-miss for `CommRingOfInt` (`creal.hthr`), `dispatch/member.rs` paused closure-member rival probe (`copy.hthr`), `mutual_rec.rs` inductive-family scoping on `Dot` edges (`mutual_member_tests.hthr`), `inductive.rs` post-commit demand suspension for `register_gen_defs` (`bounded_list.hthr`), and `psi_limit` filtering in `resolve()` / `key_of_kinds()`'s `#`-bypass (fixing Stage 3 worker panics on `simp_tests.hthr`), plus 4 legacy order-dependent test/helper cleanups (`solver_induct`, `simp_tests`, `class_out_params_tests`, `registered_value_tests`). Follow-up root-cause fix in Wave B (`bb5ac793a`): `ModulePass::clone` had reset `theorem_workers = 1` and speculative `session_transaction`s (`elab_branch_equations`, `elab_induction_principle`, `elab_loop_decl`, `owned fn` `let_redexes`) lacked `kernel_pool.swap_width(1)`, causing refused best-effort branch equations (e.g. `Nat::le_decb#Inr`) to abort the module's parallel pool and replay serially at width 1. With both fixed, release cold wall-time (`HEATHER_MODULE_WORKERS=1, HEATHER_KERNEL_WORKERS=1`) speeds up across `nat` (**342.7 → 257.6 ms, 1.33×**; **1.39×** with default workers), `list` (**821.7 → 557.0 ms, 1.48×**), `int` (**1208.2 → 914.9 ms, 1.32×**), and `rat` (**12.27 → 9.41 s, 1.30×**), with 0 serial fallbacks on 52/55 stdlib closure modules (`nat` 255/255, `int` 166/166, `bitblast` 178/178, `list` 138/138, `omega` 126/126, `cutsat_cert` 118/118, `rat` 97/97, `dyadic` 86/86). | `crates/elab/src/parallel_theorems.rs`, `crates/elab/src/lifetimes.rs`, `crates/elab/src/declarations.rs`, `crates/cli/tests/library.rs` | Done |
| **A2** | **`--only` demand-cone checking (`3.2`) + Daemon lazy umbrella replay (`1.2`)** | Added `Elaborator::elab_items_on_demand` + `IncrementalDeclProvider::with_skip_names` + `CountingExceptGate`, and extracted shared `plan_lazy_ordinary_umbrella` / `run_lazy_ordinary_umbrella` / `plan_demand_only` / `run_demand_only` helpers across `main.rs` and `daemon.rs`. Release (`--limits dev`) measurements: `nat.hthr --only Nat::add_comm` dropped from **514.9 ms** full cold to **95.4 ms** (`--no-daemon`) / **64.3 ms** (`--daemon`, 4 deps replayed, 1 kernel-checked); `numbers.hthr` (6,379 decls) daemon umbrella client edits in **143.0 ms** (3 decls replayed) and re-checks unchanged in **16.9 ms**. | `crates/elab/src/module_pass.rs`, `crates/cli/src/main.rs`, `crates/cli/src/daemon.rs`, `crates/cli/tests/check_only_demand.rs`, `crates/cli/tests/lazy_umbrella.rs` | Done |
| **A3** | **Semantic unused-import lint & `explain-import`** | Added shared zero-allocation-dedup `ImportUsage` tracker (`ModulePass::import_usage`), `Lint::UnusedImport` (`"unused-import"`, conservative default, mechanical `LintFix`es distinguishing whole imports vs `import m::{a, b}` members, diamond-safe transitive closure, Stage 3 merging, zero findings on failed modules), and `heather explain-import <file> [module] [--json]`. Verified live on `docs/showcase/calc_parser.hthr` (accurately attributing `pair`/`int`/`omega` to mutual `decreases`) and `lib/lang/facts/copy.hthr`. | `issues/lint-unused-imports.md` (closed), `issues/explain-why-an-import-is-needed.md` (closed), `crates/elab/src/import_usage.rs`, `crates/cli/src/explain_import.rs` | Done |

---

## Wave B — Unified Demand-First Cache & `common`-Closure Cycles *(done, 2026-12-13)*

| # | Item | Goal & Results | Tracking / Code | Status |
|---|---|---|---|---|
| **B1** | **Unified demand-first `DeclRecord` cache (`3.1`)** | Unified `.hmi` and `DeclRecordCache` via checksummed 136-byte `CleanModuleStamp` (`clean-*.hsc`) + header-only `has_module_records`, generalized `plan_demand_replay` / `run_demand_replay` across `main.rs` and `daemon.rs`, and added file-stamp-validated resident `hot_demand` in `ResidentState`. Every clean-upstream client (umbrella or direct `import nat;`) now gets declaration-level early cutoff, zero-kernel-check declaration reordering, middle-of-file replay before & after edits, and tactic-only import decoupling (`deferred_tactic_modules`). Release (`--limits dev`) on a direct `import nat;` client (`Nat::add_comm`, over 3,541 warmed stdlib decls): first check **118.9–143.3 ms** (only 6 decls materialized), edit **81.8–91.3 ms** (`--no-daemon`) / **70.1 ms** (`--daemon`, 1 kernel check, 4 replayed), unchanged **29.1–31.5 ms** (`--no-daemon`) / **13.8–15.7 ms** (`--daemon`, resident). | `issues/early-cutoff-registry-and-order-granularity.md`, `crates/cache/src/decl_cache.rs`, `crates/cli/src/semantic.rs`, `crates/cli/src/main.rs`, `crates/cli/src/daemon.rs`, `crates/cli/tests/unified_demand_cache.rs` | Done |
| **B2** | **`common`-closure cycles & `scripts/lib-closures` SCC support (`1.3`)** | Added Tarjan SCC support to `scripts/lib-closures` (matching `loader::tarjan_sccs`), cycle-tolerant `load_cyclic_graph` fallback + verification tests in `crates/cli/tests/lib_closures.rs`, and `module_slice_sccs` hybrid acyclic-prefix + cyclic-SCC elaboration in `crates/elab/tests/support/mod.rs` (`semantic_test_base` and `support::library`). Verified with new cyclic unit/integration tests and `scripts/lib-closures` exit 0. | `issues/theory-modules-after-their-tactics.md`, `scripts/lib-closures`, `crates/cli/tests/lib_closures.rs`, `crates/elab/tests/support/mod.rs` | Done |
| **B3** | **Real stdlib cycle cleanups (`3.5`)** | Audited stdlib split pairs and executed three zero-warning (`--review` clean) real cleanups: (1) new cyclic SCC `lib/std/locale/frame.hthr` ↔ `nucleus.hthr` (`Omega::dn`, `Omega::dn_nucleus` moved back beside `Omega`), (2) analysis cyclic SCC `lib/std/analysis/real/real_fn.hthr` ↔ `sequence.hthr` (`UnifContOn::converges`, `LipschitzOn::converges` moved back beside their types), and (3) moved all 21 misplaced `OrderedField::*` / `LocatedAddGroup::abs_le_*` bound lemmas (`half_add`, `half_pos`, `half_lt`, `below_both`, `shrink`, etc.) out of `real_fn.hthr` (19), `closed_interval.hthr` (1), and `real_fn_limit.hthr` (1) into `lib/std/algebra/field_division.hthr` (`export import field_division;` in `real_fn.hthr`). (`ordered_field ↔ linarith` and `nat ↔ omega` remain optional follow-ups once `common`-closure clients opt into cyclic tactic edges.) | `issues/theory-modules-after-their-tactics.md`, `lib/std/locale/`, `lib/std/analysis/`, `lib/std/algebra/field_division.hthr` | Done |

---

## Wave C — Curated Facades, Scoped Registries & Whole-Library Parallel Saturation *(done, 2026-12-13)*

| # | Item | Goal & Results | Tracking / Code | Status |
|---|---|---|---|---|
| **C1** | **Curated `std` prelude & facade hierarchy (`std-prelude-facade`)** | Added four clash-free, 0-warning (`--review` clean) curated facades inside their organizational folders (preserving flat-stem imports across `lib/`): `lib/std/std.hthr` (`import std;`, 44 modules), `lib/std/data/data.hthr` (`import data;`, pure `lib/std/` collections), `lib/std/analysis/analysis.hthr` (`import analysis;`, over cyclic `real_fn` ↔ `closed_interval` ↔ `sequence` ↔ `supremum` SCC), and `lib/std/locale/locale.hthr` (`import locale;`, over cyclic `frame` ↔ `nucleus` SCC), alongside `lib/_tests/std/facades_tests.hthr` and `crates/cli/tests/std_facades.rs`. Release (`--limits dev --kernel-workers 2`) `import std;` client (using `Nat` + `List` over 44-module / ~4,600-decl warmed closure): cold client **261.1 ms** (`--no-daemon`) / **211.5 ms** (`--daemon`, only 5 decls replayed, 2 kernel-checked), edited client **294.5 ms** / **202.4 ms** (7 replayed, 1 kernel-checked), unchanged **90.3 ms** / **88.9 ms** (0 kernel-checked). (Bulk `lib/` folder move `issues/migrate-lib-to-module-paths.md` stays separate for a quiet merge window.) | `issues/std-prelude-facade.md`, `lib/std/std.hthr`, `lib/std/data/data.hthr`, `lib/std/analysis/analysis.hthr`, `lib/std/locale/locale.hthr`, `crates/cli/tests/std_facades.rs` | Done |
| **C2** | **Scoped / non-transitive ambient registries (`3.4`)** | Added contextual `import M hiding instances;`, `import M hiding designations;`, and `import M hiding (instances, designations);` (combining with `::{…}` and `as alias`, overriding transitive visibility even in diamonds) plus `priv` and `pkg` visibility enforcement on `instance` and `designation` declarations. Upgraded `Traits::instances` and `Traits::designations` to canonically sorted multi-bucket tables with rival ambiguity hints, filtered `DerivedInst` caches and `DemandIndex` closures by visibility, updated `module_image.rs` & `module_delta.rs` replay, and added 9 comprehensive tests in `crates/elab/tests/scoped_registries.rs` + docs in `docs/language/modules-design.md` §3.11. | `crates/syntax/src/parser.rs`, `crates/elab/src/names.rs`, `crates/elab/src/traits.rs`, `crates/elab/src/resolve.rs`, `crates/elab/src/demand_index.rs`, `crates/elab/tests/scoped_registries.rs`, `docs/language/modules-design.md` | Done |
| **C3** | **Whole-library parallel proof saturation (`3.3`)** | Added O(1) `Shared` point-in-time registry snapshots (`traits`, `representations`, `meta_programs`, `interfaces`) on `DeferredLeafTheorem` so Stage 3 workers never observe future `instance`/`designation`/`datarepr`/`evidence`/`interface` items from later in Phase A (eliminating the `bounded::SubNat::of_nat_to_nat` fallback), eliminated deep proof-body AST clones in Phase A, added Longest-Processing-Time-First (LPT) work-stealing scheduling, added `AtomicBool` early abort on non-`Ok` outcomes (cutting `creal.hthr` wasted fallback jobs from 111 to 5), and wired wave-aware `theorem_workers` budgeting (`PreparedModule::with_theorem_workers`) across `semantic.rs`, `main.rs`, `daemon.rs`, and `native.rs`. | `crates/elab/src/parallel_theorems.rs`, `crates/cli/src/semantic.rs`, `crates/cli/src/main.rs`, `crates/cli/src/daemon.rs`, `crates/cli/src/native.rs`, `crates/elab/tests/parallel_theorems.rs` | Done |

---

## Wave D — Relocation Caching, `interface fn` Early Cutoff & Implicit Feature Deps *(in progress, 2026-12-13)*

| # | Item | Goal & Results | Tracking / Code | Status |
|---|---|---|---|---|
| **D1** | **Warm relocation sharing & moved-delta reuse (`warm-replay-relocate-cost`)** | Complete Lever 2 ("move less often") + DAG-memoized pure `ReindexGlobal` / reference collection in `crates/kernel/src/subst.rs` and `crates/cli/src/semantic.rs` so multi-module warm checks avoid redundant relocations across session worlds. | `issues/warm-replay-relocate-cost.md`, `crates/kernel/src/subst.rs`, `crates/cli/src/semantic.rs` | In progress |
| **D2** | **Early cutoff across `interface fn` bodies (`interface-body-early-cutoff`)** | Added drop-safe `withheld::Recording` / `withheld::observe` in `crates/kernel/src/withheld.rs`; recorded glued and `unfolding` interface dependencies across `ItemSlice::glued`, `DeclRecord::glued_deps`, `KernelPool`, Stage 3 parallel theorems, and `KernelGate::accepted` (preserving gluing across verdict-store hits via separate `heather-withheld-check-noglue` / `heather-withheld-check` domains); added interface-opaque Merkle hashing (`materialize_opaque_slots` under `DOMAIN_INTERFACE_OPAQUE`) in `heather-cache`'s `PsiHashIndex` + `DepSlot::observe_body`. Also fixed `host.rs::protocol_abs` demand lookup for `tactic::*` under demand-first checking. Verified with the §8 `twice` probe (open `step` replays across `Zero`-arm edits; closed `refl`, `unfolding twice`, and transitive helper gluing through verdict-store hits all invalidate and re-check). | `issues/interface-body-early-cutoff.md` (closed), `docs/language/interface-definitions-design.md` §8, `crates/kernel/src/withheld.rs`, `crates/elab/src/decl_record.rs`, `crates/cache/src/merkle.rs`, `crates/cache/src/decl_cache.rs` | Done |
| **D3** | **Implicit language-feature module dependencies (`feature-implicit-module-dependencies`)** | Resolve mutual `decreases` `Pair` through `pair::Pair` (already reachable qualified-only via `common.hthr`) instead of bare `Pair`, removing dead-weight `import pair;` boilerplate (e.g. `docs/showcase/calc_parser.hthr`) and auditing remaining feature-level hand-import diagnostics. | `issues/feature-implicit-module-dependencies.md`, `crates/elab/src/measure.rs`, `crates/elab/src/declarations.rs`, `docs/showcase/calc_parser.hthr` | In progress |

---

## Wave E / Backlog — Documented Follow-Up Enhancements

Tracked here for future sessions (ordered loosely by independence and impact; all build cleanly on Waves A–D without architectural rework):

| # | Item | Scope & Notes | Tracking |
|---|---|---|---|
| **E1** | **Dogfood `Lint::UnusedImport` (`--fix`) across `lib/`** | Run `heather check --review --fix` across `lib/std/` and `lib/_tests/` to prune redundant core imports now covered by `common.hthr`, curated facades (`std`/`data`/`analysis`/`locale`), and D3 (`pair::Pair` for mutual `decreases`). | `crates/elab/src/import_usage.rs`, `issues/lint-unused-imports.md` |
| **E2** | **Stage 3 per-theorem serial retry** | For the 3 rare stdlib modules where a single leaf theorem returns `NeedsSerialFallback` (`creal::CReal::bishop_of_same`, `algebra::mconcat_single`, `bounded::NatArith::eq_iff_nat`), retry only that theorem serially after Phase B instead of discarding the whole module's parallel proof work. | `crates/elab/src/parallel_theorems.rs` |
| **E3** | **Test-suite prefix reuse via `DeclRecordCache`** | Reuse warmed `DeclRecord` prefixes across integration tests (`crates/elab/tests/support/mod.rs` / `crates/cli/tests/`) instead of re-elaborating the stdlib/prelude prefix per test case. | `issues/integration-test-prefix-reelaboration.md` |
| **E4** | **Class parent resolution in declaring scope** | Resolve superclass / parent class names in the class's declaring module scope rather than requiring clients to import every transitive parent class's module into bare scope. | `issues/class-parent-names-resolve-in-client-scope.md` |
| **E5** | **Scoped registry polish** | Extend Wave C2 (`import M hiding instances/designations`) with `hiding evidence`, per-class hiding (`import M hiding instances::<Class>`), and `heather explain-import` reporting hidden/selected ambient registry provenance. | `docs/language/modules-design.md` §3.11, `crates/elab/src/names.rs`, `crates/cli/src/explain_import.rs` |
| **E6** | **Type-owned namespaces & expected-type member resolution** | Allow constructors, methods, and associated lemmas to resolve from the expected type's namespace without polluting bare scope or requiring redundant imports. | `issues/type-owned-namespaces.md` |
| **E7** | **Optional `common`-closure tactic cycles** | Now that `scripts/lib-closures` and `semantic_test_base` support Tarjan SCCs (Wave B2), optionally let `ordered_field ↔ linarith` and `nat ↔ omega` invoke tactics directly where proofs benefit. | `issues/theory-modules-after-their-tactics.md` |
| **E8** | **Quiet-window `lib/` folder migration** | Move legacy flat files in `lib/std/` (and `lib/native/`, `lib/c0/`) into hierarchical package directories (`<pkg>.hthr` + `<pkg>/`) during a quiet merge window when sibling branches (`perf-obj`, etc.) are landed. | `issues/migrate-lib-to-module-paths.md`, `docs/language/module-paths-design.md` |

---

## Dependency Graph

```text
Wave A:  [A1 Library Gate + Stage 3 Bench]   [A2 --only Demand Cone + Daemon Lazy Umbrella]   [A3 Unused-Import Lint + explain-import]
                        │                                          │                                           │
                        └──────────────────────────┬───────────────┘                                           │
                                                   ▼                                                           ▼
Wave B:                          [B1 Unified Demand-First DeclRecord Cache]                         [E1 Unused-Import Sweep]
                                                   │
                          ┌────────────────────────┼────────────────────────┐
                          ▼                        ▼                        ▼
                 [B2 lib-closures SCCs]   [C1 std-prelude-facade]   [C2 Scoped Registries] ──▶ [E5 Scoped Registry Polish]
                          │
                          ▼
                 [B3 Stdlib Cycle Cleanups] ──▶ [E7 Optional common-closure tactic cycles]
                                                                            │
Wave C:                                                              [C3 Whole-Library Parallel Proof Saturation] ──▶ [E2 Per-Theorem Serial Retry]
                                                                            │
Wave D:                 [D1 Warm Relocate Reuse]   [D2 Interface Body Early Cutoff]   [D3 Implicit Feature Deps]
                                                                            │
Wave E (independent):   [E3 Test Prefix Reuse]   [E4 Class Parent Scope]   [E6 Type-Owned Namespaces]   [E8 Quiet-Window lib/ Migration]
```
