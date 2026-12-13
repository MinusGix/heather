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

## Wave C — Curated Facades, Scoped Registries & Whole-Library Parallel Saturation *(next)*

| # | Item | Goal & Why Here | Tracking / Code | Status |
|---|---|---|---|---|
| **C1** | **Curated `std` prelude & facade hierarchy (`std-prelude-facade`)** | Curate coarse packaged facades (`import std;`, `import algebra;`, `import tactics;`, `import numbers;`) now that B1 makes unused declarations near-free, plus migrate `lib/` folders to `<pkg>.hthr` + `<pkg>/` paths in a quiet merge window. | `issues/std-prelude-facade.md`, `issues/migrate-lib-to-module-paths.md` | Planned |
| **C2** | **Scoped / non-transitive ambient registries (`3.4`)** | Add opt-in registry scoping controls (e.g. `import M hiding instances` / `export instance` / non-transitive registry policy experiments) directly on top of `DemandIndex`'s `direct_imports` vs `ordinary_closure` vs `tactic_closure` separation. | `crates/elab/src/demand_index.rs`, `docs/language/package-order-independence-design.md` §5 | Planned |
| **C3** | **Whole-library parallel proof saturation (`3.3`)** | Build on the Wave B Stage 3 fixes (`bb5ac793a`): add per-theorem serial retry for the rare single-theorem `hit_demand` / `pending_derived` fallbacks (only 3/55 stdlib closure modules: `creal::CReal::bishop_of_same`, `bounded::SubNat::of_nat_to_nat`, `algebra::mconcat_single`), divide `theorem_workers` by active module-wave width in `main.rs` to prevent CPU oversubscription on wide DAGs, and profile remaining slowest single-file long poles (`swiss_table.hthr`, `float_arith.hthr`, `cutsat_native.hthr`). | `crates/elab/src/parallel_theorems.rs`, `docs/language/package-order-independence-design.md` §9 Stage 3 | In progress (clone + speculative gating landed) |

---

## Dependency Graph

```text
Wave A:  [A1 Library Gate + Stage 3 Bench]   [A2 --only Demand Cone + Daemon Lazy Umbrella]   [A3 Unused-Import Lint + explain-import]
                        │                                          │                                           │
                        └──────────────────────────┬───────────────┘                                           │
                                                   ▼                                                           ▼
Wave B:                          [B1 Unified Demand-First DeclRecord Cache]                         (clean unused imports across lib/)
                                                   │
                          ┌────────────────────────┼────────────────────────┐
                          ▼                        ▼                        ▼
                 [B2 lib-closures SCCs]   [C1 std-prelude-facade]   [C2 Scoped Registries]
                          │
                          ▼
                 [B3 Stdlib Cycle Cleanups: ordered_field ↔ linarith, nat ↔ omega/algebra]
                                                                            │
Wave C:                                                              [C3 Whole-Library Parallel Proof Saturation]
```
