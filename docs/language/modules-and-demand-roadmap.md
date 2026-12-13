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
| **A1** | **Full library gate sweep & Stage 3 benchmark** | Ran the ~460-module library gate under `HEATHER_THEOREM_WORKERS=4` and resolved all 5 real compiler edge cases uncovered: `ring.rs` demand-on-miss for `CommRingOfInt` (`creal.hthr`), `dispatch/member.rs` paused closure-member rival probe (`copy.hthr`), `mutual_rec.rs` inductive-family scoping on `Dot` edges (`mutual_member_tests.hthr`), `inductive.rs` post-commit demand suspension for `register_gen_defs` (`bounded_list.hthr`), and `psi_limit` filtering in `resolve()` / `key_of_kinds()`'s `#`-bypass (fixing Stage 3 worker panics on `simp_tests.hthr`), plus 4 legacy order-dependent test/helper cleanups (`solver_induct`, `simp_tests`, `class_out_params_tests`, `registered_value_tests`). Benchmark finding for C3: `rat.hthr` cold check runs 11.97s (`w=1`) vs 12.79s (`w=4`) because whole-module `serially()` fallback triggers whenever a single deferred theorem hits a forward demand — switching C3 to per-theorem serial retry will unlock full multi-core speedup on mixed files. | `crates/elab/src/parallel_theorems.rs`, `crates/cli/tests/library.rs` | Done |
| **A2** | **`--only` demand-cone checking (`3.2`) + Daemon lazy umbrella replay (`1.2`)** | Added `Elaborator::elab_items_on_demand` + `IncrementalDeclProvider::with_skip_names` + `CountingExceptGate`, and extracted shared `plan_lazy_ordinary_umbrella` / `run_lazy_ordinary_umbrella` / `plan_demand_only` / `run_demand_only` helpers across `main.rs` and `daemon.rs`. Release (`--limits dev`) measurements: `nat.hthr --only Nat::add_comm` dropped from **514.9 ms** full cold to **95.4 ms** (`--no-daemon`) / **64.3 ms** (`--daemon`, 4 deps replayed, 1 kernel-checked); `numbers.hthr` (6,379 decls) daemon umbrella client edits in **143.0 ms** (3 decls replayed) and re-checks unchanged in **16.9 ms**. | `crates/elab/src/module_pass.rs`, `crates/cli/src/main.rs`, `crates/cli/src/daemon.rs`, `crates/cli/tests/check_only_demand.rs`, `crates/cli/tests/lazy_umbrella.rs` | Done |
| **A3** | **Semantic unused-import lint & `explain-import`** | Added shared zero-allocation-dedup `ImportUsage` tracker (`ModulePass::import_usage`), `Lint::UnusedImport` (`"unused-import"`, conservative default, mechanical `LintFix`es distinguishing whole imports vs `import m::{a, b}` members, diamond-safe transitive closure, Stage 3 merging, zero findings on failed modules), and `heather explain-import <file> [module] [--json]`. Verified live on `docs/showcase/calc_parser.hthr` (accurately attributing `pair`/`int`/`omega` to mutual `decreases`) and `lib/lang/facts/copy.hthr`. | `issues/lint-unused-imports.md` (closed), `issues/explain-why-an-import-is-needed.md` (closed), `crates/elab/src/import_usage.rs`, `crates/cli/src/explain_import.rs` | Done |

---

## Wave B — Unified Demand-First Cache & `common`-Closure Cycles *(next)*

| # | Item | Goal & Why Here | Tracking / Code | Status |
|---|---|---|---|---|
| **B1** | **Unified demand-first `DeclRecord` cache (`3.1`)** | Unify `.hmi` and `DeclRecordCache` into one cache model so *every* module (acyclic or cyclic, umbrella or leaf) gets declaration-level early cutoff, zero-cost declaration reordering, and demand-only replay (`import nat;` for `Nat::add_comm` replays only `Nat`, `Nat::add`, `Nat::add_comm`). Also decouple cached upstream `import … for tactics;` edges from downstream clients' ordinary graphs so tactic cycles never leak into clients. | `issues/early-cutoff-registry-and-order-granularity.md`, `issues/warm-path-rewalks-unchanged-declarations.md`, `crates/cache/src/decl_cache.rs` | Planned |
| **B2** | **`common`-closure cycles & `scripts/lib-closures` SCC support (`1.3`)** | Teach `scripts/lib-closures` and `crates/elab/tests/support` (`semantic_test_base`) to handle cyclic SCCs cleanly so modules inside `common`'s closure (`nat`, `int`, `ordered_field`, `semiring`, `list`) can mutually import tactics/theories without breaking flat `include_str!` tests or regressing warm `common` clients (enabled cleanly by B1). | `issues/theory-modules-after-their-tactics.md`, `scripts/lib-closures` | Planned |
| **B3** | **Real stdlib cycle cleanups (`3.5`)** | Move misplaced lemmas back to the types they belong to now that file order doesn't force splits: `OrderedField::half` / `below_both` / `shrink` from `real_fn.hthr` → `ordered_field.hthr` (with `import linarith for tactics;`), `instance Cmp<Nat>` / `omega`-proved lemmas in `nat.hthr`, and any split `analysis/` / `data/` / `parser/` / `native/` pairs. | `issues/theory-modules-after-their-tactics.md`, `lib/std/` | Planned |

---

## Wave C — Curated Facades, Scoped Registries & Whole-Library Parallel Saturation

| # | Item | Goal & Why Here | Tracking / Code | Status |
|---|---|---|---|---|
| **C1** | **Curated `std` prelude & facade hierarchy (`std-prelude-facade`)** | Curate coarse packaged facades (`import std;`, `import algebra;`, `import tactics;`, `import numbers;`) once B1 makes unused declarations near-free, plus migrate `lib/` folders to `<pkg>.hthr` + `<pkg>/` paths in a quiet merge window. | `issues/std-prelude-facade.md`, `issues/migrate-lib-to-module-paths.md` | Planned |
| **C2** | **Scoped / non-transitive ambient registries (`3.4`)** | Add opt-in registry scoping controls (e.g. `import M hiding instances` / `export instance` / non-transitive registry policy experiments) directly on top of `DemandIndex`'s `direct_imports` vs `ordinary_closure` vs `tactic_closure` separation. | `crates/elab/src/demand_index.rs`, `docs/language/package-order-independence-design.md` §5 | Planned |
| **C3** | **Whole-library parallel proof saturation (`3.3`)** | Profile the slowest single-file long poles on the full library gate (`swiss_table.hthr`, `rat.hthr`, `float_arith.hthr`, `cutsat_native.hthr`) under Stage 3, widen leaf-theorem eligibility where safe (e.g., reducing serial fallbacks), and evaluate parallelizing independent non-leaf `fn`s/groups only if profiling shows the spine is still a bottleneck. | `crates/elab/src/parallel_theorems.rs`, `docs/language/package-order-independence-design.md` §9 Stage 3 | Planned |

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
