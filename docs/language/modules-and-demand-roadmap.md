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

## Wave A — Correctness Baseline + Immediate Dev-Loop Wins *(in progress)*

| # | Item | Goal & Why Now | Tracking / Code | Status |
|---|---|---|---|---|
| **A1** | **Full library gate sweep & Stage 3 benchmark** | Run the full ~300-file library gate under `HEATHER_THEOREM_WORKERS=4`, fix any remaining demand-order edge cases across `lib/std`/`lib/native`/`lib/lang`/`lib/c0`, and measure real Stage 3 wall-time speedup on theorem-heavy modules (`nat`, `rat`, `swiss_table`). Priority #1 correctness truth test before widening demand caching. | `crates/elab/src/parallel_theorems.rs`, `crates/cli/tests/library.rs` | In progress |
| **A2** | **`--only` demand-cone checking (`3.2`) + Daemon lazy umbrella replay (`1.2`)** | (1) Route `heather check --only <decl> <file>` through `Elaborator::elab_items_on_demand` + `DeclRecordCache` so checking one edited theorem in a 2,500-line file only materializes its transitive demand cone (~50–100ms instead of checking/replaying 400 unrelated theorems). (2) Bring automatic lazy ordinary umbrella replay to `crates/cli/src/daemon.rs` so resident daemon / editor checks get the same 9-decl umbrella edit speed as `--no-daemon`. | `crates/elab/src/module_pass.rs`, `crates/cli/src/main.rs`, `crates/cli/src/daemon.rs`, `crates/cache/src/decl_cache.rs` | In progress |
| **A3** | **Semantic unused-import lint & `explain-import`** | Record one module-finalization semantic import-contribution table (bare/qualified names, constructors, instances, inherited class evidence, designations, `registered(T)`, tactics/generators, re-exports, feature-required modules like mutual `decreases` → `pair`/`int`/`omega`). Read backwards for a zero-false-positive unused-import lint (distinguishing unused whole imports vs unused members of `import m::{a, b}`, with `LintFix`es) and forwards for `heather explain-import <file> [mod]`. | `issues/lint-unused-imports.md`, `issues/explain-why-an-import-is-needed.md` | In progress |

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
