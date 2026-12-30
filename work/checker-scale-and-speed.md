---
title: Speed up checking 100×–1000× via unified data design and fast scaling microbenchmarks
reviewed: 2026-12-30
---
## Done when
Checking the full library (`lib/`, 1,866 files / 28.3 MB) runs in seconds rather than ~734 CPU-seconds, warm and incremental edits stay sub-second, `let`-chain exponential blowups and accidental unary `Nat` countdowns are structurally prevented (with loud diagnostics whenever unary reduction occurs), and every architectural layer is guarded by a sub-10-second scaling and cost-per-unit microbenchmark suite.

## Evidence
- **Baseline full-library profile** (`target/library-profile.json`, 1,866 files, 593,512 lines, 28.32 MB): parsing takes **1.68 CPU-s** while full checking takes **733.62 CPU-s** (436× slower than parsing; ~12.5 ms/decl; 187.6 s wall on 4 cores; ~415 MB cache / ~4,500 files per checker version).
- **Five measured buckets**:
  1. Per-module cache & import churn: **161.8 s (22.1%)** flat across all modules (`write cache` 60.9 s, `load imports` 48.1 s, `plan imports` 16.5 s, `kernel imports` 12.3 s, `compare imports` 9.8 s, `index imports` 9.6 s).
  2. Three-world representation boundary (`solve::Arena` vs `k1_arena::Arena` vs `k1::Expr`/`k1::Draft`): **52.2 s (7.1%)** direct (`copy for tactics` 27.0 s, `export` 25.2 s) plus duplicate evaluators.
  3. Concentrated tactic blowups: **204.8 s (27.9%)** (`omega` 126.9 s—~63 s from unary `ElimNat` countdown in `facts.rs` alone, led by `Automaton::number_of_sign` at 40.9 s; `ground` 44.0 s; `read` 18.7 s).
  4. Kernel evaluation & checking: **188.5 s (25.7%)** (`kernel declarations` 152.9 s, `kernel questions` 35.6 s; `kernel/closed bitvec loop` = 3.9 µs/iter in NbE).
  5. Elaborator per-decl floor: **126.3 s (17.2%)** (1.95 ms/decl average vs 9.2 µs/decl for plain defs; `ifs with mut + word` = 772 µs/if, `rw below binder` = 4.0 ms/conj, `positivity quotients` = 3.4 ms/div).
- **Phase 0 landed (fast scaling & cost-per-unit microbenchmark suite)** in [crates/k1-bench](../crates/k1-bench/README.md) (`micro.rs`, `scale.rs`, `--suite`, `--table`, `--limit`, warm `target/k1-cache` via `Opened::extend`):
  - Runs all 32 benchmarks (`9 micro + 19 scale + 4 projects`) in **~8.4 s** wall time (0.12 s stdlib load) and automatically flags `dag/omega let-chain` (slope **7.51**, `EXP`), `dag/elab let-chain with proofs` (slope **2.23**, `QUAD`), `omega/bv resize unary cliff` (`25 ms/bit` at `w=8`, `30.4 s` at `w=64`), `copy for tactics` (44–60% of `ground`/`omega` work), `proj/chain` (68.3% plumbing), `tactics/bv_decide carries` (4.7 KB/bit), and `micro/k1-arena unary ElimNat` (1.59 µs/step).
- **Phase 1 landed (`omega` DAG safety, unary `ElimNat` guards + warning tripwire, `evaluate_nat`, relevance slicing)**:
  - Full library (`scripts/test --library`, 1,866 files / 58,492 declarations + 70 tests, cold): `omega` CPU dropped **126.9 s → 54.09 s (-72.8 s, 2.35× faster)**; total CPU **733.6 s → 684.0 s**; longest import chain **~126 s → 85.5 s**.
  - Worst real-world cliffs eliminated: `Automaton::number_of_sign` (`lib/heather/syntax/letters_right.hthr`) **38.77 s → 84.7 ms (458×)** (`letters_right` module **~39.5 s → 0.90 s**); `not_at_frontier_skip_zero` (`lib/std/memory/memory/growing/right.hthr`) **6.60 s / 80M k_steps → <10 ms (>600×)**; `out_of_room_skip_zero` **7.22 s / 90M k_steps → 45.3 ms / 41.6k k_steps (160×)** (`growing/right` module **7.54 s → 0.91 s**).
  - Scaling scoreboard: `dag/omega let-chain` (`n=14` 237.2 ms / slope **7.51** `EXP` → `n=20` 21.2 ms / slope **0.79**), `omega/bv resize unary cliff` (`w=8` 200.1 ms / `25 ms/bit` `QUAD` → `w=20` 55.2 ms / `2.76 ms/bit` slope **0.06**), `micro/k1-omega shared DAG` (`CLIFF` at 32 → `OK` at 64, 1.6 ms, slope **0.98**), `omega/irrelevant hyps` (`OK`), `omega/after sequential loops` (`OK`); zero `EXP` flags remaining.
  - Loud unary-reduction tripwire (`k1-arena::unary_nat_steps`, `HEATHER_WARN_UNARY` default 10,000 on entry modules, `HEATHER_DENY_UNARY=1`) immediately surfaced major remaining kernel unary hotspots: **~872k–882k unary steps each** across 6 `native::examples::*` declarations (5.3M steps on `2^63 - 1`) and **~333k steps** in `std::text::utf8`.
- Full data-design blueprint (concrete struct layouts, DAG/unary guards, Rust-vs-Heather bytecode VM feasibility, and phased plan) lives in [performance-architecture.md](../docs/performance-architecture.md).

## Remaining
- **Phase 2 (Pillar 1 — Module & cache unification)**: move from per-module local slot renumbering to global `GlobalId(ModId, LocalId)`, shared read-only `World` (`Arc<CheckedModule>`), layered `RegistryDelta` views, and a zero-remap slab pack cache ([[importers-open-to-see-that-nothing-changed]], [[declaration-slice-replay]]).
- **Phase 3 (Pillar 2 — Unified `u32` `TermStore`)**: share one interned `TermStore` across elaborator, tactics, and `k1-arena`, retire `k1::Draft`/`k1::Expr` from live checking, and standardize intrinsic `visit_dag`/`rewrite_dag` + `EpochMap` passes.
- **Phase 4 (Pillar 4 — Bytecode VM & certificate compaction)**: add a compact safe-Rust bytecode VM in `k1-arena` (differentially verified by `Arena::doubts`), compact `bv_decide`/`omega` proof certificates ([[bv-decide-literal-cost]]), and clear the `native::examples::*` / `std::text::utf8` unary hotspots surfaced by Phase 1.
- **Phase 5 (Pillar 5 — Elaborator simplification)**: SSA `mut`/`if` lowering, cached instance synthesis + compact trie, bottom-up DAG `rw`/`positivity`, and reusable per-decl scratch arenas.
- **Phase 6 (Self-hosted verified VM)**: formalize and prove the bytecode compiler + VM in Heather (`lib/k1/vm/`) and compile it via `lib/native`.

## Migration
- [x] Phase 0: Fast scaling & cost-per-unit microbenchmark suite (`micro`, `scale`, `projects`) and architecture blueprint ([performance-architecture.md](../docs/performance-architecture.md))
- [x] Phase 1: `omega` DAG memoization, unary `ElimNat` elimination + `evaluate_nat` + loud warning tripwire, relevance slicing
- [ ] Phase 2: Global `GlobalId(ModId, LocalId)` + shared read-only `World` + zero-remap slab cache
- [ ] Phase 3: Unified `u32` `TermStore` retiring `k1::Draft`/`k1::Expr` from live checking + intrinsic DAG combinators
- [ ] Phase 4: Safe-Rust bytecode VM in `k1-arena` (with `Arena::doubts` differential check) + `bv_decide`/`omega` certificate compaction
- [ ] Phase 5: Elaborator simplification (SSA `mut`/`if`, instance memoization, bottom-up DAG `rw`/`positivity`, scratch reuse)
- [ ] Phase 6: Verified bytecode VM in Heather (`lib/k1/vm/`) compiled via `lib/native`

## Resume
Run the 8-second scoreboard (`cargo build --release -p heather-k1-bench && MEMORY_GIB=16 CPU_SECONDS=120 scripts/capped target/release/heather-k1-bench --suite micro,scale,projects --table --limit 150`), then start **Phase 2 (Pillar 1 — Global `GlobalId` + shared `World` + slab cache)** in `crates/k1-modules/` and `crates/k1-arena/` (or optionally clear the `native::examples::*` / `std::text::utf8` unary hotspots surfaced by `HEATHER_WARN_UNARY`).

## Handoff
- Earlier iteration wins (`perf/iteration-and-checker-speed`: `Facts` transfer, `k1-modules` skip/pack tuning, `def_eq_dag` ABA fix, dev/test profile tuning) already landed on `master` through `45166a90`.
- Phase 0 (`7a87f8c2`, `2756f9f0`) and Phase 1 landed on `perf/scale-bench-and-arch`.
- Architecture details, struct sketches, Rust-vs-Heather bytecode VM feasibility, and full baseline tables are in [performance-architecture.md](../docs/performance-architecture.md).
- Keep `crates/k1` untouched as the small offline auditor (`heather replay`), and update [trust-base.md](../docs/trust-base.md) alongside any kernel shortcut or cache-format change.
