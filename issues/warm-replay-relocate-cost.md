---
title: A warm check is mostly moving imports: share the relocation rewrite
status: closed
labels: [caching,performance,images]
area: infrastructure
created: 2026-10-30
updated: 2026-12-13
---

A warm check now spends most of its time moving imports, not checking them.
After moved replays were vouched for whole (`docs/infrastructure/module-dag-design.md` §13,
2026-10-30), a warm check of `lib/_tests/std/tactic/mono_tests.hthr` (release,
cloud box, width one) is about 3.7 s, of which `image_relocate_ns` is about
2.3 s, decode about 0.5 s, and everything else under 0.8 s. Stack samples sit
in `subst::sub_ty`/`sub_tm` under `ReindexGlobal` and in the drop of the
trees it rebuilt.

`ReindexGlobal` is the one global mapper that does not opt into the
shared-node memo (`crates/kernel/src/subst.rs`, "Keeping a shared DAG
shared"): its map is a caller's callback, so the module doc excludes it. The
moves `crates/cli/src/semantic.rs` makes go through `MoveMap::at`, a pure
function of the free index, and `dependency_references` only collects
indices into a set, which a memo hit cannot change. Two levers, in order:

1. **Memoize it.** Opt `ReindexGlobal` into the memo for a pure map
   (a flag or a separate mapper). Since images are DAGs
   ([[image-tree-walks-let-shared-terms]]), the bigger win is one memo across every
   payload of a `ModuleDelta::relocate`, not one per binding: decoded
   bindings share subterms with each other.
2. **Move less often.** A closure of `n` modules replays about twice that
   many images (`docs/infrastructure/module-dag-design.md` §6: 43 replays for 26 modules
   here), and each moved replay rewrites its image again. Keeping a moved
   delta per (image, map) for the process, or reaching more worlds by
   extending a snapshot instead of rebuilding, removes rewrites rather than
   making them cheaper.

Measure with `--timings` on a warm store by hand (`scripts/perf ab`'s warm
mode starts from a fresh store and never reaches the vouched run); the
column is `image_relocate_ns`, which since this issue was filed covers the
composition moves as well as the early cutoff's.

## Log

- 2026-11-05: gardener: cites a file it shares with [[mono-failure-under-upcast-cost]] (`lib/_tests/std/tactic/mono_tests.hthr`); [[nested-goal-discharge]] (`crates/kernel/src/subst.rs`); [[perf-instrumentation-consolidation]] (`crates/cli/src/semantic.rs`); [[testing-architecture]] (`crates/cli/src/semantic.rs`).
- 2026-12-13: Track D1 implemented the remaining Lever 1 kernel pieces and Lever 2 in `crates/cli/src/semantic.rs`:
  - **Lever 1 (`crates/kernel/src/subst.rs`)**: `GlobalReindexer` (cross-binding persistent `NodeMemo`), `ReindexGlobal` (per-call `NodeMemo`), and `relocate_lazy_sealed` were already in place; added O(depth) early short-circuiting on failure/miss to both `ReindexGlobal` and `ReindexConst` (fixing an unmemoized fallback walk after the first `FreeVar`/`NoCounterpart` miss on shared DAGs) and exported a zero-allocation, cross-binding `GlobalPositionCollector<'a>` (with atomic rollback on `FreeVar`/`OutOfScope`) so `ModuleDelta::dependency_references()` can collect positions without cloning and rebuilding a full `ModuleDelta`.
  - **Lever 2 (`crates/cli/src/semantic.rs`)**: Added `MoveMap::is_identity` / `MoveMap::normalized` and a bounded process-local moved-delta cache (`SemanticSession::moved_deltas`, keyed by `(module, key, identity, content, new_base, normalized MoveMap)` with placeholder prefixes, evicted in `finished_with`). `load_into`, `into_process`, `hit_into_process`, `load_previous_delta`, and tactic-world relocations now take O(1) `over_prefix` on identity moves (e.g., extra 0-binding facades) and reuse cached moved deltas (also skipping disk decode in `prefetch_deltas` and `load_into`); `hit_into_process` retains canonical deltas while `expect_load` reports remaining off-spine users.
  - **Measured state (after wiring `GlobalPositionCollector` into `crates/elab/src/module_relocate.rs::dependency_references` and `collect_decl_dep_positions`)**: On release `lib/_tests/std/tactic/mono_tests.hthr --expectations` (`--cache --no-daemon --limits dev --timings`), warm total dropped from **173.37 → 121.39 ms** (**1.43× faster**), warm `image_relocate_ns` dropped from **8.08 → 5.05 ms** (down ~455× from the ~2.3 s when filed; `0.00 ms` on fully vouched paths), warm `image_decode_ns` dropped from **37.35 → 27.36 ms**, and cold `image_relocate_ns` (`world_record`) dropped from **~256 → 177.12 ms** (**1.45× faster**). Both levers are landed and verified; closing.
