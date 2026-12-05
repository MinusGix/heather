---
title: Share content-addressed hot prefix snapshots across cache scopes in daemon
status: closed
labels: [performance,testing,cache]
area: infrastructure
created: 2026-12-04
updated: 2026-12-04
---

After adding the suite-scoped daemon (`aa168ef68`), `crates/cli/tests/check.rs` is the #2 slowest target in the full suite (49s in suite, 19s isolated), dominated by tests that create fresh temporary `--cache-dir` directories and import `lib/std` (`a_prefix_generator_sees_an_edited_sibling_it_reads` 18s, `only_elaborates_the_named_declarations_over_a_replayed_prefix` 14s).

Because `ResidentState::hot_by_scope` in `crates/cli/src/daemon.rs` keys `Hot` worlds strictly by `cache_scope`, every temp `--cache-dir` misses the daemon's already-checked `std` prefix and cold-elaborates `logic`, `nat`, `list`, `option`, `string`, and `tactic` from scratch.

## Direction

Allow resident daemon workers to reuse immutable, content-addressed `Hot` snapshots of unchanged imported modules across cache scopes (keyed by module name, content hash, dependency hashes, and `ImageFreshness`), while preserving exact per-scope disk cache semantics (e.g., still writing images/verdicts to the requested `--cache-dir`, and never fabricating a warm `(cache)` summary hit for a module whose target `--cache-dir` does not hold its image).

## Done when

`crates/cli/tests/check.rs` no longer cold-elaborates `lib/std` per temp `--cache-dir`, cutting its isolated wall time significantly with all 44 tests passing.

## Log

- 2026-12-04: Added SharedDeltaCache (content-addressed, single-flight cross-scope delta reuse + read-only exact-build fallback stores) in crates/cli/src/semantic.rs and wired into daemon.rs; check.rs dropped from 49.3s to 11.5s in full scripts/test with all 44 tests passing.
