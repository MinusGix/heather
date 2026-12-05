---
title: Route cold build-images through daemon and prune stale verdict-store identities
status: closed
labels: [performance,testing,cache]
area: infrastructure
created: 2026-12-04
updated: 2026-12-04
---

Two remaining cold-run and long-lived store bottlenecks:

1. Cold `heather check --build-jobs` (`crates/cli/src/main.rs` / `crates/cli/tests/library.rs`) spawns per-module subprocesses that replay their import closures independently (see [[build-children-replay-their-imports]]). When a daemon is available (as during `scripts/test`), routing build-job workers through the resident daemon or sharing an in-process `Hot` world avoids repeating prefix replay across the DAG.
2. `target/cli-check-images/entries-v1.tsv` accumulates historical `SemanticsIdentity` sections indefinitely (growing past 220 MB / 1.5M lines locally), increasing cold read time and disk usage.

## Direction

- Keep `entries-v1.tsv` bounded by pruning old/stale `SemanticsIdentity` sections (keeping the active identity and a small recent window so worktrees/bisects don't thrash) on rewrite/compaction.
- Let `build-jobs` workers reuse the resident daemon / shared `Hot` prefix when available instead of cold-starting a fresh process per module.

## Done when

Stale verdict-store sections are bounded automatically on rewrite, and `build-jobs` reuses resident prefix worlds when running under a daemon.

## Log

- 2026-12-04: Lowered verdict store MAX_KERNELS to 4 and MAX_AGE_SECS to 7 days with automatic needs_prune compaction (shrinking target/cli-check-images/entries-v1.tsv from 220 MB to 87 MB), and refreshed sibling worker journals/compactions between modules in build_worker.
