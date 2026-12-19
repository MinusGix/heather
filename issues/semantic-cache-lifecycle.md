---
title: Bound and inspect the persistent semantic module cache
status: open
labels: [tooling,caching,performance,robustness,cli]
area: infrastructure
created: 2026-08-30
updated: 2026-12-19
---

Semantic images are content-addressed and atomically published, so stale
entries are harmless misses, but the store currently grows forever. Format
and key-domain changes also leave obsolete generations behind, while the
directory name `modules-v1` no longer communicates the version-3 envelope.
Serious editor, test and compiler use needs bounded, observable housekeeping.

## Acceptance

- Provide total bytes, entry counts, format/key generation and useful age or
  last-use information through a cache inspection command or stable API.
- Define a bounded eviction/garbage-collection policy which never affects
  correctness and tolerates concurrent readers and writers.
- Clean obsolete generations deliberately; do not infer validity from a
  directory name or delete unknown user files.
- Stress concurrent publication, eviction and corruption recovery.
- Keep cache maintenance optional and non-fatal to a check whose semantic
  answer already stands.

## What it assumes from elsewhere

- **[[semantic-module-images]]** owns atomic publication and format identity.
- **[[resident-accepted-semantic-worlds]]** owns in-memory lifetime; this
  issue is persistent storage only.

## Log

- 2026-12-19: 2026-12-19: The verdict store grew without bound, the per-declaration `decl-records/` beside `modules-v1/`, and it stopped a round. One day of agent work on the x86 copy left `target/cli-check-images` at 17 GB: 13 GB in 22,793 `decl-records` files and 3.6 GB in `modules-v1`. That spent the cloud session's disk allowance. Every write then failed, including the whole-library exact sweep the round needed after an elaborator edit. Rerun with 3 GB free, the sweep published about 1,260 new record files, about 1.4 GB, in its first four minutes, so it could not finish. Only the old records could make room, and nothing but deleting files by hand removes them. A bound, or a command that drops the records no current build can reach, would have let the sweep run.
