---
title: Key on-disk semantic module images on review_lints (or skip replay under --review)
status: closed
labels: [cache,lint,tooling]
area: infrastructure
created: 2026-12-08
updated: 2026-12-24
---

`HotKey` and `SharedDeltaKey` in `crates/cli/src/semantic.rs` include `review_lints: bool`, but the on-disk `ModuleCacheKey` (`crates/cache/src/module_image.rs`) does not.

As a result, mixing cached ordinary checks and `--review` checks against the same cache directory has two asymmetries:

1. A module first cached without `--review` replays silently under a later `heather check --cache --review <file>`, hiding all review-only lint findings (`redundant-match-motive`, `recursion-meaning`, `j-rewrite`, `redundant-cong-fn`) on that module.
2. A module first cached *with* `--review` stores review-only warnings in its on-disk image; without a client-side filter, a later non-`--review` run replays those review warnings. (`crates/cli/src/main.rs` now filters `Lint::is_review_only()` when `!opts.review`, closing symptom 2, while symptom 1 remains.)

## Done when

Running `heather check --cache --review <file>` after a warm non-`--review` cache still runs review lints on `<file>` (either by keying on-disk images on `review_lints`, storing a review flag in the image header and bypassing replay when `--review` asks for review lints on a non-review image, or skipping image replay for target modules under `--review`).

## What it assumes from elsewhere

- **[[semantic-module-images]]** owns the on-disk `.hmi` header and key format.
- **[[lint-review-only-mode]]** owns the review-only lint set.

## Log

- 2026-12-08: Added `SemanticSession::with_force_fresh` (`crates/cli/src/semantic.rs`) and wired `crates/cli/src/main.rs` to force-elaborate the target module under `--review` (while keeping cached image replay for all imported dependencies), alongside the `!opts.review` client-side filter for review-only warnings. Target-file `--cache --review` and `--cache --review --fix` now always run review probes on the target file even over a warm non-`--review` cache. (Imported dependency review warnings still reflect whatever mode cached them until `.hmi` keys or headers carry `review_lints`.)
- 2026-12-24: Closed: merged into [[module-interface-schema-hardening]]. There are no lints to hide; the rule is that every setting is in the key
