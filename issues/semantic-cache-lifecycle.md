---
title: The cache only grows
status: open
labels: [tooling, caching, performance, robustness, cli, lost-in-cutover]
area: infrastructure
created: 2026-08-30
updated: 2026-12-24
milestone: [none]
---

Each edit of a file leaves one more checked module in the cache directory:

```text
$ heather check --cache .cache a.hthr      # after each of six edits
$ ls .cache/segments | wc -l
6
$ heather gc .cache
reclaimed 0 files, 0 bytes
```

Only the newest of the six is used: `.cache/receipts` has one receipt for the module, and it names one segment.

Nothing deletes the others. `heather gc .cache` removes only the small files that describe registries (`.k1r`), and
asks you to stop every program that uses the cache first. After a new version of the checker all
old files are dead weight. The old command had `heather cache status` (size, number of entries, age) and
`heather cache prune --max-size 2G --max-age-days 14`, which could run beside other checks.

## Wanted

- The first step is small: `heather gc` removes segments that no receipt names.
- Then it removes checked modules that are still named, too: those written by another version of the checker, then the ones unused for longest
  until the directory is below a size, with a default size.
- It can run while others check. A file that disappears is checked again, and nobody gets an error.
- It says what it removed. With `--dry-run` it only says so.
- It leaves files that it didn't write.
- A project's own cache is kept small without a command, for example after a check that added a lot.

Code: `crates/k1-modules/src/storage.rs` (`prune_registry_sidecars`), `crates/k1-store`. A test should run removal, two checks and a damaged file at once.

The old cache kept itself under 4 GiB without a command and looked at most every two minutes. One cache for all projects isn't wanted now (Minus, 2026-12-23).

The text before the move to K1: `git show legacy-final-2026-12:issues/semantic-cache-lifecycle.md`.
