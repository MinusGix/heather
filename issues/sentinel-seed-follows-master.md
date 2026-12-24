---
title: The nightly check of master still calls the old toolchain
status: open
labels: [performance, testing, cache, lost-in-cutover]
area: infrastructure
created: 2026-11-13
updated: 2026-12-24
milestone: [none]
---

`scripts/sentinel` runs every test on a new master commit, looks for the commit that broke one,
and writes the result to the branch `claude/sentinel-status`, which `scripts/master-status` shows. Since the
move to K1 it can't finish:

- `relocation_audit` builds `heather-cli`, a crate that no longer exists, and calls `check` with
  `--limits` and `--cache-dir`, which the new command doesn't have. It also reads
  `crates/cache/src/module_image.rs`.
- The search for the first bad commit stops when an older commit lacks a crate that it wants to test
  (`FileNotFoundError: crates/k1-owned/Cargo.toml` in the status of 2026-12-23: `1075 passed, 11 failed`).

The last green commit it recorded is from 2026-12-19. Until it works, a break on master is found by whoever trips over it.

## Wanted

- Remove the relocation audit. A checked module can be tested against the current cache instead: the same library with an
  empty cache and with a filled one gives the same result.
- A crate or test that is missing in an older commit counts as "not there", and the search goes on. Each
  failing test gets its own result, also when the search for another one fails.
- Drop the part that prepares a store of checked modules for new machines. The library checks from nothing in a few seconds.
- A run that is cut off (the limit for background jobs was two hours) says so in the status, rather than leaving the
  last one standing.

Other scripts with the same trouble: [[k1-legacy-scripts]].

## Done when

`origin/claude/sentinel-status` shows a finished run of the newest master, and a test that is broken on purpose on a
branch is traced to its commit.

The text before the move to K1: `git show legacy-final-2026-12:issues/sentinel-seed-follows-master.md`.

## Log

- 2026-12-24: `scripts/sentinel` is written anew and is on master. It has no relocation audit and no store of checked modules, counts a
  missing crate or test as "not there", and gives each failing test its own answer. A run that is cut off says `running`
  or names the step. `scripts/test-sentinel.py` breaks a test on purpose in a small repository and finds the commit.
  On 98e997a14 it finished in 11 minutes: 1163 passed, 0 failed. Close this when such a record is published.
