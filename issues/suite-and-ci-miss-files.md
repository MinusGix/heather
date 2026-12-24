---
title: Changes that the test run and CI don't look at
status: open
labels: [lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A change to `examples/first-steps` or `scripts/run-test-binaries` starts no run on GitHub, though `scripts/test` tests both.

**`.github/workflows/web.yml`** runs `scripts/test` on master when a file from a list changes. Missing from the list: `examples/**`,
`book/**`, `docs/**`, `README.md`, `scripts/run-test-binaries`, `scripts/test-run-test-binaries.py`, `scripts/capped` and `web/worlds`' test, which is
under `crates`. Leaving out the list, with an exception for `issues/` and `work/`, is simpler. The job
`page` never runs: it waits for `crates/web/Cargo.toml`, which is gone ([[wasm-build]]). The file's name is about the page, too.

**`scripts/test`** doesn't run any more:
- `scripts/test-sentinel.py`, whose 14 tests pass today;
- the check that the editors' grammars know all words ([[tree-sitter-grammar-drift]]);
- a check for library files that nothing imports;
- `heather fmt --check` outside `lib`. 4 files of `examples/first-steps` need formatting, one in `book` and `web/worlds/propositions.hthr`, and
  visitors read those. So do about 220 in `crates`, nearly all in `crates/k1-corpus`, which may stay as they are.

It also checks `lib/c0`, `lib/k1` and `lib/x86` from one entry file each. Every file there is reached today, but a new one that nobody
imports would never be checked.

## Done when

An unformatted example, a new file in `lib/x86` that nothing imports, and a broken test for the nightly job each make a run fail, and a change to
any file that `scripts/test` reads starts one.
