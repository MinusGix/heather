---
title: Changes that the test run and CI don't look at
status: open
labels: [lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

GitHub's part is done: `.github/workflows/web.yml` has no list of files any more, and runs `scripts/test` after every push
to `master` that changes more than `issues/` and `work/`.

**`scripts/test`** doesn't run any more:
- the check that the editors' grammars know all words ([[tree-sitter-grammar-drift]]);
- a check for library files that nothing imports;
- `heather fmt --check` outside `lib`. 4 files of `examples/first-steps` need formatting, one in `book` and `web/worlds/propositions.hthr`, and
  visitors read those. So do about 220 in `crates`, nearly all in `crates/k1-corpus`, which may stay as they are.

It also checks `lib/c0`, `lib/k1` and `lib/x86` from one entry file each. Every file there is reached today, but a new one that nobody
imports would never be checked.

## Done when

An unformatted example and a new file in `lib/x86` that nothing imports each make a run fail.

## Log

- 2026-12-24: Took out what is done: GitHub's list of files, and `scripts/test-sentinel.py`, which `scripts/test` runs first.
