---
title: The cache trusts results from a checker that has changed since
status: open
labels: [tooling, elaboration, caching, robustness, testing, lost-in-cutover]
area: infrastructure
created: 2026-08-30
updated: 2026-12-24
milestone: [none]
---

Results in `--cache` are used again as long as a constant in the code stays the same:

```rust
const KEY: &[u8] = b"K1DB/modules10/goals-3"; // crates/k1-modules/src/lib.rs
```

Someone who changes the elaborator, a tactic or a kernel has to remember to change it. If they forget, `heather check` says
that a file is fine which the new checker refuses, or shows an old error. Two branches that choose the same new number
merge without a conflict (`CLAUDE.md` warns about it). Kernel fixes matter most: a proof that got through a hole stays accepted.
The old cache wrote down which build made an entry and which settings it was checked under, and refused others.

## Wanted

- `build.rs` of `crates/k1-modules` hashes the sources of the crates that decide a result, `crates/k1*`,
  `crates/elab-v2-arena`, `crates/syntax-v2`, `crates/k1-tactics`, `crates/k1-derive`, `crates/sat`, and
  puts that into the key. A released program uses its version and the same hash.
- That makes a new cache for every edit of a Rust file. If that is too slow for those who work on the elaborator, keep the
  number for them behind an environment variable, never as the default.
- Any setting that can turn "accepted" into "refused" is in the key too: allowed axioms, limits, later a strict mode.
- Old entries are removed by [[semantic-cache-lifecycle]].

A test should also change one thing of each kind that a file offers to importers (a statement, a
transparent body, an instance, an operator, a registered rule, a tactic) and look that an importer is
checked again. `crates/k1-modules/tests/project.rs` has some of these.
Receipts say what is stored: `crates/k1-modules/src/receipt.rs`.

Tried on 2026-12-24: a copy of the program with one changed message, a different build then, took the stored result of the first one (`1 hits, 0 misses`).
The key has a second copy in words, in `crates/k1-modules/README.md`, which still says `elab53`.
Reusable: `git show legacy-final-2026-12:crates/cache/build.rs` did the hashing, in about 30 lines. It also kept results of up to four kernels side by side for a week, so changing branches didn't
start from nothing. Segments are named by content, so only the receipts would need this.

The text before the move to K1: `git show legacy-final-2026-12:issues/module-interface-schema-hardening.md`.

## From merged issues

- [[cache-verdicts-omit-check-settings]]: The case that happened: a file accepted under one setting for warnings and limits was reported as accepted under a stricter one, because the key had only the text.
- [[image-store-identity-overwrite]]: Two programs built from different sources that share one cache directory must not replace each other's entries, or each run of one makes the other start from nothing.
- [[review-lints-cache-key]]: If a strict mode with extra warnings comes ([[lint-review-only-mode]]), a file checked without it must not count as checked with it. The old cache hid the warnings that way.
