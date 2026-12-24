---
title: Share checked results between checkouts and machines
status: open
labels: [tooling, design, performance, cli, meta, ask-minus]
area: infrastructure
created: 2026-08-06
updated: 2026-12-24
milestone: [none]
---

Several sessions work on the library at once, each in its own checkout with its own cache. A module that one of them
has checked is checked again by all others. Threads, reuse of unchanged modules and proofs that importers don't look at
are built ([README](../crates/k1-modules/README.md)). The library now checks in a few seconds on many cores, so this
matters for small machines, for `lib/x86` and `lib/native`, and for libraries of others.

Example of what should be cheap: `git worktree add ../b`, then `heather check` in `../b` with nothing changed.

- **One cache for several checkouts.** Two checks over one empty cache work today and share their work (tried on
  2026-12-23). `CLAUDE.md` still tells each checkout to use its own. Find out what is missing, probably the key
  ([[module-interface-schema-hardening]]) and removal ([[semantic-cache-lifecycle]]), then change the rule.
- **Results from another machine.** They must not be trusted, so they need something that the kernel can check again:
  the finished terms. `heather wire` and `heather replay` are the pieces.
- **Remember how a slow proof was found.** A tactic that searches (`grind`, `omega`) stores its
  decisions, not each step, under a key made from the goal. A later run follows them and lets the kernel check the result.
  Wrong or old notes can only cost time. The notes also survive renaming and moving.

Decided on 2026-09-04: no general framework for queries.
Compare Unison (code found by its hash), `coqc -vos` (statements first) and rustc (red and green nodes).
The old design: `docs/infrastructure/cache-v1-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/parallel-checking-and-caching.md`.
