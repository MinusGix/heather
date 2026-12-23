---
title: Name a goal and fill it later
status: open
labels: [k1,elaborator,proofs]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

What works: `apply f; give a; b`, in proofs and in programs.

What was lost with the previous toolchain:

- [ ] `?name` as an argument, filled later in the block by `on ?name := e;`.
  The parser still reads it. The elaborator reports the hole as unsolved.
- [ ] A tactic for every goal that is left: `all_goals { … }`, `split_all`.
- [ ] `induct f(x)`, which gives one goal for each branch of `f`.

New:

- [ ] `apply f;` with arguments left out lists what remains, with names from the
  parameters of `f`.

The earlier design is in `issues/goal-holes.md` and
`issues/surface-proof-automation.md`.

Tracked in `docs/library/surface-plan.md`.
