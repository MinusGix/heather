---
title: Name a goal and fill it later
status: open
labels: [k1, elaborator, proofs, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

- [x] `?name` as an argument, with its proof later in the block: `f(?h); ?h := p;`.
- [x] `apply f(…); rest`, and `apply f;` lists what remains, with names from the parameters of `f`.
- [x] One tactic for every case: `match x { _ => t }`. `all_goals` and `split_all` don't come back.
- [ ] `induct f(x)`, which gives one goal for each branch of `f`. It waits for the design of
  verified programs and is refused until then.

`docs/language/working-on-goals-design.md` says how it works.

The earlier design is in `issues/goal-holes.md` and
`issues/surface-proof-automation.md`.

Tracked in `docs/library/surface-plan.md`.
