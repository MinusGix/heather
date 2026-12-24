---
title: Remember small facts that a tactic has proved
status: open
labels: [proofs,elaboration,arithmetic,caching,design]
area: tactics
created: 2026-08-27
updated: 2026-12-24
---

An idea, not planned work: keep small facts that a tactic has proved, and use them again in other proofs and in later runs. The stored
fact is only a hint. A hit is checked by the kernel like any proof, so a damaged store can cause a miss and never a false theorem.

What exists: `--cache` keeps whole modules. If one line of a module changes, every proof in it is searched and checked again. Whether a store of
facts pays off depends on how much of that time is search, which `scripts/perf why` can show for one declaration.

If it does, in this order:

1. Exact hits: facts, goal and the recipe of the proof, with the names of unknowns normalised, so that the same step in another proof hits.
2. Only the facts that the proof needed, so that it also fits when more is in scope.

Never store that a search failed. Put the versions of the tactic and of its theorems in the key. A build must not depend on the store.

Measure first: how often does the same arithmetic goal occur twice in `lib/std` and `lib/x86`?

The text before the move to K1: `git show legacy-final-2026-12:issues/persistent-certified-fact-cache.md`.
