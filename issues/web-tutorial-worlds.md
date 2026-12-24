---
title: The tutorial in the browser
status: open
labels: [wasm, web, tutorial, docs, lost-in-cutover]
area: language
created: 2026-12-09
updated: 2026-12-23
milestone: [none]
---

The page had a tutorial in the manner of Lean's Natural Number Game: 49 levels in five
worlds (propositions, addition, multiplication, lists, and a proved little compiler).
The files are in `web/worlds/`. Without the page ([[wasm-build]]) nobody can play them, and
four of the five don't check with today's Heather. `propositions.hthr` does, and
`crates/k1-cli/tests/front_door.rs` holds it to that. They need `Refl()` and the new import paths, and no
feature that is gone ([[k1-legacy-examples-and-web]]).

A level is a comment, a statement and a solution. The player sees the goal and writes the body:

```heather
// @level Adding zero
theorem add_zero(n: Nat): n + 0 = n { Refl() }
```

What existed and should come back: a map of worlds with progress, hints, words that a level
introduces (`@introduces`) or forbids (`@forbid`), a list of the lemmas unlocked so far, and
strict or relaxed order. A test held every world to three things: it checks, each solution
solves its level, and no starting text does.
Reusable: `git show legacy-final-2026-12:crates/web/src/world.rs`, `inventory.rs` beside it,
and `git show legacy-final-2026-12:crates/web/tests/worlds.rs`.

## Still open then

- Restrict a level by what a name resolves to instead of by its text. A tactic could
  otherwise use a forbidden lemma by itself.
- Check a level after the player's own earlier proofs, or after the reference ones as before?
- A command for authors that plays a world from a file.
- A world about `Exists`.

## Done when

All five worlds check in `scripts/test`, and one can be played in the page from start to end.

The text before the move to K1: `git show legacy-final-2026-12:issues/web-tutorial-worlds.md`.
