---
title: Tutorial worlds: what the format and the page need next
status: open
labels: [wasm,web,tutorial,docs]
area: language
created: 2026-12-09
updated: 2026-12-09
---

The first world format ([[wasm-build]]; `crates/web/src/world.rs`,
`docs/infrastructure/web-build-design.md` §4) is one `.hthr` file whose
comments mark levels: title, Markdown introduction, hints, a starter body,
and the statement with its reference solution. `crates/web/tests/worlds.rs`
gates every world (the file checks; every solution solves its level; every
starter does not and shows a goal). `web/worlds/natural_numbers.hthr` has
nine levels: computation by `refl`, `rewrite`, then induction as recursive
proofs (`zero_add`, `succ_add`, `add_comm`, `add_assoc`).

What a Natural-Number-Game-sized course needs beyond that:

- **Restricting what a level allows.** NNG introduces tactics one at a
  time and refuses the ones not yet introduced. Heather's analogue: a level
  mark listing allowed (or forbidden) tactics and lemmas, enforced from the
  parsed body (names a body mentions) or by the elaborator's name
  resolution. Without it, a player can `omega` past an arithmetic world
  once the library is available ([[wasm-library-bundle]], which a build
  now ships with `scripts/web-build --library`).
- **A world graph.** Worlds that depend on worlds (addition before
  multiplication), with progress gating, and levels that unlock lemmas into
  an inventory shown with their statements (the page shows earlier levels'
  statements today).
- **The player's own proofs.** Levels are checked after the *reference*
  solutions of earlier levels. Using the player's own instead is possible
  but makes a later level depend on an earlier proof's elaboration cost;
  decide deliberately.
- **Tactic-state display**: the goal after each step, which is
  [[web-infoview-goals-at-cursor]]'s first step.
- **Authoring**: `heather check` already checks a world as a file;
  `cargo test -p heather-web --test worlds` checks it as a game. A `heather
  world` subcommand or a page mode that plays a local file would shorten
  the loop for authors.
- **More worlds**: logic (propositions as types, `And`/`Or`/`Exists`),
  lists, and a "proofs about programs" world that shows what Heather is for.
