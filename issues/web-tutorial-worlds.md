---
title: Tutorial worlds: what the format and the page need next
status: open
labels: [wasm,web,tutorial,docs]
area: language
created: 2026-12-09
updated: 2026-12-11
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

- **Restricting what a level allows.** Done for words (log 2026-12-11,
  second entry). What remains is restricting by name resolution rather
  than text, for a world that imports automation which could reach a
  forbidden lemma by itself.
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

## Log

- 2026-12-11: Three more worlds, listed in the order `web/worlds/order.txt` gives
  (the page used to list worlds alphabetically):

  - **propositions** (13 levels), first: propositions as types, with the
    connectives built from nothing. Implication is a function, and its
    levels teach `λ`. And is the record `Both`, or is the inductive `Either`
    with `match`, false is an empty `False` with `match h {}`, and not is
    `Neg(P) = P → False`. It ends with the contrapositive, ruling a side
    out, and distributivity.
  - **natural_numbers** (addition, as before).
  - **multiplication** (10): computation lemmas, then `zero_mul`, `mul_one`,
    `one_mul`, `succ_mul` (the hard one), commutativity, both
    distributivities and associativity. The addition lemmas are given,
    proved.
  - **lists** (9): generic `MyList<A>`, with `append`, `len` (to `Nat`, with
    the world's own `plus`) and `reverse`. It ends with `reverse_append` and
    `reverse_reverse`.

  Every level was played in Chromium: the starter shows a goal and is not
  solved, and the reference solution solves it. All 41 levels pass the
  worlds test.

  Format and session changes:

  - A plain comment line right after `@hint` continues that hint. It used
    to go into the level's introduction.
  - A level imports what its world's `import` lines name and nothing else,
    neither the implicit `common` nor a module a qualified path names.
    So with a library bundled, a player cannot reach `omega` or `simp` from
    a world that imports nothing. That is the coarse half of "restricting
    what a level allows". Allowing a level some lemmas and tactics and not
    others is still open.

  Writing them turned up [[empty-inductive-displays-as-false]]: a world's
  `inductive Never {}` printed as `False` in goals, so the world uses
  `False`.

- 2026-12-11: Per-level restrictions (`docs/infrastructure/web-build-design.md`
  §4). `// @introduces w, …` makes the words unavailable in every earlier
  level. `// @forbid w, …` rules them out of that level alone. A word is
  what the lexer reads from the body: a form or a name, with `fun` and `⊢`
  read as `λ`. A body that writes one is not a solution, and the error sits
  at the word and names the level that introduces it. The page lists a
  level's new and unavailable words above the statement.

  The worlds use it:

  - **natural_numbers**: `refl`, `rewrite`, `match` (at "Induction") and
    `sym` are introduced. "No induction needed" forbids `match`.
  - **propositions**: `λ`, `Both`, `This`/`That` and `match` are
    introduced.
  - **multiplication**: `mul_one` and `add_mul` forbid `match`.
  - **lists**: `match` is introduced at `append_nil`.

  The worlds test checks each mark against the words the world writes,
  which catches typos. The node smoke checks that a held-back word is
  refused at the word.
