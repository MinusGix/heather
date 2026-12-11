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
- **A world graph.** Done: worlds import worlds, the page shows a map,
  gates softly, and levels unlock lemmas into an inventory (log
  2026-12-11, third and fourth entries), with strict or relaxed gating
  (fifth entry).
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
- **More worlds**: propositions, lists and proofs about programs are done
  (log 2026-12-11, first and sixth entries). `Exists` has no world yet.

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

- 2026-12-11: The world graph (`docs/infrastructure/web-build-design.md`
  §4). A world builds on another by importing it. Multiplication and lists
  now `import natural_numbers;` instead of restating addition. Lists'
  lengths became `MyNat`, so `len_append` uses `zero_add` and `succ_add`
  from there, and lists no longer introduces `match`, which the natural
  numbers world already did.

  A level's import walk gives an imported world no prelude either, so
  building on a world fetches nothing. `web/build.mjs` reads the worlds
  through the module into `worlds/index.json` (title, `requires`, levels).
  The page's front page is now a map: a column per depth, arrows for
  imports, progress per world.

  Gating is soft: an unfinished prerequisite marks a world and puts a
  notice on it, but the world opens. The inventory adds every lemma of the
  imported worlds, ticked where the player proved it. Once a world is
  loaded, the playground can import it too.

  Tests:

  - The worlds test checks every world in a session that holds them all.
  - `order.txt` must be topological: every world, each after what it
    imports.
  - A word may not be introduced twice along the graph.
  - No world may take a library module's name.
  - The browser e2e covers the map, the notice, the ticked inventory, and a
    multiplication level solved with addition lemmas.

- 2026-12-11: Per-level lemma unlocks and an exact inventory
  (`crates/web/src/inventory.rs`, design doc §4 "Unlocks"). A lemma is
  unlocked where it is in scope and not held back. Holding back is the
  restrictions' `@introduces`/`@forbid`, so `@introduces add_comm` unlocks
  a given or imported lemma at that level. Worlds now carry their given
  code (`World::given`: kind, words, signature, level in scope from). Each
  level's JSON carries its inventory: moves, lemmas and definitions, each
  new, available or locked with the level that unlocks it.

  The sidebar renders it. Before, it listed earlier levels' statements and
  missed the given code and the locks. The worlds test checks that every
  unlocked name resolves in its level and every locked one is refused with
  the stated reason, with a later lemma as negative control. No world
  needed new marks: propositions' `Both`/`This`/`That` and the natural
  numbers' `match` already exercise locked definitions and moves.

- 2026-12-11: Hard gating as an option (design doc §4 "Gating").
  `web/worlds/game.json` sets the rules a player starts with, `strict` or
  `relaxed` (this game: relaxed), and a player can switch them on the map.
  Under strict rules a world opens once the worlds it builds on are
  finished, and a level once the levels before it are solved. A closed
  world's or level's address redirects with a notice, "Next level" waits
  for a solve, and "Show a solution" is hidden. Solved levels and started
  worlds reopen whatever the rules.

  The rules are pure functions in `web/src/progress.js`, with node tests
  (`web/test/progress.mjs`, now a CI step). The browser e2e covers both
  rules. `worlds/index.json` is now `{ gating, worlds }`. The gate is
  client-side: it guides, it cannot enforce.

- 2026-12-11: A "proofs about programs" world (`web/worlds/programs.hthr`,
  8 levels), building on natural numbers and lists. It gives an expression
  language (`Expr`: numbers and `Plus`) with `eval`, a stack machine
  (`Instr`, `exec`, `run`) and a compiler, `compile`. The levels prove
  `eval` of a mirrored expression unchanged (`eval_mirror`, using
  `add_comm`), `run_append` (the induction hypothesis used at a different
  stack), then the compiler correct: `run(compile(e), s) = Cons(eval(e),
  s)`. The last level, with `match` forbidden, shows that the compiler
  agrees on `e` and `mirror(e)` by rewriting with the earlier theorems
  alone. `mirror` is given code between the first two levels, so the
  inventory lists it as new at level 2.

  `rewrite` finds a subterm as written or one unfolding away, so
  `eval(mirror(a))` inside `eval(mirror(Plus(a, b)))` (two unfoldings) is
  out of its reach; level 2 proves that step by `refl` so that level 3 can
  rewrite with it. That is a teaching step rather than a workaround: the
  player learns to name a computation step as a lemma.

  The map now draws the transitive reduction of the world graph
  (`mapEdges` in `web/src/progress.js`, unit-tested), since programs'
  direct import of natural numbers drew an arrow behind the lists node.
  The worlds test covers 49 levels.
