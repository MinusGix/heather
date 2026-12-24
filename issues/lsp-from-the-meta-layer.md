---
title: See errors, goals and types while you edit
status: open
labels: [tooling, metaprogramming, design, lost-in-cutover]
area: language
created: 2026-07-24
updated: 2026-12-24
milestone: [none]
---

Today an editor can only colour Heather. To see a goal you write `?goal`, save, and
run `heather check` in a terminal:

```heather
import std::core;
theorem same(n: Nat, h: n = 3): n = 3 { ?goal }
```

The old `heather-lsp` answered the editor directly. It did
- errors and warnings on open, change and save, also for unsaved text of other files,
- the type and the goal under the mouse, and on an `import` why it is needed,
- `heather/goal`: the goal at the cursor as data, `{ goal, context, range, rendered }`,
- an outline, and names in the whole project,
- completion after `Type::`, after a dot and from the expected type,
- quick fixes that remove unused imports,
- stopping a check when the text changes.

It had no jump to a definition, no uses, and no formatting.

## Wanted

First errors and the goal at the cursor, since those are what someone proving
something needs all day. Then types, a jump to the definition, completion and the
outline. A design is being written on the branch `claude/editor`
(`docs/infrastructure/editor-design.md`): one command `heather lsp`, a child process
under a memory limit, and copies of the module's state so that an edit rechecks little.
It also lists what in `crates/k1-modules` can be used: `Client::check` (`lazy.rs`) checks edits of
one file and publishes nothing. What it can't do yet:
- go on after an error ([[check-reports-every-error]]). On any error it also loads all imports and starts over, so a wrong edit is slower than a right one;
- a file that has `export import` ("expected non-exporting client");
- an edit of the import list ("imports changed");
- unsaved text of a second file.
`heather watch` could use it before there is a server. Today it starts a new process for each save.

Things that the old one taught:
- Print goals and types only when asked. Printing them all while checking cost half
  as much again on `egraph.hthr`, and recording them cost nearly nothing. A record that mentions
  an open goal has to be printed before its declaration ends. The others can wait.
- For a jump to a definition, record the full name that a name resolved to beside its place in the text.
- A name in a signature, a `let` or a pattern is not an expression, so it needs its own
  record, or hovering over it shows nothing.
- An empty proof body `{ }` should count as a goal, so that a proof can begin there.
- Later, a view could be a Heather function from a goal to something to draw, so that a
  library can bring its own view.

Reusable: `git show legacy-final-2026-12:crates/lsp/src/main.rs`,
`git show legacy-final-2026-12:docs/elaborator/info-tree-design.md`.
Its ten tests are worth taking over first (`git show legacy-final-2026-12:crates/lsp/tests/protocol.rs`): unsaved text of an
imported file wins over the cache, and columns count UTF-16 units, as the protocol wants.
Clients: [[vscode-lsp-client]]; `editors/zed` still tries to start `heather-lsp`.

## Done when

In one editor, a wrong proof is underlined while you type, and the goal at the cursor
is shown beside the text without a `?goal`.

What a server should answer, as tests: `git show legacy-final-2026-12:crates/lsp/tests/protocol.rs`. Completion (`completions.rs`) also worked in a file that didn't parse yet, and the help on an import (`import_hover.rs`) and the removal of unused ones (`code_actions.rs`) needed to know what a file uses from each import, which is [[lint-roadmap]].

## From merged issues

- [[info-tree-definitions]]: For a jump to a definition, record the full name that a name in the source resolved to beside its span; resolution knows both. The web page could then also link a lemma in a hover to its entry in the list of lemmas.
- [[info-tree-lazy-spelling]]: A record whose type mentions no open goal can be printed later, against the finished module; only records that mention one have to be printed before the declaration ends. Measured on egraph.hthr with 12,000 records.

The text before the move to K1: `git show legacy-final-2026-12:issues/lsp-from-the-meta-layer.md`.
