---
title: See errors, goals and types while you edit
status: open
labels: [tooling, metaprogramming, design, lost-in-cutover]
area: language
created: 2026-07-24
updated: 2026-12-24
milestone: [none]
---

`heather lsp` gives an editor errors while you type, the goal and the types under the
mouse, definitions, uses, an outline, completion, formatting and the removal of unused
imports. The design is in `docs/infrastructure/editor-design.md`, the code in
`crates/k1-lsp` and `crates/k1-modules/src/editor.rs`. Zed starts it. VS Code doesn't yet
([[vscode-lsp-client]]).

Left to do:
- an answer before a slow proof further down is done ([[lsp-errors-before-the-slow-proof]]),
- binders, and exact uses ([[lsp-exact-references]]),
- a goal while the proof has a syntax error. The parser drops the whole declaration then, so
  there is nothing to elaborate, as in `match n { Zero => , Succ(k) => 1 }`,
- the help on an `import` says where the file is, but not what is used from it.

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

## Done when

In one editor, a wrong proof is underlined while you type, and the goal at the cursor
is shown beside the text without a `?goal`.

What a server should answer, as tests: `git show legacy-final-2026-12:crates/lsp/tests/protocol.rs`. Completion (`completions.rs`) also worked in a file that didn't parse yet, and the help on an import (`import_hover.rs`) and the removal of unused ones (`code_actions.rs`) needed to know what a file uses from each import, which is [[lint-roadmap]].

## From merged issues

- [[info-tree-definitions]]: For a jump to a definition, record the full name that a name in the source resolved to beside its span; resolution knows both. The web page could then also link a lemma in a hover to its entry in the list of lemmas.
- [[info-tree-lazy-spelling]]: A record whose type mentions no open goal can be printed later, against the finished module; only records that mention one have to be printed before the declaration ends. Measured on egraph.hthr with 12,000 records.

The text before the move to K1: `git show legacy-final-2026-12:issues/lsp-from-the-meta-layer.md`.
