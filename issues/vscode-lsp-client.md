---
title: Show errors and goals in VS Code
status: open
labels: [editor,lsp]
area: language
created: 2026-12-09
updated: 2026-12-23
milestone: [[none]]
---

`editors/vscode` is only a grammar. VS Code colours `.hthr` files, and shows no errors
and no goals. The old toolchain had a server, but only Zed started it.

First a server has to exist again ([[lsp-from-the-meta-layer]]). Then VS Code needs
- a small extension (`vscode-languageclient`) that starts it over stdio, from `PATH` or
  from `target/release` of the workspace,
- a panel beside the editor that asks for the goal on every move of the cursor and shows
  the hypotheses and the goal. `renderInfo` in `web/src/app.js` draws the same and its
  style can be reused,
- a build step. Installing only the grammar should keep working.

## Done when

With the extension installed, `theorem t(n: Nat, h: n = 3): n = 3 { }` shows
`h: n = 3` and the goal `n = 3` in the panel when the cursor is between the braces.

The text before the move to K1: `git show legacy-final-2026-12:issues/vscode-lsp-client.md`.
