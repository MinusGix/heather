---
title: VS Code: start heather-lsp and draw an infoview
status: open
labels: [editor,lsp]
area: language
created: 2026-12-09
updated: 2026-12-09
---

`editors/vscode` is a grammar only: VS Code highlights `.hthr` files but
never starts `heather lsp`, so it shows no diagnostics, no hover and no
goals. Zed starts the server through its extension's shim
(`scripts/zed-dev-extension`).

The server now answers hover (the type and the goal at a position) and
`heather/goal` (the goal as data, `{ goal, context, range, rendered }`;
docs/infrastructure/editor-design.md §6), checks on change, and keeps the
elaborator after a buffer's imports.

## What a client needs

- A small extension entry (`vscode-languageclient`) that launches
  `heather lsp` (`heather` found on `PATH`, or `target/release/heather` under
  the workspace) over stdio for the `heather` language.
- An infoview: a webview beside the editor that sends `heather/goal` on
  every selection change and renders the hypotheses and the turnstile, as
  the web page does (`web/src/app.js`, `renderInfo`). The page's styling
  can be reused.
- Packaging: the extension grows a `package.json` `main`, a dependency and
  a build step; keep the grammar-only install path working.

## Related

- [[web-infoview-goals-at-cursor]]: the same goal display in the browser.
- [[wasm-check-cancellation]]: the server checks synchronously within a
  batch; a long check delays the next answer until it ends.

The server's own gaps are in [[lsp-errors-before-the-slow-proof]] and
[[lsp-exact-references]].
