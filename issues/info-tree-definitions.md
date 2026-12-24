---
title: Info tree: definitions, binder hovers, levels from an empty body
status: closed
labels: [editor,lsp,wasm]
area: language
created: 2026-12-09
updated: 2026-12-23
---

The info tree (docs/elaborator/info-tree-design.md) answers "the goal here"
and "the type of this" ([[web-infoview-goals-at-cursor]], closed). Three
things an editor asks next are not recorded yet:

- **Go to definition.** Where a name resolved to a global, record the
  global's qualified name beside the name's span (resolution already has
  both, `name_lookup.rs`); the LSP's `textDocument/definition` then maps
  the name to its module and declaration span, and the page can link a
  lemma in the hover to the inventory.
- **Hover on a binder where it is declared.** A parameter in a signature,
  a `let`'s name and a pattern variable are not checked expressions, so a
  cursor on them has no item; record the binder's span and type when it is
  pushed (`Cx::push` and the pattern binders of `matching.rs`).
- **Levels from an empty body.** With the goal at the cursor, a tutorial
  level needs no `?goal` starter; an empty body should parse as a hole in
  its block's result position so that the cursor in it shows the statement
  (`crates/web/src/world.rs`'s default starter is `?goal` today).

## Log

- 2026-12-23: Closed: merged into [[lsp-from-the-meta-layer]]. Jumping to a definition is part of the editor issue
- 2026-12-23: Closed: merged into [[lsp-from-the-meta-layer]]. Jumping to a definition is part of the editor issue
