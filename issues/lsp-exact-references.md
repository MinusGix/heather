---
title: heather lsp: definitions of binders, exact references
status: open
labels: [editor,lsp]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`crates/k1-lsp/src/nav.rs` finds what a name means with the elaborator's own
lookup. Three things are still guessed or missing:

- **Binders.** The variables of `∀` and `Pi`, the parameters of structures and
  inductive types, and what a section declares for all its members (`K`, `d` in
  `lib/std/algebra/bound.hthr`) have no definition. The answer is empty.
- **References** are the places with the same short name, in files that import a
  module whose last part is the same. So `size` of another module can be listed.
  To be exact, the elaborator would record every name that it resolves (`Member`
  in `info.rs` does so after a dot), and each file would have to be elaborated,
  or its segment read. Renaming needs that first.
- **Completion** offers declarations of all files behind the imports, also those
  that a selective import leaves out.
