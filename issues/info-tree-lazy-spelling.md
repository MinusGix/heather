---
title: Info tree: spell records on demand, not all at harvest
status: closed
labels: [editor,performance,wasm]
area: language
created: 2026-12-09
updated: 2026-12-23
---

The info tree ([[web-infoview-goals-at-cursor]],
docs/elaborator/info-tree-design.md) spells every record when its
declaration finishes: one `display_type` per recorded type, a bounded
decode and the surface speller. On a proof-heavy module that is most of its
cost: `lib/std/data/egraph.hthr`, 12k items, re-checks in about half again
the time with the tree on (best of eight each way,
`crates/web/tests/info_cost.rs`). Recording itself is close to free.

Most of those spellings are never read: an editor asks for the goal at one
cursor and the type under one mouse position at a time.

## Why they are spelled eagerly

A recorded type may mention the declaration's goal slots (open holes,
lifted tactic proofs), which exist only until its attempt finishes
(`DeclAttempt::finish`). The goal reports are spelled at the same moment
for the same reason.

## Directions

- **Keep the raw record where it names no goal slot.** Most do: an
  expected type in a proof without holes names committed globals and
  locals only. Such a record can be spelled on demand against the
  module's final world, its global indices shifted past the declarations
  committed after it (`Term::shift_global`), its context with it. Only the
  records that name a slot need spelling at harvest.
- **Spell on demand within a declaration window.** An editor that sends the
  cursor before the check (the LSP knows it; the page could) lets the
  harvest spell only the records around it, and the rest raw-or-dropped.
- **Cheaper spelling of the common case.** Many recorded types are small
  (`Nat`, a data type applied to locals); a structural memo keyed on the
  type and the context's names would hit for them.

Done when the tree's overhead on a proof-heavy module is in the noise.

## Log

- 2026-12-23: Closed: merged into [[lsp-from-the-meta-layer]]. The cost of printing goals is one line in the editor issue
- 2026-12-23: Closed: merged into [[lsp-from-the-meta-layer]]. The cost of printing goals is a line in the editor issue
