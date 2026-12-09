---
title: Web infoview: the goal at the cursor, and types on hover
status: closed
labels: [wasm,web,editor,diagnostics]
area: language
created: 2026-12-09
updated: 2026-12-09
---

The web page's infoview ([[wasm-build]]) shows goals only where the text
has a `?hole`: an unsolved hole is an `ElabError::UnsolvedGoals` carrying
each goal's statement and context, which `crates/web` passes through as
structured data. Lean's infoview shows the goal *wherever the cursor is*,
and that is most of what makes a tutorial or a proof session feel live.
This issue owns getting from holes to "the goal here".

## Step 1: a probe hole at the cursor (no elaborator change)

When the cursor is in a block statement position or an expression position,
check the text with `?cursor` inserted there, restricted to the declaration
the cursor is in:

- After a block statement, `{ rewrite h; ?cursor }` reports the goal
  *after* `rewrite h;`, which is the Natural Number Game's tactic state.
- Inside an argument, `f(a, ?cursor)` reports the expected type of the slot.

Mechanics: the session already splits a check into a cached import prefix
and the buffer (`crates/web/src/lib.rs`); restricting the second half to one
item is what `--only` and declaration-slice replay do for the CLI
(`docs/infrastructure/check-only-design.md`,
`docs/infrastructure/declaration-slice-replay-design.md`), so a probe costs
one declaration, not the buffer. Where the inserted hole does not parse or
changes the elaboration route (a hole where a pattern or a type was), show
nothing rather than something misleading. Whether a statement position's
hole is reliable at every block form (`match` arms, `calc` steps, `on`
blocks) needs a sweep over the library; that sweep is part of this step.

## Step 2: what the elaborator knows, recorded

The real fix is an *info tree*: as it elaborates, the elaborator records,
per source span, the expected type, the local context, and for proof
blocks the goal before and after each statement. Then a cursor position is a
lookup, hover is a lookup, and go-to-definition is a lookup of the resolved
name. [[lsp-from-the-meta-layer]] records what more Heather's meta layer
could expose; the info tree is the substrate either way, and the LSP
(`crates/lsp`) would serve the same queries.

## What it assumes from elsewhere

- **[[wasm-build]]** owns the page and the session. Assumed here: only that
  a check returns structured goals with UTF-16 positions.

## Log

- 2026-12-09: Step 2 landed: the info tree (`crates/elab/src/info.rs`,
  docs/elaborator/info-tree-design.md). Expected types, synthesized types and
  block scopes are recorded per span under the attempt's rollback rules and
  spelled when the declaration finishes, success or failure. The page shows
  "At the cursor" in the infoview on every cursor move and the type on hover
  (`Session::goal_at`/`type_at`, `web/test/browser.mjs`); the LSP answers
  hover and `heather/goal` from the same tree. Step 1, the probe hole, is no
  longer needed.

  Follow-ups: go-to-definition, hover on binders and empty level bodies in
  [[info-tree-definitions]]; spelling cost in [[info-tree-lazy-spelling]];
  VS Code has no client yet, [[vscode-lsp-client]].
