# The info tree: what the elaborator knew, by source span

Status: landed 2026-12-09 (`crates/elab/src/info.rs`). Read by the web
editor (`crates/web`, its infoview and hover) and by the LSP (`crates/lsp`,
hover and `heather/goal`). Open work is in
[web-infoview-goals-at-cursor](../../issues/web-infoview-goals-at-cursor.md)
and [info-tree-lazy-spelling](../../issues/info-tree-lazy-spelling.md).

## 1. What an editor asks

Two questions cover a proof assistant's editor:

- **The goal here.** Where the cursor is in a proof: what is left to show,
  and what is in scope. Lean's infoview answers it at every position, and it
  is most of what makes a tutorial feel live.
- **The type of this.** Hover over a name or an expression.

Before this, the only goals an editor could show were `?hole`s: an unsolved
hole is an `ElabError::UnsolvedGoals` with each goal's statement and
context. Everywhere else the answer existed only while the elaborator was
inside the expression, and was gone when it left.

## 2. Why expected types answer "the goal here"

Heather's proof statements are continuations. `rewrite h; rest` parses as
`rewrite(h, rest)` (`crates/syntax/src/parser.rs`), and `rest` is checked
against the rewritten goal; `let x = e; rest` checks `rest` in a context
that has `x`; a `match` arm is checked against its case's goal. So "the goal
after this statement" is *the expected type of the expression after it*, and
the elaborator already computes it: every checking call has an expected type
and a context. Recording them is the whole mechanism; no tactic state is
reconstructed.

The positions between two `let`s are the exception: no expression starts
there. A block statement records its own fact, the context after it up to
the block's end, and a query combines that context with the enclosing
expected type (§4). The block's goal does not mention its own lets, so the
two compose without re-scoping the type.

## 3. What is recorded, and where

Three kinds of fact (`InfoKind`):

| Kind | Site | Holds |
|------|------|-------|
| `Expected` | `Checking::elab_check_skel_slots_written` (every checking call), and a declaration's body (`declarations.rs`, which checks the body block without going through it) | the span, its context, the expected type |
| `Inferred` | `Inference::elab_infer_at`, on success | the span and its synthesized type |
| `Scope` | `statements::elaborate` after each statement, and after a `have` or bound `let` (`note_binder_scope`) | from the statement's end to the block result's end, the context |

**Off unless asked.** `Elaborator::set_info_tree(true)` puts a sink in the
policy (`Policy::info`); each record site is one `Option` check when it is
absent. A batch check never turns it on.

**Raw while elaborating, spelled at the end.** A record holds an
`Rc<Cx>` and a `Type`, nothing spelled. They live in the declaration's
attempt (`DeclAttempt::info`) under the attempt's rules
(`attempt.rs`, `lifetimes.rs`): a speculative probe cuts the log back to its
mark with everything else it did, a restarted attempt starts empty, and a
finished one is drained. So the tree describes the elaboration that
happened, never one that was tried and discarded.

When the declaration finishes, success *or failure*, `InfoTree::harvest`
spells its records through `display_type` and hands them to the sink as
`InfoItem`s. That is the moment the goal reports spell theirs too, and for
the same reason: a type may mention the declaration's goal slots, which exist
only until its attempt finishes. Spelling on failure is what lets an editor
show the goal at the line that failed.

Contexts are spelled with the goal report's own listing
(`goals::context_lines`), so a hypothesis looks the same at a cursor as at a
hole; the info tree lists them in source order (an alias after the binders
it was introduced after), the goal reports keep binders first.

## 4. The queries

`heather_elab::goal_at(items, byte)` and `type_at(items, byte)`, over one
module's items (a driver takes them after each module: spans are byte
offsets into that module's source).

- **`goal_at`**: the innermost `Expected` item whose span contains the
  position (both ends included, so a cursor just after an expression is in
  it); among equal spans the first recorded, which is the type as the source
  states it before any restatement. Its context is replaced by that of the
  latest `Scope` inside it that starts at or before the position and has not
  ended, if there is one.
- **`type_at`**: the innermost `Inferred` or `Expected` item, with both
  types where both were recorded for that span.

What this gives, on `{ let two = …; have e = …; rewrite h; }`:

| Cursor | Goal | Context ends with |
|--------|------|-------------------|
| before `let` | the statement | the parameters |
| after `let two = …;` | the statement | `two` |
| on `rewrite h` | the statement | `two`, `e` |
| after `rewrite h;` | the rewritten statement | `two`, `e` |

`crates/web/tests/info.rs` pins these, a match arm, a failing proof, a hole,
and a position outside every declaration.

## 5. Cost

Recording is close to free. Spelling is not: it is one `display_type` per
recorded type, a bounded decode then the surface speller. On
`lib/std/data/egraph.hthr` (12k items) a re-check of the module takes about
half again as long with the tree on, best of eight against best of eight
(`crates/web/tests/info_cost.rs`, ignored; run it with `--ignored
--nocapture`, `HEATHER_INFO_COST_FILE` to pick the module). On a tutorial
level or the README example the difference is in the noise. Two memos keep
it there: a context's lines are spelled once per binder allocation, and
identical records are kept once. Spelling lazily is the way past this
([info-tree-lazy-spelling](../../issues/info-tree-lazy-spelling.md)).

## 6. Drivers

- **Web** (`crates/web`): `Session::goal_at` / `type_at` read the last
  buffer checked; the page asks on every cursor move and hover, with no new
  check, and only while the editor shows the text that was checked.
- **LSP** (`crates/lsp`): the buffer's check records the tree;
  `textDocument/hover` answers the type and the goal at the position (most
  editors have no infoview, so the goal rides along in the hover);
  `heather/goal` answers `{ goal, context, range, rendered }` for a client
  that draws one. The server also keeps the elaborator after the buffer's
  imports, as the web session does, so a check after an edit elaborates the
  buffer alone, and it checks on change, coalescing the edits that arrive
  during a check.
