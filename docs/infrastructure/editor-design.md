# Editor support: notes for a design

Status: notes from reading the code at `39bdada87`, 2026-12-23. Nothing here is built,
measured or decided. How Zed can show goals today has not been looked up yet.

## What is there to build on

- `check_files` in `crates/k1-modules` checks imports and keeps receipts in the cache, as
  `heather check` does. It returns only the first error, and it checks no module while one
  file has a parse error.
- `Build::with_client` and `Client::check` in `lazy.rs` check edits of one file against
  pinned imports and publish nothing. They refuse changed imports and files that export
  their imports, and stop at the first error.
- `pass` in `k1-modules/src/lib.rs` goes over a file one declaration at a time. `Module::copy`
  gives a copy of the state between two declarations, and `state()` turns a theorem or
  function into its statement alone.
- `project::work` and `files::Roots` in the command line decide which project a file is in
  and where its imports start.

## Proposal: checking a file after an edit

1. Check the imports with `check_files` and the cache, then the open file declaration by
   declaration, going on after an error.
2. Keep copies of the `Module` at some declarations. After an edit, start from the nearest
   one before it, and only state the theorems that did not change.
3. If an edit changes only a proof, nothing after it has to be checked again. Files that use
   `grind` or their own tactics are an exception, as in `together.rs`. If it changes
   a definition or statement, check later declarations again, at least those that can depend on it.
   Instances and `register` count for everything after them.
4. State a broken theorem, so that its users are still checked. What uses a broken function
   or type gets a hint that names it, instead of an error that may be false.

`Loaded::supply` can ask to begin the module again. Copies made before that can't be used.
`within` works out the imports, operators and tactics to load from the whole text, so an edit
that needs another operator or tactic needs a new start too.

**Error texts.** When the lazy way fails, `build_one` checks the module again with all imports,
and the error comes from there. With imports on demand, `mismatch` in `tactics.rs` leaves out the
expected and found types, and `explain` in `lib.rs` does nothing. The editor needs the same text
without loading everything, so look at these two first. They are the only uses of `on_demand()`.

## Proposal: goals and types

`check_at` and `infer_open` in `elab-v2-arena/src/lib.rs` see nearly every expression with its
context and type, and already ask `trace::watched()`. Notes can be taken at the same two places:
the expression, the context and `let`s, and the type. `undoing` has to drop the notes of an attempt
that it undoes. `block.rs` needs a note after each statement, since no expression starts there.

The arena is reset for each declaration, so print before that, or keep the arena. I would
elaborate only the declaration at the cursor again with notes on, and keep them until its text
changes. `report_goal` and `format_context` in `tactics.rs` print goals already. The old design is in
`docs/elaborator/info-tree-design.md`.

## Proposal: stopping, memory and time

- `Arena::tick` in `solve.rs` and `Fuel::charge` in `k1/src/expr.rs` are places to notice that the text
  changed. The fast kernel (`k1-arena`), `sat` and the tactics' own loops were not looked at.
- A small parent process passes messages between the editor and a child that does the work. The
  child runs under `ulimit -v`. If it dies, the parent starts another one, opens the same texts,
  and names the declaration that was being checked, which is not tried again until it changes.
  `ulimit -v` may not work on macOS.
- A command `heather lsp`, so there is one thing to install. `project.rs` is in the same crate.
- The workspace has no JSON library today. `serde_json` is what the old server used.

## What the old server did

From `legacy-final-2026-12:crates/lsp`. Each needs an answer: brought back, done differently, or left out.

- errors and warnings on open, change and save, with unsaved text of other open files
- hover with type and goal, and on an `import` why it is needed
- `heather/goal`: `{ goal, context, range, rendered }`
- outline, and names in the project
- completion after `Type::`, after a dot, and from the expected type, also in a file that doesn't parse
- quick fixes that remove unused imports, one or all
- a running check stops when the text changes

It had no jump to a definition, no uses, no formatting, and no completion that adds an import.

## Grammar

`scripts/check-tree-sitter` still runs `cargo test -p heather-syntax`, a crate that is gone.
`editors/zed/README.md`, `extension.toml` and `scripts/zed-dev-extension` still name `heather-lsp`.
Whether the grammar fits `lib/` was not tested.
