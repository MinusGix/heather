---
title: Write Heather in an editor
reviewed: 2026-12-24
---
## Done when
You open a file of the library in Zed or VS Code and see the errors while you type, the goal at the cursor, and what a name means. The colours are right in every file.

## Evidence
`heather lsp` shows errors, goals, types, definitions, references, the outline, completion and unused imports, and formats a file. Its errors were compared with those of `heather check` for the same text, after hundreds of random breakages and thousands of keys in files of `lib/std`, `lib/x86` and `lib/native`. They were the same each time. The full suite passes with master 2206d3980 (1,205 tests).

## Remaining
The grammar for Zed is from before December and doesn't know most of the library's syntax. VS Code only has colours and doesn't start the server.

## Migration
- [x] Steps 0 to 5: the server ([design](../docs/infrastructure/editor-design.md)).
- [ ] Step 6: the Tree-sitter grammar reads all of `lib/`, and `scripts/check-tree-sitter` says so.
- [ ] Step 7: VS Code starts the server and has a view for the goal.

## Resume
Begin with step 6 and [[tree-sitter-grammar-drift]]. Put `target/release/heather` on the `PATH`, run `scripts/zed-dev-extension` and open `lib/std/num/nat.hthr` in Zed.

## Handoff
The tests are `crates/k1-cli/tests/lsp.rs` and `crates/k1-modules/tests/editor_incremental.rs`. For VS Code see [[vscode-lsp-client]]. What the server doesn't do yet is in [[lsp-errors-before-the-slow-proof]] and [[lsp-exact-references]]. A client should send `didChange` with a version, drop diagnostics of an older one, and ask again after `ContentModified`.
