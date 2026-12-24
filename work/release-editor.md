---
title: See what’s left to prove while you type
reviewed: 2026-12-17
---
## Done when
You can open the first example in an editor, put the cursor in a proof and see what you know and what’s left to show. Break a line and fix it, and the error disappears without restarting anything.

## Evidence
Heather’s language server can already tell an editor the goal at the cursor. Zed can start the server. The VS Code extension currently highlights the code but doesn’t ask Heather about it.

## Remaining
Make one editor easy to set up from the release instructions. Try a real lesson from start to finish, including a missing import and a mistake in the proof. Say which features work in each editor.

## Resume
Try the binary search example with a clean editor profile. Check the goal before and after an unsaved edit against `crates/k1-cli/tests/lsp.rs`. Compare the Zed path with the work to wire up the VS Code client before choosing the first walkthrough.

## Handoff
See [[vscode-lsp-client]], [[web-infoview-goals-at-cursor]], `editors/zed/README.md`, `editors/vscode/README.md` and `crates/k1-lsp`. [[lsp-exact-references]] says what names don't have yet. Check the current server against the setup docs, particularly when edits trigger a check.
