---
title: See what’s left to prove while you type
reviewed: 2026-12-23
---
## Done when
You can open the first example in an editor, put the cursor in a proof and see what you know and what’s left to show. Break a line and fix it, and the error disappears without restarting anything.

## Evidence
The language server went away with the previous toolchain on 2026-12-21, so no editor can show a goal or an error today. What's left is coloring: a grammar for VS Code and one for Zed. On the command line, `?goal` prints the goal and what you know, and `heather watch` checks again after each change.

## Remaining
Build a language server on today's checker. Make one editor easy to set up from the release instructions. Try a real lesson from start to finish, including a missing import and a mistake in the proof. Say which features work in each editor.

## Resume
Another session is designing the server, so ask for its branch first. Until it lands, the useful experiment is the information itself: check `examples/first-steps/hole.hthr`, compare what `?goal` prints with what a reader needs at the cursor, and time a second check of a file that imports `std::std`.

## Handoff
See [[lsp-from-the-meta-layer]], [[vscode-lsp-client]] and [[web-infoview-goals-at-cursor]]. `editors/zed/README.md` still describes the removed server. The old one is `git show legacy-final-2026-12:crates/lsp/src/main.rs`, and `crates/lsp/tests/protocol.rs` in the same tag is a good list of what it could answer.
