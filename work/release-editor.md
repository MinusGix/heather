---
title: See what’s left to prove while you type
reviewed: 2026-12-23
---
## Done when
You can open the first example in an editor, put the cursor in a proof and see what you know and what’s left to show. Break a line and fix it, and the error disappears without restarting anything.

## Evidence
`heather lsp` shows errors while you type, and the goal at the cursor when you hover. Zed starts it. In the first example an answer takes about a millisecond. Both editors color only the syntax from before December.

## Remaining
Make one editor easy to set up from the release instructions. Try a real lesson from start to finish, including a missing import and a mistake in the proof. Say which features work in each editor.

## Resume
Open `examples/first-steps/hole.hthr` in Zed with a clean profile, as in `editors/zed/README.md`. Go through the lesson and write down what a new user would miss.

## Handoff
See [[lsp-from-the-meta-layer]] and [[vscode-lsp-client]]. What is left to build is in `work/editor-support.md`. The old server is `git show legacy-final-2026-12:crates/lsp/src/main.rs`, and `crates/lsp/tests/protocol.rs` in the same tag is a good list of what it could answer.
