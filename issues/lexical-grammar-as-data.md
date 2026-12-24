---
title: One table of Heather's tokens for every lexer and the editors
status: open
labels: [self-hosting, lexer, syntax, design, lost-in-cutover]
area: heather-in-heather
milestone: [self-lexer]
created: 2026-11-10
updated: 2026-12-24
---

Heather's tokens are written down in at least three places: the lexer in
`crates/syntax-v2/src/lex.rs`, the lexer in `lib/k1/syntax/lexer.hthr`, and the grammar for editors
in `tree-sitter-heather/grammar.js`. Someone who adds a symbol has to find them all. If they miss
one, the editor colours the file wrongly, or the lexer in Heather gives `InvalidToken`.

Before the move, one list in Heather (`TOKEN_KINDS`) gave the token kinds, and a Rust file with
their names and numbers was made from it.

## What should happen

One table says, for each token, its name, its spelling or pattern, whether it is a keyword, and its
ASCII spelling if it has one (`→` and `->`). From it come:

- the keywords and symbols of the Rust lexer and of the one in Heather
- the same part of the tree-sitter grammar
- the table of symbols in the docs

A smaller first step is a test that reads them all and says what is missing where.

Worth reusing: `git show legacy-final-2026-12:lib/lang/lexer/lexer_kinds.hthr` and
`git show legacy-final-2026-12:crates/linked/generated/kinds.rs`.

The text before the move to K1: `git show legacy-final-2026-12:issues/lexical-grammar-as-data.md`.
