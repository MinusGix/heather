---
title: The whole lexer in Heather, proved, and compared with the Rust lexer
status: open
labels: [self-hosting, lexer, lost-in-cutover]
area: heather-in-heather
milestone: [self-lexer]
created: 2026-11-07
updated: 2026-12-25
---

**Where it stands, 25 December 2026.** The whole lexer is in [`lib/heather/syntax`](../lib/heather/syntax/token.hthr), proved and compiled:

- `token.hthr`: a table of the kinds and the texts of each, 96 rows. A token is the longest text that some kind has, and of two kinds the first in the table
- `lexer.hthr`: `tokens(text)`, with places in bytes. `right.hthr`: there is exactly one right way to cut a text, and `pieces` finds it (`pieces_iff`)
- `machine.hthr`: the same on bytes, with an automaton of 242 states. The kernel compares its table with the rules (`automaton.hthr`)
- `lex_right.hthr`: what `lex` writes are the pieces of the text, and where they start (`lex::is_right`)
- `compiled.hthr`, and [`hlex FILE`](../examples/world/hlex.hthr), a program that counts the tokens of a file
- [A test](../crates/k1-cli/tests/lexer.rs) compares the compiled lexer with the Rust one: all `.hthr` files, every character of Unicode, 1,000 random texts
- [Twice as fast as the Rust one](../bench/lexer/README.md)

What comes next is the parser: [a plan](../docs/library/parser-in-heather-plan.md).

What is still missing:

- `lex` answers `None` where more than 64 values and braces are open in one line. No theorem says that this is the only reason
- a theorem for `hlex`: its number is `tokens(text).len()`. It needs that a line reads the same whatever stands before it
- the values of numbers and texts, which the Rust lexer leaves to the parser too
- `lib/k1/syntax` still has the old small lexer

## What it was about

`lib/k1/syntax/lexer.hthr` is the lexer in Heather. It is a small function for the tokens that
`lib/k1` itself uses, and turns the rest into `InvalidToken`. It has no theorems, and nothing
compares it with the lexer that everyone uses, `crates/syntax-v2/src/lex.rs`.

The previous library had the whole lexer of its time, and a lot was proved about it:

- each token is the longest one possible (`scan_token_longest`, `token_cut`)
- the text of a number, a string or a slot can be recovered from its token, and the value is the
  right one (`integer_spelling`, `quoted_text_of_bytes`, `lex_values_iff`)
- compiled, it gave the same tokens as the Rust lexer on every Heather file in the repository

## What should happen

- `lib/k1/syntax` reads every token of today's language, with the place of each token in the file.
- A test compares it with `crates/syntax-v2` on every file under `lib/`, and on broken and random
  input. An error must be at the same place in both.
- Theorems say that tokens are in order, don't overlap, and are as long as possible.

The old test used that no token crosses the end of a line, so that one line could be checked at a
time. That kept the theorems small.

This is the reference that a compiled lexer is proved against ([[self-lexer-linked]]).

## Worth reusing

`git show legacy-final-2026-12:lib/lang/lexer/lexer_scan.hthr` (the automaton), `lexer_span.hthr`
(longest match) and the other 26 files in that folder. The tokens have changed since. The way the
proofs go can stay.
That a table's longest match is the longest one is still proved, for any automaton: `lib/std/text/regex/longest.hthr`.
What has to come back is about Heather's own tokens: escapes in text, numbers in base 2, 8 and 16 with their values, and the slot `·`.

The text before the move to K1: `git show legacy-final-2026-12:issues/heather-lexer-evaluated.md`.

## From merged issues

- [[scan-token-end-fits-premise]]: One theorem says that a token ends inside the file. A caller that cuts the text at the token's end relies on it.
