---
title: Run Heather's own compiled lexer inside heather
status: open
labels: [self-hosting, lexer, native, lost-in-cutover]
area: heather-in-heather
milestone: [self-lexer]
blocked-by: [heather-lexer-evaluated, native-library-exports-design]
created: 2026-11-10
updated: 2026-12-24
---

Minus wants the lexer that `heather` runs to be written in Heather, compiled by Heather, and linked
into the program (2026-11-10: "lexer in Heather linked directly"). The previous toolchain had this
behind a switch (`HEATHER_LEXER=linked`): one proved function took the file's bytes and the caller's
buffer and wrote the kinds and ends of the tokens. Today `heather` has only the Rust lexer,
`crates/syntax-v2/src/lex.rs`, and the lexer in Heather is only evaluated by the checker.

## What should happen

1. The lexer of [[heather-lexer-evaluated]] compiles with `lib/native`. It takes the bytes and a
   buffer that the caller owns, so it needs no memory of its own.
2. It is linked into `heather` from an object file ([[elf64-structured-image]]), with the Rust lexer
   as the fallback on other systems and as the comparison.
3. The tokens are the same on every file under `lib/` and on random bytes.
4. For an error it gives the place, and the Rust side writes the message, so messages don't change.

A separate program that prints a file's tokens would do as a first step.

## What was learned

- **Speed.** The compiled scanner did 37 MB/s, the Rust lexer 101 MB/s. It took 453 instructions a
  byte at first and about 254 after the optimizer; the Rust lexer took 121. So the code has to get
  faster before this is turned on.
- **Whole files.** The loop over all tokens has to be inside the compiled function.
- **The program that writes the generated file links it**, so a broken file could not be made again.
  There has to be a build without it.

## Done when

`heather check` gives the same results with the compiled lexer on all of `lib/`, and `scripts/perf
ab` shows what it costs.

The text before the move to K1: `git show legacy-final-2026-12:issues/self-lexer-linked.md`.

## From merged issues

- [[self-hosted-lexer]]: Minus (2026-10-31) wanted the lexer before a heap, so a lexer that writes its tokens to the output one by one is fine.
- [[linked-scanner-refusals-and-token-loop]]: The compiled function returned the reason and the place of an error in its result, so a refused file was read only once. The reasons were named in the automaton itself, not in a second table. It stays off by default (Minus, 2026-11-14).
- [[linked-scanner-speed-unmeasured]]: Measure a whole file and not one token at a time, and count instructions for each byte.
