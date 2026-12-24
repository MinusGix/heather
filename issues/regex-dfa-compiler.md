---
title: Compile a regular expression into a fast matcher with a proof
status: open
labels: [native, compiler, dsl, lost-in-cutover]
created: 2026-11-01
updated: 2026-12-24
area: heather-in-heather
milestone: [nc-programs]
---

Someone writes a regular expression and wants a fast matcher with a proof. The previous toolchain
did this with one line:

```
native_matcher def ident = "[a-z_][a-z0-9_]*";
```

It gave a compiled function `ident_run` that C could call, one that finds the longest match, and a
theorem that `ident_run(s) = 1` exactly on the strings that the expression describes. It understood
UTF-8, stopped as soon as no match was possible, and was faster than RE2 on short inputs
(`docs/native/regex-benchmarks.md`).

Today `lib/std/text/regex` still has the expressions, their meaning, the automaton, the checked
table, longest match and UTF-8. The declaration, the function that walks the table, and the compiled
code are gone.

## What should happen

`docs/native/compiler-design.md` §15 treats this as a small language: a regular expression that is
known when the program is compiled becomes ordinary Heather code, which the one compiler compiles.

1. A declaration that makes the table and proves it right, and says why if the expression doesn't
   parse. One proof for the whole table is too large from about a dozen states on, so it has to be
   one per row.
2. A function over the table with its theorem, for whole strings and for the longest match.
3. The table as constants in the code. The new compiler has no tables of constants yet.
4. The run stops in a state from which nothing is accepted. Without that, a megabyte with a wrong
   first byte takes milliseconds.

Expressions that are only known when the program runs can wait.

## Worth reusing

`git show legacy-final-2026-12:lib/std/text/regex/native.hthr` and `matcher.hthr` beside it: the
layout (each entry is the offset of the next row, so there is no multiplication), `Table::run_words`,
`Table::scan_words`, `Regex::scan_stop_denotes` and the generator.
`git show legacy-final-2026-12:examples/owned-native/matchers.hthr` has the examples.

The text before the move to K1: `git show legacy-final-2026-12:issues/regex-dfa-compiler.md`.
