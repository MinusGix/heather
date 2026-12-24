---
title: Arithmetic on large numbers, compiled and proved
status: open
labels: [native,self-hosting,kernel,design]
area: heather-in-heather
milestone: [nc-numbers]
created: 2026-11-10
updated: 2026-12-24
---

Minus named large numbers as a good third target for Heather's own compiler, after the lexer and
SHA-256 (2026-11-10). The code is small, the checker relies on it, and each operation has a
specification of one line: the result is the right number.

## What should happen

- The value of a list of words as a `Nat`, lowest word first, in the library.
- Compiled functions that work on words in place: add one, subtract one, compare, multiply by a word
  and add a word, divide by a word. Those are what reading, printing and comparing numbers need. Each
  has a theorem on `Nat`.
- A number can become one word longer or shorter. The caller owns the memory and gets the new length.
- Then general addition and multiplication.

It needs the product of two words and a division of two words by one
([[x86-wide-multiply-and-carry]]), and code that changes memory in place. It doesn't have to run in
constant time. `docs/native/compiler-design.md` part F, one generic routine at `u8`, `u64` and `Nat`,
needs the same functions.

## Done when

These functions are compiled and proved, and give the same answers as the Rust code that the checker
uses today, on random numbers of many lengths.

The text before the move to K1: `git show legacy-final-2026-12:issues/numeral-linked.md`.
