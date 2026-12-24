---
title: "`have h: P → a = b := …` doesn't parse"
status: closed
labels: [syntax,have]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

    theorem t(a, b: Nat, h: a = b): a = b { have k: a = a → a = b := λ _ => h; k(Refl()) }

The parser says ``expected ;, found `:=` ``, at the second `:=`. With parentheses around the statement, or without the arrow, it works.
A `let` with such a type is refused too, with `expected type`. The same happens with `∧` and `↔`: `have k: a = a ∧ a = b := …`.

A function that gives a statement has the same trouble, but only with parentheses around it, and then `(a = a → (a = b))` is what works:

    fn Q(a, b: Nat) → Sort { (a = a → a = b) }

`have k := h;` without a statement is refused as well (``expected typed `have` requires `: T` ``). For a call such as
`have small := bound(n, h);` the type is known, and writing it is often longer than the proof.

## Done when

`t` and `Q` check, and `have k := p;` is allowed or the message says why it isn't.

## Log

- 2026-12-24: Done, with [[equation-where-the-parser-stops]]. `have k := h;` without a statement checks too.
