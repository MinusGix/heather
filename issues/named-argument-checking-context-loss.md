---
title: Name any argument in a call
status: open
labels: [frontend, elaboration, syntax, proofs, ergonomics, lost-in-cutover]
area: language
created: 2026-08-31
updated: 2026-12-24
---

A call can't name an ordinary argument:

```heather
fn window(xs: List<Nat>, start, width: Nat) → Nat { … }
window(xs, width = 3, start = 0)
```

    there is no parameter `width` here. If this argument is an equation, write it in parentheses: `(width = …)`

Names work only for `{implicit}` parameters and those with a default. So the reader of `window(xs, 0, 3)` has to look up which number is which, and a theorem with nine hypotheses can't be called with the two that need explaining named. The old checker took any parameter by name, in any order, with the rest by position: `f(xs, i, lt := h)`.

The [cut list](../docs/kernel/k1-language-cut-list.md) settled with Minus on December 20 keeps this: "named, reordered, and full dependent default parameters". So it is unfinished work, not a cut.

## What should happen

`f(xs, width = 3, start = 0)`: arguments without a name fill the parameters from the left, and named ones the rest. A name that isn't a parameter is refused with the list of names, and a parameter given twice is refused too. A named argument is checked against the type of its parameter, exactly as one by position is. The old checker failed at that for a while: `head := ⟨a, b⟩` said that it knew no type.

Changing a parameter's name can then break callers. That is also so today for defaults.

## Done when

`window` works in both orders, `⟨…⟩`, `Refl()` and `_` work as named arguments, and the message for a wrong name lists the right ones.

The text before the move to K1: `git show legacy-final-2026-12:issues/named-argument-checking-context-loss.md`.
