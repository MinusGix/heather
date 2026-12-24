---
title: Accept a flat tuple as an expression
status: open
labels: [k1,elaborator,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A tuple that is written flat is refused, although a flat pattern is accepted for the same type:

```heather
import std::core;
fn f(x: Nat) → Pair<Nat, Pair<Nat, Nat>> { (x, x, x) }    // error: unsupported expression
fn g(p: Pair<Nat, Pair<Nat, Nat>>) → Nat { match p { (a, b, c) => b } }
```

`(x, (x, x))` works. In `lib/native/object/write.hthr` a row of the section table has ten columns, and needs ten nested parentheses.

**Done when** `(a, b, c)` means `(a, (b, c))`, as in patterns.
