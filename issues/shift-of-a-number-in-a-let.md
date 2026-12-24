---
title: `let all = 1 << n;` is a shift of a natural number, whatever `all` is used for
status: open
labels: [elaborator,numbers,ergonomics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;

fn full(n: u32) → u32 {
    let all = 1 << n;
    all - 1
}
```

> error: `<<` has no meaning on `Nat`. Give it one with an instance of `Operator::Shift` from `std::num::operators`

`1 + n` works, since both sides have one type. The count of a shift can have another type than the word, so `n` says nothing about `1`, and it is read as a natural number at once. `(1 << n) - 1` as the result of a function works too, since there the type is known.
`let all: u32 = 1 << n;` is what one has to write today, as in [queens](../bench/programs/queens/queens.hthr).

## What should happen

One of these, the first if it is cheap:

- The type of `1` stays open until the `let` is used, as in Rust.
- The message says what to write: "nothing says what kind of number `1` is here. Write `let all: u32 = 1 << n`". An instance for `Nat` would help nobody here.

**Done when** the function above checks, or the message says this.
