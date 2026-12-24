---
title: Code for a type inside of another type takes too many steps to prove
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word; import native::native; import native::forms;
inductive Color { Red, Green }
inductive Move { Stay, Go(by: u64, how: Color) }
fn color(x: u64) → Color { if x == 0 { Red } else { Green } }
fn move(x: u64) → Move { if x == 0 { Stay } else { Go(x, color(x - 1)) } }
fn same_color(a, b: Color) → Bool { match a { Red => match b { Red => true, Green => false }, Green => match b { Red => false, Green => true } } }
fn same(a, b: Move) → Bool {
    match a {
        Stay => match b { Stay => true, Go(_, _) => false },
        Go(x, c) => match b { Stay => false, Go(y, d) => x == y && same_color(c, d) }
    }
}
fn moves(x, y: u64) → Bool { same(move(x), move(y)) }
```

`heather run` of `moves`:

> cannot compile moves: the kernel has to run the compiler for the proof, and this one takes more than the 100 million steps that one proof may take. Split the function into shorter ones

It is read, so the limit is only the proof. With one level less (`inductive Side { L, R(by: u64) }`, or `Color` alone) it compiles. `move(x) == Go(m, Red)` is too much as well.
What `generate decidable_eq(Move);` makes has the same shape as `same` and the same limit. Found with that, 2026-12-24.

I don't know yet whether the reader makes one copy of the rest for each way through the tests or whether the passes over it cost so much. The count of operations tells.

## Done when

`moves` compiles, and the number of steps grows with the size of the function.
