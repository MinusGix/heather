---
title: "Compile functions on Nat: machine words where the values fit, large numbers otherwise"
status: open
labels: [native,compiler,datarepr]
area: heather-in-heather
milestone: [nc-numbers]
created: 2026-10-31
updated: 2026-12-24
---

```heather
fn f(n: Nat) → Nat { n + 1 }
```

`by read` refuses this: "`read` can't make code for `Nat`: the function gives something of
this type back, and no register or buffer holds it." So a function written with the numbers
that proofs like has to be written again with `u64`, and its theorems carried over.

[The compiler's design](../docs/native/compiler-design.md) (§5, "Numbers") has four ways to use
numbers, and this is the second and the fourth:

- `Nat` **with a proof that the values fit** becomes machine words. `f` with `h: n < 1000` is
  one `add`. The proof is a fact that the optimizer finds, and no special notation.
- `Nat` **with no limit** becomes our own large numbers: a small value lies in the word itself,
  and only a large one in memory.

**It never wraps silently.** If a value might not fit and there is no large number to fall back
on, the message names the operation and the missing bound. A program that would rather stop than
use memory can ask for that: then its theorem says "the right answer, or it stopped at an overflow".

## Done when

`fn f(n: Nat, h: n < 1000) → Nat { n + 1 }` compiles to one addition, and a factorial over `Nat`
gives the right answer for 100 and has the usual theorem, which mentions running out of memory.

## What it assumes from elsewhere

- **[[datarepr-separation]]** owns representations that users add.
- **[[arena-handles-push-and-new-vec]]** owns memory.

The text before the move to K1: `git show legacy-final-2026-12:issues/runtime-nat-checked-arithmetic.md`.
