---
title: Four constants added to a word are too much for the optimizer
status: open
labels: [native,optimizer,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn four(x: u64) → u64 { x + 1 + 2 + 3 + 4 }
```

`heather build --export four` says that the kernel needs more than 100 million steps to run the compiler, and "Split the function into shorter ones". It is as short as that.

Steps of the kernel for one function, in millions, with `claude/next` at 622ac901a. `master` at 126d0092e refuses the same ones:

| | Steps | Without `add_later` |
| --- | --- | --- |
| `x + 1 + 2` | 0.9 | 0.6 |
| `x + 1 + 2 + 3` | 8.7 | 1.2 |
| `x + 1 + 2 + 3 + 4` | over 183 | 3.0 |
| `x + 1 + 2 + 3 + 4 + 5 + 6` | over 183 | 21 |
| `x + 1 + 1 + 1 + 1` | 3.3 | |
| `x - 1 - 2 - 3 - 4` | 4.7 | |
| `x + y + z + u + v` | 1.2 | |

At some 180 million the kernel stops with `Overflow`, also if it may take more steps.

## The rules

There are two of them, in [standard.hthr](../lib/native/optimize/standard.hthr). I found out by taking away `rule` from one after the other.

1. `add_later`: `(x + c) + y == (x + y) + c`, where `c` is a constant. If `y` is a constant too, it trades places with `c`. So every order of the constants is written down, and `add_add` adds up every part of each. `add_add` alone puts them together, so `add_later` has nothing to do when `y` is a constant.
2. `mul_add`: `(x + b) * c == x * c + b * c`. An address such as `8 * count + 136 + 18 * (rows + t) + set` gets two more constants from it. One loop that looks at the words at such places (`Pages::top` in [pages.hthr](../lib/std/memory/heap/pages.hthr)) takes 92 million steps as it is, 72 without `add_later`, and 5 without both.

## Why it matters

Whoever keeps a table in memory computes such addresses. It is why the heap can't be compiled at the moment ([[heap-functions-too-large-to-compile]]).

## Done when

`x + 1 + 2 + … + 10` compiles, and the steps grow with the number of constants and not with the number of their orders. `d_page_in` in [[heap-functions-too-large-to-compile]] stays below 15 million.
