---
title: Two types are called `Buffer`
status: open
labels: [library,memory]
area: mathematics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

| | Its value | `n` is |
| --- | --- | --- |
| `Buffer(A, n)` in [lib/std/data/list/buffer.hthr](../lib/std/data/list/buffer.hthr) | a list with **at least** `n` items | how far one may write, as in `to[i]` with `i < n` |
| `Buffer<A>(n)` in [lib/std/memory/buffer.hthr](../lib/std/memory/buffer.hthr) | a list with **at most** `n` items | the room that it has |

The first is for a program that is lent memory by its caller. Two files use it: [buffers.hthr](../lib/native/examples/buffers.hthr) and [sort.hthr](../lib/native/examples/sort.hthr).
The second holds its own memory. It is the one of the [memory design](../docs/native/memory-design.md#7-what-new-memory-holds), which Minus agreed to (question 116).

A file that imports both gets an error where it says `Buffer`.

## Done when

One of them has another name. I would rename the first, since what it says is that a list is long enough, for example `AtLeast(A, n)`. It belongs to the compiler's examples, so that session should do it.
