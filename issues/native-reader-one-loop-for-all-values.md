---
title: The reader makes a loop for each value that a loop gives back
status: closed
labels: [k1,native,reader]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-12-23
updated: 2026-12-24
---

`by read` (`lib/native/read.hthr`) reads a loop with several results once per result. The
others are thrown away each time. In the machine code of the [examples](../lib/native/examples),
`sum` has its loop twice and `lower_bound` three times.

It is more than slow. The in-place `sort` can't be compiled at all. Its inner loop gives back the
buffer and an index. The first copy changes the buffer, and the second starts again from the old
one, which no longer exists. `planned` in `examples/shapes.hthr` is refused for the same reason: the match
on a value that isn't stored is read twice, and the second time is after a store.

[Section 10 of the design](../docs/native/compiler-design.md) has the numbers: one loop halves the time of
`sum`. It recommends that the reader does it, as it knows that the values come from one loop.

It isn't only about loops with several results. Dumping the code of small functions that keep their list in a `Buffer` showed two copies, though
only the buffer comes out, for:

- a `for` in a `for`,
- a call in a loop, when the routine returns a `Buffer`,
- a loop in a routine that returns a `Buffer` and not its `items`,
- an `if` in a loop, with stores in one arm.

A single loop that returns `to.items` is read once. The [ownership design](../docs/language/ownership-k1-design.md) needs all of these read once, since a second copy starts from a
buffer that the first has changed.

**Done when** the four cases above are read once, `sort::native` and `planned::native` compile (`(compile_native(…)).ok = true` by `Refl()`), and
`sum` has one loop.

**Done** on 2026-12-24. The reader remembers what has run under the expression that the source has for it, for loops, calls and
matches alike. [once.hthr](../lib/native/examples/once.hthr) counts what is in the code: `sum` has one loop, `sort` two. It also has a loop in a
loop, a call in a loop that gives back a `Buffer`, a loop whose result is a `Buffer`, and a store in one arm of an `if`. `sort_compiles` and `planned_compiles` are in
[machine.hthr](../lib/native/examples/machine.hthr). `planned` needed a change in the choice of instructions as well: what may have changed is now followed for each way through the code.

## From merged issues

- [[owned-sort-u64-linking-cost]]: When `sort` compiles, compare it with Rust's insertion sort and `sort_unstable` on random, sorted, reversed and equal elements, 256 and 4096 of them.
- [[runtime-loop-read-twice-runs-twice]]: A small case: a loop that counts `a` and `b`, followed by `a + b`. `by read` accepts it.
