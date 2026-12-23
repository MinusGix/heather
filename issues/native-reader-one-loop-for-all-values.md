---
title: The reader makes a loop for each value that a loop gives back
status: open
labels: [k1,native,reader]
area: heather-in-heather
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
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

**Done when** `sort_native` and `planned_native` compile (`(compile_native(…)).ok = true` by `Refl()`), and
`sum` has one loop.
