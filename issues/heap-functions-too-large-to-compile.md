---
title: Compile take, give and Pages::new of the heap
status: closed
labels: [native,optimizer,memory]
area: heather-in-heather
milestone: [nc-ownership]
blocked-by: [optimizer-sums-with-constants]
created: 2026-12-24
updated: 2026-12-24
---

The heap in [pages.hthr](../lib/std/memory/heap/pages.hthr) is the first user of its compiler that is larger than an example. `heather build` refused all three functions of [heap_for_c.hthr](../examples/compiler-sketch/heap_for_c.hthr), since their proofs took more than 100 million steps. The reason was [[optimizer-sums-with-constants]].

They compile now, and the test `the_heap_runs_in_c` runs them from C. Millions of steps for the whole compiler, with 32 pages:

| | Steps | Instructions for 3 words |
| --- | --- | --- |
| `Pages::new` | 35 | 26,622, for all pages |
| `take` | 71 | 178 |
| `give` | 44 | 128 |

`take` has room for about a third more. If a heap needs more than that, `settle` and `place_for` can be routines of their own with `register native`. I haven't tried whether a `Pages(count)` can be passed to such a routine and come back.

A loop with a known number of rounds inside another is a separate thing: [[loop-with-known-rounds-inside-a-loop]].
