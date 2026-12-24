---
title: Compile take, give and Pages::new of the heap
status: open
labels: [native,optimizer,memory]
area: heather-in-heather
milestone: [nc-ownership]
blocked-by: [optimizer-sums-with-constants]
created: 2026-12-24
updated: 2026-12-24
---

The heap in [pages.hthr](../lib/std/memory/heap/pages.hthr) is the first user of its compiler that is larger than an example. With `claude/next` at 29042e699, `heather build` refuses all three functions of [heap_for_c.hthr](../examples/compiler-sketch/heap_for_c.hthr): "takes more than the 100 million steps that one proof may take. Split the function into shorter ones".

That isn't the reason. The optimizer goes through all forms of each constant, and an address in the heap's table has several constants. [[optimizer-sums-with-constants]] has the cause and a change of 20 lines. With it all three compile, and [heap_for_c.c](../examples/compiler-sketch/heap_for_c.c) runs them.

Steps of the kernel in millions, for 32 pages:

| | Now | With the change | Instructions |
| --- | --- | --- | --- |
| `some_used` | 4.7 | 4.8 | |
| `place_in` | 6.6 | 6.8 | |
| `draw`, one class | 13 | 13 | 69 |
| `put_page` | 13 | 11 | 64 |
| `page_in` | 102 | 5.0 | 26 |
| `place_for` | over 180 | 18 | 71 |
| `settle` | over 180 | 56 | 181 |
| `mark` | over 180 | 64 | 197 |
| `give`: `class_of`, two tests and `mark` | over 180 | 56 | 196 |
| `take`: `class_of`, `place_for`, two tests and `mark` | over 180 | 99.3 | 279 |
| `Pages::new` | over 180 | 42 | 132 |

`give` looked as if it cost far more than its parts. It has a test that the page is there (`p < 32`). After that test `p >> 6` is 0, so the address of the word on top is a constant, and the optimizer finds that out late. A constant found late has the most forms.

## What is left

`take` is only just below the limit. If the change to the optimizer doesn't leave more room, `settle` and `place_for` can be routines of their own with `register native`, which `take` and `give` call. I haven't tried whether a `Pages(count)` can be passed to such a routine and come back.

A loop with a known number of rounds inside another is a separate thing: [[loop-with-known-rounds-inside-a-loop]].

## Done when

The three compile with the compiler of `master`, and [heap_for_c.c](../examples/compiler-sketch/heap_for_c.c) is a test that runs with the others.
