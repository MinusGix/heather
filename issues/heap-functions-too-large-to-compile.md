---
title: Compile take, give and Pages::new of the heap
status: open
labels: [native,reader,optimizer,memory]
area: heather-in-heather
milestone: [nc-ownership]
blocked-by: [optimizer-sums-with-constants]
created: 2026-12-24
updated: 2026-12-24
---

The heap in [pages.hthr](../lib/std/memory/heap/pages.hthr) is the first user of its compiler that is larger than an example. On 2026-12-24 `take` and `give` compiled with the reader of `claude/reader` at that time, and ran from C. With `master` at 126d0092e and at 888c01e0d they don't:

| `heather build` | says |
| --- | --- |
| `take`, `give` of [heap_for_c.hthr](../examples/compiler-sketch/heap_for_c.hthr) | takes more than the 100 million steps that one proof may take. Split the function into shorter ones |
| `Pages::new`, all of it | the same |
| `Pages::new` without its last loop | the kernel reached its nesting limit before it could decide this declaration |

The messages say what to do, but that isn't the reason: `page_in` alone is refused, and it is 26 instructions. Here are the parts, for 32 pages. The steps are the kernel's, in millions, with `claude/next` at 622ac901a, which is on `master` now. "Without" is without the two rules in [[optimizer-sums-with-constants]].

| | Steps | Without | Instructions |
| --- | --- | --- | --- |
| `clear`, for `n` words | 2.4 | 2.4 | 11 |
| `some_used` | 4.7 | 4.7 | |
| `place_in` | 6.6 | 6.4 | |
| `draw`, one class | 13 | 13 | 69 |
| `put_page` | 13 | 12 | 66 |
| `page_in` | 102 | 13 | 26 |
| `place_for` | over 180 | 35 | 71 |
| `settle` | over 180 | 42 | 183 |
| `mark` | over 180 | 50 | 199 |
| `give`: `class_of`, two tests and `mark` | over 180 | over 180 | |
| `take`: `class_of`, `place_for`, two tests and `mark` | over 180 | over 180 | |
| in `new`: `draw` for `n` classes | 26 | 23 | |
| the same for all 17 | nesting limit | nesting limit | |
| in `new`: `put_page` for `n` pages | over 180 | 26 | 66 |
| the same for all 32 | over 180 | 177 | |

## What is in the way

1. **Two rules of the optimizer** make every order of the constants in an address: [[optimizer-sums-with-constants]]. This is most of it.
2. **A number of rounds that is known** costs more, and not less: 177 for 32 pages and 26 for `n`. For the 17 classes it is the elaborator that runs the loop in the middle: [[loop-with-known-rounds-inside-a-loop]].
3. **`give` costs far more than its parts.** `mark` with the class worked out from the size takes 62, and `give` has only two tests more. I haven't looked for the reason.

## What I would do in the heap

Make routines of their own out of `settle` and `place_for`, with `register native`, so that `take` and `give` call them. That is of no use before 1, since these two are refused as well. I haven't tried whether a `Pages(count)` can be passed to such a routine and come back.

## Done when

`take`, `give` and `Pages::new` compile, and [heap_for_c.c](../examples/compiler-sketch/heap_for_c.c) is a test that runs with the others.
