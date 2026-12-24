---
title: Two system calls for the heap, which moves pages with Linux
status: open
labels: [library, memory, runtime]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

A block of more than a page needs pages side by side. If the free ones lie apart, Linux gives them other addresses, and no
word is copied. The heap's side is written and proved: `Shelves` in
[shelves.hthr](../lib/std/memory/heap/shelves.hthr), with every place in memory that the program has from the beginning. What
is missing is the machine's side, two calls. They need a few lines in `lib/x86/Thread` and `lib/std/world`, which belong to
"Files, terminal and clock".

## The two calls

| | Number | Registers | What it changes |
| --- | --- | --- | --- |
| `move_page(from, p, to, q)` | 25, `mremap` | rdi: the page now. rsi = rdx = 4096. r10 = 7 (`MAYMOVE`, `FIXED`, `DONTUNMAP`). r8: the page it becomes | 4096 bytes from rdi on, and 4096 from r8 on |
| `fresh_pages(row, p, k)` | 9, `mmap` | rdi: the first page. rsi = 4096 · k. rdx = 3. r10 = 0x4032 (`PRIVATE`, `ANONYMOUS`, `FIXED`, `NORESERVE`). r8 = -1. r9 = 0 | rsi bytes from rdi on |

After both, every page can be read and written as before. So what a thread may do with its memory stays the same for the
whole run, and `Rights` don't change.

## What is assumed

The two laws of the class `PageCalls`, and nothing else:

> A call changes the bytes that it names, and no others.

That is what [`Linux.hthr`](../lib/x86/Thread/Linux.hthr) assumes of every call. The first draft asked for more, and all of
it is gone:

- *That there always is another place.* It is a theorem now (`never_full` in
  [places.hthr](../lib/std/memory/heap/places.hthr)).
- *That the page really moves.* No promise speaks of what new memory holds. If Linux refuses, the block is right all the
  same. It uses the page that is at that address already, so the program takes a page of memory more.
- *How many pages can be away at one time.* It follows from the last point that no number is needed.

`State::on_linux` is a heap with it, and `linux_server_right` in [fixed.hthr](../lib/std/memory/store/fixed.hthr) is the server
in 1 MiB, for whatever Linux answers.

## Asked of the outside world

1. **`Fills` with two pieces.** `move_page` changes the page it comes from as well: zeros stay behind there.
2. **Two lines in `services`,** which are only for these flags. With others the same numbers do very different things.
   `munmap` isn't needed, nor any other flag.
3. **Something that the calls are about.** `About` has `process`, `disk`, `clock` and `file(n)`. A `memory` beside them
   would do, about which a theorem on `main` says nothing: which calls the heap makes depends on how memory is used, and
   nobody wants that in the meaning of `grep`.
4. **A request without addresses,** as `read` says only how much room there is. `Request::other` has the registers in it, and
   so the addresses of the program's memory. `Reply.bytes` can say what the changed pages hold.

Then `PageCalls` has an instance whose laws hold by definition, and the two routines go to the others that are written by
hand (`lib/native/given.hthr`). Each gets a pointer and a length, and does nothing if the row doesn't have the page.

**After an error the routine has one more thing to do.** Linux 6.18 counts the pieces of address space before it touches
anything (`check_mremap_params` in its `mm/mremap.c`), so after that refusal both pages are as before. Later it unmaps page `q`,
and then it can still fail, for want of memory of its own. The page `p` has its words also then, but `q` is gone. So after an
error the routine asks for a fresh page there. If that is refused too, it stops the program with a message.

## Tried in C

[shelves.c](../examples/compiler-sketch/shelves.c) does the same on Linux 6.18, with a heap of 256 pages:

- 260,292 moves, none refused, and every word was where it should be. A move took 2 to 3 µs.
- The program has 25 pieces of address space at the beginning. While pages are away it had up to 586, and after they are back
  up to 488. Linux allows 65,530 (`vm.max_map_count`). Without `fresh_pages` there were 2,584, and more with each new place.
- With pages moved until Linux says no, 1000 of 1000 refused moves left both pages as they were.

So up to a heap of some 20,000 pages, 80 MiB, the number of pieces is no matter. Beyond that Linux may refuse some moves, and
then the program takes more memory than its room says. A larger `vm.max_map_count` helps.

- The places are addresses for 2 · 256 · 8 pages, 16 MiB for a heap of 1 MiB. Linux gives a program so many without a word if
  `vm.overcommit_memory` is 0 or 1. With 2 it counts them as memory.
- `MREMAP_DONTUNMAP` is there since Linux 5.7.

## Done when

`PageCalls` has an instance for Linux, its two calls are in the run of a program, and `linux_server_right` is about that
program. That is a part of step 7 in [the memory design](../docs/native/memory-design.md#15-the-order-of-work).
