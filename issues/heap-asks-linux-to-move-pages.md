---
title: The heap asks somebody to move pages, and nobody on Linux does it yet
status: open
labels: [library, memory, runtime]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

A block of more than a page needs pages side by side. If the free ones lie apart, the heap calls a `Mover`
([mover.hthr](../lib/std/memory/heap/mover.hthr)):

| | On Linux |
| --- | --- |
| `place(k)` | `mmap` (9) of `k` pages with `PROT_NONE`, private, and no memory behind it |
| `out(p, b, i)` | `mremap` (25) of page `p` to page `i` of the place, with `MREMAP_MAYMOVE`, `MREMAP_FIXED` and `MREMAP_DONTUNMAP` |
| `back(b, i, p)` | the same the other way |
| `done(b, k)` | `munmap` (11) |

There are two movers today: `Alone`, which moves nothing, and a pretended one for the proof. Tried in C on Linux 6.18, all
four do what the table says.

## To agree on, with the session of the outside world

It owns what is assumed of Linux ([the design](../docs/language/outside-world-design.md#7-what-we-assume-about-linux)). The
sentence that the heap needs is the class `Moves`:

> As long as at most `most` pages have a place, there is another place, which nobody has, and pages can be moved to it and
> back. Nothing changes but what was asked for.

- `most` is some 32,000 with the usual `vm.max_map_count` of 65,530, since a page that is elsewhere is at most two of the
  pieces that this number counts. Other pieces of the program come off.
- If a call fails although fewer have a place, the assumption is false. Then the program has to stop with a message.
- `Moves` says nothing about what a page holds after a move.
- `MREMAP_DONTUNMAP` is there since Linux 5.7.

## Done when

`Mover` has an instance for Linux, its four calls are in the trace of a program, and `Moves` is stated as an assumption next
to `Backed`. That is step 7 of [the memory design](../docs/native/memory-design.md#15-the-order-of-work).
