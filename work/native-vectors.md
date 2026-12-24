---
title: Let a native program grow a vector safely
reviewed: 2026-12-24
milestone: nc-ownership
---
## Done when
A program can start with room for two items, push enough to grow twice and read every item back. If it runs out of room, it gets an error and can still read what it saved.

## Evidence
`Vec`, `Buffer` and `Slots` are in `lib/std/memory`, as values with their theorems. `lib/std/memory/heap` is a heap in Heather over a given piece of memory: `take`, which may say no, `give`, and how many pages are always enough. Programs with growing vectors run on it in the checker (`region_right` and `six_runs` in `examples/compiler-sketch/memory.hthr`). No compiled program asks it for memory yet.

## Remaining
`push` on the heap as compiled code, giving back after the last use, and `attempt`. These are steps 4 and 5 of the [memory design](../docs/native/memory-design.md#15-the-order-of-work).

## Resume
Step 4 waits for references in the new compiler (assumptions 1, 3 and 6 in §14 of the design). Before that, `Pages::take`, `give` and `new` can be compiled as they are: the reader on `claude/reader` takes them. Count the instructions of `take`.

## Handoff
[Running out of memory](../docs/native/ran-out.md) says how a routine comes back with "ran out", and asks machine code one question. The heap finds a page slowly when there are very many ([[heap-looks-at-every-page]]). See `docs/native/native-heap-arena-design.md` for the reasons behind the old arena, and [[arena-handles-push-and-new-vec]]. Bring the same operations back to the growable map.
