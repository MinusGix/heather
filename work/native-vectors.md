---
title: Let a native program grow a vector safely
reviewed: 2026-12-24
milestone: nc-ownership
---
## Done when
A program can start with room for two items, push enough to grow twice and read every item back. If it runs out of room, it gets an error and can still read what it saved.

## Evidence
`Vec`, `Buffer` and `Slots` are in `lib/std/memory`, as values with their theorems. `lib/std/memory/heap` is a heap in Heather over a given piece of memory: `take`, which may say no, `give`, blocks of any size, and how many pages are always enough. `lib/std/memory/store` is a program on it: a hash table that grows, and a server with 1 MiB that says `busy` when it is full (`server_right`). If free pages lie apart, Linux moves them (`Shelves`, `linux_server_right`). They run in the checker. No compiled program asks the heap for memory yet.

## Remaining
`push` on the heap as compiled code, giving back after the last use, and `attempt`. These are steps 4 and 5 of the [memory design](../docs/native/memory-design.md#15-the-order-of-work).

## Resume
Step 4 waits for references in the new compiler (assumptions 1, 3 and 6 in §14 of the design), and for the compiler to take the functions of the heap: it refuses `take`, `give` and `Pages::new` at the moment. [[optimizer-sums-with-constants]] has the cause and a change of 20 lines, for the optimizer session. With it all three compile. Then make a test of `examples/compiler-sketch/heap_for_c.c`.

## Handoff
On 2026-12-24 the heap with `Shelves` and the server on it, with master e75d0cda6, passed the full `scripts/test`: 1207 passed, 0 failed, 17 ignored (commit 2a13656aa). 413 of the proofs rest on the fast kernel alone ([[small-kernel-opens-numbers-under-succ]]). The machine's side of the two calls to Linux is asked for in [[heap-asks-linux-to-move-pages]].

[Running out of memory](../docs/native/ran-out.md) says how a routine comes back with "ran out", and asks machine code one question. See `docs/native/native-heap-arena-design.md` for the reasons behind the old arena, and [[arena-handles-push-and-new-vec]]. Bring the same operations back to the growable map.
