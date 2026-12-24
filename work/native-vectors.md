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
A heap that asks Linux when it has no room left, which is what a program gets if it says nothing. It is being built on `claude/memory-model`. Then giving back after the last use, and `attempt`. These are steps 4 and 5 of the [memory design](../docs/native/memory-design.md#15-the-order-of-work).

## Resume
Step 4 waits for references in the new compiler (assumptions 1, 3 and 6 in §14 of the design). The compiler takes `take`, `give` and `Pages::new` of the heap, and a test runs them from C (`the_heap_runs_in_c`).

## Handoff
On the same day `print_primes_on<M: Memory>` was written once for three memories: one that asks Linux, a fixed room, and an arena ([one page about it](../docs/native/program-memory.md)). All three are proved in the source, and the fixed room is compiled. With `claude/next` 5a7dd570b the full `scripts/test` passed on c8ea7efa3: 1300 passed, 0 failed, 12 ignored.

On 2026-12-24 a program with a growing list in a fixed room went all the way to a file that Linux starts ([primes](../lib/native/examples/primes/file.hthr)), with a theorem about it. With `claude/next` ee5aa96e1 the full `scripts/test` passed: 1272 passed, 0 failed, 12 ignored (commit e6c5930e6). Many of its proofs rest on the fast kernel alone ([[small-kernel-opens-numbers-under-succ]]). The machine's side of the two calls to Linux is asked for in [[heap-asks-linux-to-move-pages]].

[Running out of memory](../docs/native/ran-out.md) says how a routine comes back with "ran out", and asks machine code one question. See `docs/native/native-heap-arena-design.md` for the reasons behind the old arena, and [[arena-handles-push-and-new-vec]]. Bring the same operations back to the growable map.
