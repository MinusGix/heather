---
title: Let a native program grow a vector safely
reviewed: 2026-12-24
milestone: nc-ownership
---
## Done when
A program can start with room for two items, push enough to grow twice and read every item back. If it runs out of room, it gets an error and can still read what it saved.

## Evidence
`Vec`, `Buffer` and `Slots` are in `lib/std/memory`, as values with their theorems. `lib/std/memory/heap` is a heap in Heather over a given piece of memory: `take`, which may say no, `give`, blocks of any size, and how many pages are always enough. `lib/std/memory/store` is a program on it: a hash table that grows, and a server with 1 MiB that says `busy` when it is full (`server_right`). If free pages lie apart, Linux moves them (`Shelves`, `linux_server_right`). A compiled program gets its memory from Linux, as much as it needs, and nobody writes a size: `heather build` makes one from [the primes](../lib/native/examples/primes/on_linux.hthr), with a theorem about the file. It has the memory in its hands, `memory: &mut Growing`.

## Remaining
`Vec` in the place of `RoomVec`: the reader puts one in for the other by [a rule](../docs/native/push-to-memory.md#one-program-all-the-way), and the theorems for that are there. A program with a vector that takes the arguments of the command line. Vectors of bytes and of vectors. Then `attempt`. These are steps 4 and 5 of the [memory design](../docs/native/memory-design.md#15-the-order-of-work).

## Resume
A program with a vector gets its memory from Linux, and says nothing about it: [`last_first`](../lib/native/examples/last_first.hthr), and [how it works](../docs/native/program-memory.md#a-program-that-says-nothing-about-memory). Of [the list](../docs/native/push-to-memory.md#it-runs-and-what-is-missing-for-a-vec-in-the-source), 1, 3, 7 and 8 are done. The memory's side goes on with the arguments: `Standalone::Does` wants one result for the same texts, and `starts_in_memory` says "some result". Then 9, a loop over the items without a call for each. A program that computes for long with a number in its source [can't be compiled](../issues/constant-in-main-is-computed-by-the-kernel.md), with or without a vector (question 122).

## Handoff
Later on 2026-12-24: a routine can have a second entrance ([[entrances-in-a-program-in-pieces]]), so code that knows the start and the size of its memory works on memory that gets longer. `Watched` counts what a program asks for: the primes below 500 ask six times (`asks_six_times`), and `squares(n)` once (`squares_ask_once`). The system calls for files and the one for memory are side by side in the compiler. `main` can have its arguments, an input or a disk, the memory, and both outputs. If memory runs out, there is one ending, `errors.out_of_memory()`, and one theorem for it, `AllOrOutOfMemory(main, ran, why)`.

On the same day `print_primes_on<M: Memory>` was written once for three memories: one that asks Linux, a fixed room, and an arena ([one page about it](../docs/native/program-memory.md)). All three are proved in the source, and the fixed room is compiled. With `claude/next` 5a7dd570b the full `scripts/test` passed on c8ea7efa3: 1300 passed, 0 failed, 12 ignored.

On 2026-12-24 a program with a growing list in a fixed room went all the way to a file that Linux starts ([primes](../lib/native/examples/primes/file.hthr)), with a theorem about it. With `claude/next` ee5aa96e1 the full `scripts/test` passed: 1272 passed, 0 failed, 12 ignored (commit e6c5930e6). Many of its proofs rest on the fast kernel alone ([[small-kernel-opens-numbers-under-succ]]). The machine's side of the two calls to Linux is asked for in [[heap-asks-linux-to-move-pages]].

[Running out of memory](../docs/native/ran-out.md) says how a routine comes back with "ran out", and asks machine code one question. See `docs/native/native-heap-arena-design.md` for the reasons behind the old arena, and [[arena-handles-push-and-new-vec]]. Bring the same operations back to the growable map.
