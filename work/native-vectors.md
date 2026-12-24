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
Step 4 waits for references in the new compiler (assumptions 1, 3 and 6 in §14 of the design). Until then: `take` and `give` compile with the reader of `claude/reader` and run from C (`examples/compiler-sketch/heap_for_c.hthr` and `.c`), three times as slow as `malloc`. When that branch is merged, make a test of it. `Pages::new` hits the kernel's nesting limit when its object file is proved, and has to be split.

## Handoff
On 2026-12-24 the heap with master 851b337c6 passed the full `scripts/test`: 1178 passed, 0 failed, 17 ignored (commit e825c7c5e). 134 of its proofs rest on the fast kernel alone ([[small-kernel-opens-numbers-under-succ]]).

[Running out of memory](../docs/native/ran-out.md) says how a routine comes back with "ran out", and asks machine code one question. The heap finds a page slowly when there are very many ([[heap-looks-at-every-page]]). See `docs/native/native-heap-arena-design.md` for the reasons behind the old arena, and [[arena-handles-push-and-new-vec]]. Bring the same operations back to the growable map.
