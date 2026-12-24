---
title: Let a native program grow a vector safely
reviewed: 2026-12-23
milestone: nc-ownership
---
## Done when
A program can start with room for two items, push enough to grow twice and read every item back. If it runs out of room, it gets an error and can still read what it saved.

## Evidence
`lib/std/data/vec/vector.hthr` has a vector as an ordinary function on lists, and `ring_buffer.hthr` one of fixed size. The old compiler had a demo that doubled the space for a vector and copied the values. The new one can't ask for memory yet.

## Remaining
Say how a program gets more memory and what it sees when there is none. Give callers a way to reserve space, append and read. Prove what happens to the old values on both success and failure.

## Resume
Write the arena as a lent buffer with a mark: `reserve(arena: &mut Arena, n)` gives a range or refuses. Build push on it, with room for two items at the start, and prove that a refused push changes nothing. All of that checks without the compiler. Then try `by read` on it.

## Handoff
See `docs/native/native-heap-arena-design.md` for the reasons behind the old arena, [[arena-handles-push-and-new-vec]], and §13 and part E of the [compiler's design](../docs/native/compiler-design.md). Bring the same operations back to the growable map.
