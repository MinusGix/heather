---
title: The reader takes RoomVec, the vector of the library
status: closed
labels: [native,tactics]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-25
updated: 2026-12-25
---

`Slots<u64, n>` is read as a block of memory ([the design](../docs/native/compiler-design.md#7-reading-a-function), at "A block of one's own"). The next program is `square_in_room` in
[programs.hthr](../lib/std/memory/vec/room/programs.hthr), on [`RoomVec`](../lib/std/memory/vec/room.hthr). Tried on 2026-12-25:

| | |
| --- | --- |
| `(RoomVec::with_room<u64>(n)).len` | read, and no block is taken for it |
| `v[i]` | read: a test that says what the proof knows, and one load |
| `v.set(i, x, low)`, `v.push(x)` | refused: "the function gives something of this type back, and no register or buffer holds it", about the `ℕ` in `room` |
| `square_in_room(n, k)` | refused: "no word holds this number", about `v.room` in `RoomVec::ready` |

[own_vector.hthr](../lib/native/examples/own_vector.hthr) is a vector that is read as a whole, with `push` and a larger block. It differs in two things: its `room` is a `u64`, and `push` asks for a proof that the room is less than a million.

## Three things are missing

1. **A result with a `ℕ` that a block has already.** `room` is the number of places of `places`, and `Slots` has the proof of that. So whoever has the block has the room, and the theorem about the result says all of it. The reader should see that a field `n: ℕ` is the size in the type of a later field.
2. **`v.room` as a word.** It is `len(v.places.slots)`, by the same proof, and that is the operation `size_of_block`. Then `v.len < v.room` is a comparison of two words.
3. **A block of `room + (room + 4)` places.** `take_block` gets two words and gives as many places as both together. But it is only allowed with a proof that this is less than 2^64 (`Fine` in [op.hthr](../lib/native/owning/op.hthr)), and `grow` has none.

**1 and 2 are the reader's alone. 3 isn't:** what a program with too large a `take` means belongs to the language. [push-to-memory.md](../docs/native/push-to-memory.md#2-what-the-reader-needs) has the answer: it has run out, as with a heap that is full. So "the code computes `f`" becomes "it computes `f`, or it comes to a `take` of more
places than a word can count". That is in the statement of every `Native(f)`, so the optimizer's theorems and the step that puts the heap in have to say it too. The step has this case already for a full heap.

**Decided against:** a test in the code before each `take`. If it fails, there is nothing that the code could do but run out, and the same clause is needed for that.

*Also possible, without 3:* `RoomVec::push` asks for a proof that the length is less than 2^63. Then all three are the reader's. But each caller has to prove it, and `for x in xs { v.push(x); }` can't: all that is known about a buffer is that it has fewer than 2^64 items.

## Log

- 2026-12-25: Done, all three. `RoomVec` has the fields `room: u64` and `places: Slots<A, room.toNat()>` now, so the rules of `native/slots.hthr` read all of it: `push`, `set`, `v[i]` and `square_in_room` ([squares_in_room.hthr](../lib/native/examples/squares_in_room.hthr)). 1 and 2 went away with that, since the room is a word in the source. 3 needs no clause in what `Native(f)` says: `more_room` stops at the largest word, and `push` leaves a vector as it is whose length has no next word. So the source never takes more places than a word can count, and that is proved where `take` asks for it (`Slots::new<A, more.toNat()>()`).
