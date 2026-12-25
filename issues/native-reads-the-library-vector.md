---
title: The reader takes RoomVec, the vector of the library
status: open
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

## Since then: `Block<A>` does it from the library's side

`claude/memory-model` (83c5f6d35, 98b4488e0) has a `RoomVec` on `Block<A>`. Its room is a word, the size of the block, and it doubles until a word can't count it any more. **All three things below are gone with that,** and no `Native(f)` needs a new clause. That is the better way, so this one stopped. What is worth keeping from here is how the reader follows a block.

### For whoever joins the two

Read from the code of both, not tried together:

1. **The rule for the order must be switched on.** `Reader::new` sets `self.blocks` if `native::slots::Native::Form::new_block` is there. A program with only `native::blocks` compiles without the rule then: nothing is read earlier, no refusal says where in the source it is, and only the step finds "used by two owners" when the program is built. So ask for either name there and in `no_block`. The best is one module with the forms for both.
2. **`Ty::Block(w)` is the same in both,** and so are the two changes in `choice.rs`. In `machine` and `terms.rs`, and in `type_named` in `forms.rs`, one of the two versions is enough.
3. **`path` and `without_names` aren't needed.** They unfold the types in every key. Here a value is found by its term without the types (`Terms::bare`), so a field of a `Block<u64>` and one of a `Block<BitVec(64)>` are the same already, and so are `Slots<u64, 8>` and `Slots<u64, m>`.
4. **An operation uses up its blocks if it gives one** (`gives.is_block()` in `forms.rs`). So `put`, `get` and `count` in `blocks.hthr` work as they are: `write_block` gives a block, `read_block` and `size_of_block` don't. A new operation that uses a block up and gives none has to be told there.
5. **`place_get` and `place_put` exist only for the rules.** The forms in [slots.hthr](../lib/native/slots.hthr) match `Option::get(xs.slot(i), h)` and `put_at(xs, i, Some(x), h)`, which `Slots` is written with. If `Block` is too, then three rules are left: `take` with a sum, `count` and `length`.
6. **`has_blocks` in `with_memory.rs` looks for the file `std::memory::block`.** A program with `Slots` isn't found by that. `takes_blocks` in `build/native.rs` looks at the code itself.
7. **"Isn't used by one owner after the other" is then a mistake of the reader,** and no longer of the source. The reader refuses with a place, or it takes a second block. A program that changes two versions of one block gets two, and one that only reads the old version needs none ([own_blocks.hthr](../lib/native/examples/own_blocks.hthr), `before` and `versions`).
8. **`placed_in_memory.hthr` isn't needed** if `program_on_linux` stays. Nothing used it, and it went with the join.

Good tests for the join: all of `own_blocks.hthr` and [own_vector.hthr](../lib/native/examples/own_vector.hthr), and `square_in_room` with its reads after a `push`: `let was := v[0]; v.push(x); was + v[0]`.

**Still refused:** a place of the old block that is read after a change, with a proof that only one arm of an `if` has.

## What was missing on 2026-12-25

1. **A result with a `ℕ` that a block has already.** `room` is the number of places of `places`, and `Slots` has the proof of that. So whoever has the block has the room, and the theorem about the result says all of it. The reader should see that a field `n: ℕ` is the size in the type of a later field.
2. **`v.room` as a word.** It is `len(v.places.slots)`, by the same proof, and that is the operation `size_of_block`. Then `v.len < v.room` is a comparison of two words.
3. **A block of `room + (room + 4)` places.** `take_block` gets two words and gives as many places as both together. But it is only allowed with a proof that this is less than 2^64 (`Fine` in [op.hthr](../lib/native/owning/op.hthr)), and `grow` has none.

**1 and 2 are the reader's alone. 3 isn't:** what a program with too large a `take` means belongs to the language. [push-to-memory.md](../docs/native/push-to-memory.md#2-what-the-reader-needs) has the answer: it has run out, as with a heap that is full. So "the code computes `f`" becomes "it computes `f`, or it comes to a `take` of more
places than a word can count". That is in the statement of every `Native(f)`, so the optimizer's theorems and the step that puts the heap in have to say it too. The step has this case already for a full heap.

**Decided against:** a test in the code before each `take`. If it fails, there is nothing that the code could do but run out, and the same clause is needed for that.

*Also possible, without 3:* `RoomVec::push` asks for a proof that the length is less than 2^63. Then all three are the reader's. But each caller has to prove it, and `for x in xs { v.push(x); }` can't: all that is known about a buffer is that it has fewer than 2^64 items.

## Log

- 2026-12-25: Done, all three. `RoomVec` has the fields `room: u64` and `places: Slots<A, room.toNat()>` now, so the rules of `native/slots.hthr` read all of it: `push`, `set`, `v[i]` and `square_in_room` ([squares_in_room.hthr](../lib/native/examples/squares_in_room.hthr)). 1 and 2 went away with that, since the room is a word in the source. 3 needs no clause in what `Native(f)` says: `more_room` stops at the largest word, and `push` leaves a vector as it is whose length has no next word. So the source never takes more places than a word can count, and that is proved where `take` asks for it (`Slots::new<A, more.toNat()>()`).
- 2026-12-25: Open again, for the vector that takes the place of a `Vec`. `RoomVec` with a `u64` goes around 1 to 3, but its `push` does nothing on a vector with 2⁶⁴ − 1 items, so it isn't the same as `Vec::push` without a proof about the length ([the reason, and the split of the work](../docs/native/push-to-memory.md#vec-in-the-source)). For the reader that means: a field `len: ℕ` with `len <= room` beside it is a word, `room: ℕ` is the size of the block in the next field, and a `take` of `room + (room + 4)` places may be too large. The function to try it with is `RawVec::push` in [raw_vec.hthr](../examples/compiler-sketch/raw_vec.hthr), or now the one in [vec/raw.hthr](../lib/std/memory/vec/raw.hthr).
- 2026-12-25: 1 and 2 are done: a field in ℕ is a word if the proofs in the struct say how large it is, and `room` is how many places the block has. 3 is done for a function that is lent nothing: `by read` makes `Asking(f)`, and `RawVec::push`, `reserve`, `extend`, and loops that push are read ([raw_vec.hthr](../lib/native/examples/raw_vec.hthr)). What is left is a function that prints as well, [[native-asks-and-prints]].
- 2026-12-25: 3 is done for functions that print, too ([[native-asks-and-prints]]). `Asking(main)` is there for `last_first` and eight other programs with a `RawVec` in the place of each `Vec`. For the reader this is all. What is left is with the memory: the theorem about a whole program whose `main` is `Asking`.
