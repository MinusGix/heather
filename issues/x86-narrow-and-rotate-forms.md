---
title: Byte swaps as single instructions, and rotates by a count that isn't known
status: open
labels: [x86, native, compiler, function-ir, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-11-10
updated: 2026-12-24
---

A hash function reads words with the bytes in reverse order. The processor has one instruction for
it, and `lib/native/op.hthr` has no operation for it. In the race's `sha256_block` a word of the message
takes four loads, three shifts and three `or`s.

Rotates are done: `Op::shift` with `Shift::rotate_right`, the library's `rotr` is read as that, and the
optimizer finds it in two shifts by constants ([[rotate-idiom-pass]]).

## What should happen

- **Byte swap** at 32 and 64 bits. `BSWAP` and `MOVBE` are not in the view of one thread yet
  ([[x86-view-more-instructions]]).
- The library's own function is read as this operation. The meaning of a byte swap is in
  `lib/std/data/bitvec/bytes.hthr`.
- Four loads of bytes that are put together make one load of a word, and in reverse order one load and
  a byte swap. That is a rule about loads for the optimizer, once the operation is there.
- **Rotate by a count that isn't known**, written as C programs do: `(x >> (k & 31)) | (x << ((32 - k) & 31))`.
  `x.rotr((k & 31).toNat())` is one `ror` already. `rotl` by such a count is still two shifts and refused by
  the reader: "this number is in a word that is too wide to use here".

## Done when

A word of SHA-256's message is loaded with one load and one byte swap.

The text before the move to K1: `git show legacy-final-2026-12:issues/x86-narrow-and-rotate-forms.md`.
