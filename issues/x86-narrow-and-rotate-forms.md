---
title: Rotates and byte swaps as single instructions
status: open
labels: [x86, native, compiler, function-ir, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-11-10
updated: 2026-12-24
---

A hash function rotates words all the time, and reads them with the bytes in reverse order. The
processor has one instruction for each. The new compiler has neither among its operations
(`lib/native/op.hthr`), so a rotate is two shifts and an `or`:

```
fn sigma(x: u32) → u32 { (x >> 6) | (x << 26) }
```

The previous compiler had a rotate for 32-bit words with a fixed count, and read big-endian words
with one load and `BSWAP`. SHA-256 needs both.

## What should happen

- **Rotate** left and right, at 32 and 64 bits, as an operation of the compiler.
- **Byte swap** at 32 and 64 bits. `BSWAP` and `MOVBE` are not in the view of one thread yet
  ([[x86-view-more-instructions]]).
- The library's own functions are read as these operations. The meaning of a byte swap is in
  `lib/std/data/bitvec/bytes.hthr`.
- Two shifts and an `or` that make a rotate are recognised. That is a rule of the optimizer
  ([[rotate-idiom-pass]]).

The rest of what this issue asked for exists: 32-bit forms, `LEA`, loads of 8, 16 and 32 bits, and
conditional moves.

## Done when

SHA-256's Σ1 compiles to three rotates and two `xor`s, apart from moves.

The text before the move to K1: `git show legacy-final-2026-12:issues/x86-narrow-and-rotate-forms.md`.
