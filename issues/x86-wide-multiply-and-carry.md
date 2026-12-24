---
title: Multiply two words into two, and add with carry
status: open
labels: [x86,native,compiler,cryptography]
area: heather-in-heather
milestone: [nc-numbers]
created: 2026-11-10
updated: 2026-12-24
---

Numbers longer than a word are multiplied word by word, and each step needs the product of two words
as two words, and additions that pass on a carry. The compiler has neither among its operations
(`lib/native/op.hthr`), so code for large numbers or for X25519 would have to split words in half and
be several times slower.

## What should happen

- Two functions in the library, with their meaning on `Nat`: a product that gives a high and a low
  word with `high · 2^64 + low = a · b`, and an addition that takes and gives a carry
  ([[bitvec-rotates-and-wide-ops]]).
- The same two as operations of the compiler, each with two results.
- `MUL` is in the view of one thread (`lib/x86/Thread/Act.hthr`). `MULX`, `ADCX` and `ADOX` are not
  ([[x86-view-more-instructions]]), and not every processor has them.
- The carry lives in a flag that most instructions destroy. The compiler either keeps the chain
  together or puts the carry in a register. The second is simpler and good enough at first.

`MUL` is on Intel's list of instructions whose time doesn't depend on the operands, which matters for
[[native-constant-time]].

## Done when

Two numbers of two words each are multiplied by compiled code, with a theorem on `Nat`. The first
users are [[numeral-linked]] and [[field-arithmetic-language]].

The text before the move to K1: `git show legacy-final-2026-12:issues/x86-wide-multiply-and-carry.md`.
