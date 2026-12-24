---
title: Test vectors for the SHA-2 specification
status: open
labels: [cryptography, stdlib, proofs, lost-in-cutover]
area: heather-in-heather
milestone: [crypto-hash]
created: 2026-11-10
updated: 2026-12-24
---

`lib/std/crypto/sha2.hthr` says what SHA-224, SHA-256, SHA-384 and SHA-512 are. It has no test on
master. If one of the round constants were wrong, every check would still pass.

A test is cheap. This checks in under a second:

```
import std::crypto::sha2;
import std::num;

theorem abc: map(Sha2::digest(Sha2::sha256(), [BitVec::ofNat(97), BitVec::ofNat(98), BitVec::ofNat(99)]), BitVec::toNat)
    = [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] { Refl() }
```

Before the move there was a module with such theorems, written by `scripts/sha2-vectors`:
`git show legacy-final-2026-12:lib/_tests/std/crypto/sha2_tests.hthr`. The script is still there. It
writes to a folder that no longer exists.

## Done when

- The published examples for all four functions are theorems, with an empty message and one of two
  blocks.
- One theorem says that a digest with one bit changed is not the answer.
- `scripts/sha2-vectors` writes that file, or is removed.
- SHA-512/224 and SHA-512/256, which only differ in their start values, are there or are said to be
  left out.

The text before the move to K1: `git show legacy-final-2026-12:issues/sha2-specification.md`.
