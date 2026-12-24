---
title: Make fast arithmetic modulo a prime from its description, with one proof
status: open
labels: [cryptography,native,design,metaprogramming]
area: heather-in-heather
milestone: [hih-crypto]
created: 2026-11-10
updated: 2026-12-24
---

Poly1305 computes modulo 2¹³⁰ − 5 and X25519 modulo 2²⁵⁵ − 19. Fast code splits such a number into
five words and delays the carries. Nobody should write or prove that by hand for each prime. Fiat
Cryptography makes it from the prime and the layout, with the proof.

Heather never had anything like this. In the terms of `docs/native/compiler-design.md` §15 it is one
more small language: its programs become ordinary Heather functions on `u64`, which the one compiler
compiles.

A design note comes first:

- **The language:** sums, products and squares modulo `p`.
- **The representation:** how many bits each word holds, and the bound that each operation needs and
  leaves.
- **One theorem** for every prime of the form 2ⁿ − c, not one for each prime.
- **How it is written**, for example `field Fe25519 = 2^255 - 19 in 5 × 51 bits`.
- **No jump depends on a value**, so the code runs in constant time ([[native-constant-time]]).

It needs the product of two words as two words and additions with carry
([[x86-wide-multiply-and-carry]]), and numbers modulo `n` in the library ([[integers-mod-n]]).

## Done when

Multiplication modulo 2²⁵⁵ − 19 is made this way, compiled, and proved equal to multiplication modulo
the prime, and the vectors of RFC 7748 pass.

The text before the move to K1: `git show legacy-final-2026-12:issues/field-arithmetic-language.md`.

## Log

- 2026-12-24: [limbs.hthr](../lib/std/number/limbs.hthr) has the multiplication with one theorem for every modulus of this shape, and its bounds by
  evaluation. The proposal for the rest, with questions, is
  [field-arithmetic-design.md](../docs/native/field-arithmetic-design.md).
