---
title: Use the same modular arithmetic for numbers and machine words
reviewed: 2026-12-17
milestone: math-number-theory
---
## Done when
You can prove a calculation modulo 256 once and use it for an 8-bit word. Heather shows that 3 has an inverse and explains why 2 doesn’t.

## Evidence
Heather already reasons about fixed-width words and ordinary integers. The number theory plan calls for one account of arithmetic modulo any positive number.

## Remaining
Connect greatest common divisors to when division is possible. Show that addition and multiplication give the same answers after converting to words and back.

## Resume
Start with a computed Bézout witness and the two examples modulo 256. Prove the general conversion laws for a power-of-two modulus and use them in an existing word proof.

## Handoff
See [[nat-gcd-and-modular-arithmetic]] and [[integers-mod-n]]. Distinguish a ring for any modulus from the field instance at a prime.
