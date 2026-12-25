---
title: Use the same modular arithmetic for numbers and machine words
reviewed: 2026-12-23
milestone: math-number-theory
---
## Done when
You can prove a calculation modulo 256 once and use it for an 8-bit word. Heather shows that 3 has an inverse and explains why 2 doesn’t.

## Evidence
[lib/std/number](../lib/std/number/README.md) has all of it. `Mod(n)` is the ring of the numbers mod `n`, `x.inverse` computes an inverse with Euclid's algorithm, and a number has one exactly if it is coprime to `n`. [word_ring.hthr](../lib/std/number/word_ring.hthr) says that a word of `w` bits is a number mod `2 ^ w`: `x.residue` takes `+` and `*` along, and no two words have the same one. So `3 * 171 = 1` mod 256, which `Refl()` proves, gives `x * 3 * 171 = x` for every byte (`third`). 2 has no inverse (`two_not_invertible`), and 0 and 128 give the same byte when they are doubled (`half_is_open`).

For a prime there is a field. [certificate.hthr](../lib/std/number/certificate.hthr) proves large primes with a certificate that `scripts/prime-certificate` finds, and [known_primes.hthr](../lib/std/number/known_primes.hthr) has those of Curve25519, P-256, secp256k1 and Poly1305.

[One page](../examples/mathematics/numbers.hthr) computes what somebody would really want: the day of the week and why the 13th is most often a Friday, that a mistyped digit of an ISBN is always noticed, a secret that any three of five people can read, and Bitcoin's curve, where twice a point is a point again.

## Remaining
- Nobody uses `residue` in a proof about a program yet. The products of Montgomery and Barrett in [words.hthr](../lib/std/number/words.hthr) are the first candidates.
- Adding two different points of a curve, and the scalar product as a program. That needs `x⁻¹` at a prime of 256 bits to be computed in a fixed number of steps, which `Prime::mul_pow` prepares.
- [[decide-for-all-below]] and [[member-as-a-test-beside-and]], two things that the page ran into.

## Resume
The page of examples is the place to try something out. What is missing there goes into the library.

## Handoff
See [[nat-gcd-and-modular-arithmetic]] and [[integers-mod-n]].
