---
title: "gcd, Bezout, coprimality, primes and the Chinese remainder theorem"
status: open
labels: [stdlib,mathematics,number-theory]
area: mathematics
milestone: [math-number-theory]
created: 2026-11-10
updated: 2026-12-24
---

`lib/` has no `gcd`, no primes and no Chinese remainder theorem. `lib/std/num/nat.hthr` and
`int.hthr` have divisibility and `ModEq`, and nothing above. Fractions are never reduced, on
purpose. Cryptography, division by a constant in the compiler, and `Z/n` ([[integers-mod-n]])
all wait for this.

## Scope

- `gcd` by Euclid with its specification (greatest in the divisibility order), `lcm`, and
  extended Euclid with Bezout coefficients at `Int`.
- Coprimality, Euclid's lemma, cancelling a coprime factor in `ModEq`, modular inverses
  computed from Bezout.
- `Prime` with a test by trial division, and uniqueness of factorisation up to permutation.
- The Chinese remainder theorem for two coprime moduli, with the witness computed.

Fermat's and Euler's theorems can wait for [[integers-mod-n]], where they are statements about
a group.

A type's facts live in its file. [[theory-modules-after-their-tactics]] owns the split that
lets these proofs use `omega` and `ring`.

Done when a closed `gcd` evaluates by `Refl()`, the inverse of `a` mod `m` is a function with
its law, and the remainder theorem has a computed witness.

The text before the move to K1: `git show legacy-final-2026-12:issues/nat-gcd-and-modular-arithmetic.md`.
