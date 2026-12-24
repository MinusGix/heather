---
title: "Z/n as a commutative ring at every modulus, a field at a prime, words as the instance at 2^w"
status: open
labels: [stdlib,mathematics,number-theory,algebra]
area: mathematics
milestone: [math-number-theory]
blocked-by: [nat-gcd-and-modular-arithmetic]
created: 2026-11-10
updated: 2026-12-24
---

Words are a commutative ring at `2^w` (`lib/std/data/bitvec/ring.hthr`). There is no ring at
any other modulus. That is where Poly1305 (`2^130 − 5`) and Curve25519 (`2^255 − 19`) live, and
where a compiler proves that dividing by a constant can be done with a multiplication.

## Scope

- `ZMod(n)` for `0 < n`, as a representative below `n`, so that equality is `=` and closed facts
  evaluate; an instance of `CommRing`, so that `ring` works; the homomorphism from `Int`, whose
  kernel is `ModEq`.
- At a prime, the inverse from [[nat-gcd-and-modular-arithmetic]] and a field. Fermat and Euler.
  `OrderedField` is the only class with an inverse today, so this needs a `Field` class
  without an order.
- The isomorphism with `BitVec(w)` at `n = 2^w`, so that theorems about words carry over.
- For an odd `d`, exact division by `d` on words is multiplication by its inverse mod `2^w`.
  The first user would be a rule of the new optimizer (`docs/native/compiler-design.md`).

Done when Poly1305's field arithmetic is specified over `ZMod`, with no mention of limbs, and
exact division is a theorem about words.

The text before the move to K1: `git show legacy-final-2026-12:issues/integers-mod-n.md`.
