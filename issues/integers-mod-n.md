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

## Log

- 2026-12-24: `Mod(n)` is in [lib/std/number/modular.hthr](../lib/std/number/modular.hthr): a commutative ring for every `n`, also 0,
  which `ring` and `rw` use, and closed facts are `Refl()`. `Mod::field(h)` gives the field for a prime. Euler, Fermat, the order of an
  element and RSA are there. Dividing exactly by an odd number is `exact_division` in `reciprocal.hthr`, and
  multiplication mod `2^130 - 5` and `2^255 - 19` on limbs is in `limbs.hthr`.

  Left: exact division as a theorem over words, `Mod(2^w)` and `BitVec(w)` as the same ring, and Poly1305 itself. For
  `x / y` mod any prime see [[division-mod-a-prime]].
- 2026-12-24: What made the proofs in `lib/std/number` longer than they should be, each with its smallest example:
  in the elaborator [[power-on-nat-leaves-a-universe]], [[replay-refuses-a-local-family]], [[decreases-on-theorems]],
  [[implicit-arguments-from-the-other-side]], [[implicit-arguments-of-a-structure]], [[impossible-arms-of-indexed-types]],
  [[instance-from-a-smaller-class]] and [[division-mod-a-prime]]; in the syntax [[have-type-with-two-equalities]],
  [[binding-patterns-in-more-places]] and [[divides-and-congruence-notation]]; in the tactics [[omega-large-literals]], [[omega-after-destructuring]],
  [[omega-contradiction-of-other-unknowns]], [[linarith-on-int]], [[ring-powers-with-unknown-exponents]], [[ring-in-given-characteristic]],
  [[definition-branch-equations]] and [[test-is-true-to-its-claim]].
  In the small kernel, `ring` on `Mod(n)` was slow, and is as fast as on `Int` now: [[small-kernel-opens-structures-first]].
