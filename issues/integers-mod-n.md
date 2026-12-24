---
title: "Z/n as a commutative ring at every modulus, a field at a prime, words as the instance at 2^w"
status: open
labels: [stdlib,mathematics,number-theory,algebra]
area: mathematics
milestone: [math-number-theory,hih-crypto]
blocked-by: [nat-gcd-and-modular-arithmetic]
created: 2026-11-10
updated: 2026-12-24
---

Area 4 of the 2026-11-10 ranking.

`lib/std/bitvec/bitvec_ring.hthr` made words a ring at `2^w`
(`machine-words-modular-ring`, closed 2026-11-09). There is no ring at
any other modulus, which is where cryptography after SHA-2 lives
(Poly1305 in Z/(2^130 − 5), Curve25519 in Z/(2^255 − 19)) and where a
compiler's division by a constant is proved.

## Scope

- `ZMod(n)` for `0 < n`, as a canonical representative below `n` so
  equality is `=` and closed facts evaluate; `CommRing` instance; the
  ring homomorphism from `Int`, with `ModEq` as its kernel.
- At a prime, the inverse from [[nat-gcd-and-modular-arithmetic]] and a
  `Field` instance for the `ring`/field tactics; Fermat and Euler.
- The isomorphism with `BitVec(w)` at `n = 2^w`, so word theorems and
  `ZMod` theorems transfer.
- `ring` accepts `ZMod(n)` goals (it reads class operations through
  dictionaries already).
- Multiplicative-inverse division: for odd `d`, exact division by `d` on
  words is multiplication by its inverse mod `2^w`, as the first
  compiler client ([[function-ir-pass-arithmetic-folds]]).

## Done when

One limb-free specification of Poly1305's field arithmetic is stated
over `ZMod`, and the exact-division fold is a theorem over words.

## What it assumes from elsewhere

- **[[nat-gcd-and-modular-arithmetic]]** owns gcd and inverses.

## Log

- 2026-12-24: `Mod(n)` is in [lib/std/number/modular.hthr](../lib/std/number/modular.hthr): a commutative ring for every `n`, also 0,
  which `ring` and `rw` use, and closed facts are `Refl()`. `Mod::field(h)` gives the field for a prime. Euler, Fermat, the order of an
  element and RSA are there. Dividing exactly by an odd number is `exact_division` in `reciprocal.hthr`, and
  multiplication mod `2^130 - 5` and `2^255 - 19` on limbs is in `limbs.hthr`.

  Left: exact division as a theorem over words, `Mod(2^w)` and `BitVec(w)` as the same ring, and Poly1305 itself. For
  `x / y` mod any prime see [[division-mod-a-prime]].
- 2026-12-24: What made the proofs in `lib/std/number` longer than they should be, each with its smallest example:
  in the elaborator [[power-on-nat-leaves-a-universe]], [[replay-refuses-a-local-family]], [[theorems-by-recursion-on-a-measure]],
  [[implicit-arguments-from-the-other-side]], [[implicit-arguments-of-a-structure]], [[impossible-arms-of-indexed-types]],
  [[instance-from-a-smaller-class]] and [[division-mod-a-prime]]; in the syntax [[have-type-with-two-equalities]],
  [[binding-patterns-in-more-places]] and [[divides-and-congruence-notation]]; in the tactics [[omega-large-literals]], [[omega-after-destructuring]],
  [[omega-contradiction-of-other-unknowns]], [[linarith-on-int]], [[ring-powers-with-unknown-exponents]], [[ring-in-given-characteristic]],
  [[unfold-one-step-of-a-branch]] and [[test-is-true-to-its-claim]].
