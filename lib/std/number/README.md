# Number theory

`import std::number;` gives all of it, and each file can be imported alone.

| File | What is there |
| --- | --- |
| [division](division.hthr) | the quotient and the rest, and how products are ordered |
| [divides](divides.hthr) | `Divides(d, n)` |
| [gcd](gcd.hthr) | Euclid's algorithm, Bézout's identity |
| [coprime](coprime.hthr) | numbers without a common factor |
| [chinese](chinese.hthr) | the Chinese remainder theorem, for two moduli and for a list |
| [prime](prime.hthr) | a test for primes, Euclid's lemma, and that there are infinitely many |
| [factorization](factorization.hthr) | prime factors, and that they are unique |
| [sieve](sieve.hthr) | all primes below `n` |
| [modular](modular.hthr) | `Mod(n)`, the numbers mod `n`, a ring |
| [units](units.hthr) | inverses mod `n` |
| [euler](euler.hthr) | Euler's and Fermat's theorems |
| [field](field.hthr) | `Mod(p)` is a field for a prime `p` |
| [order](order.hthr) | the order of an element |
| [rsa](rsa.hthr) | RSA gives the message back |
| [montgomery](montgomery.hthr), [barrett](barrett.hthr) | a product mod `n` without a division |
| [reciprocal](reciprocal.hthr) | dividing by a constant with a multiplication |
| [words](words.hthr) | the last three on machine words, and when a word is enough |
| [limbs](limbs.hthr) | multiplication mod `2^255 - 19` and `2^130 - 5` ([design](../../../docs/native/field-arithmetic-design.md)) |

[integers](integers.hthr) carries facts between `ℕ` and `Int`, and [subtract](subtract.hthr) is a step that Montgomery's
and Barrett's methods share.

## An example of each

**Divisibility.** `Divides(d, n)` says that `n % d = 0`, so it can be evaluated. `Divides::factor(h)` gives the `k` with `n = d * k`, and
`Divides::of(k, h)` goes back.

```heather
theorem sum_of_multiples({ d, m, n: ℕ }, h: Divides(d, m), g: Divides(d, n)): Divides(d, m + n) { Divides::add(h, g) }
```

**The gcd.** `bezout` gives the two factors in `Int`.

```heather
theorem gcd_example: gcd(1071, 462) = 21 { Refl() }
theorem bezout_example: OfNat(1071) * -3 + OfNat(462) * 7 = OfNat(gcd(1071, 462)) { bezout_identity(1071, 462) }
```

**Coprime numbers.** If `d` divides `a * b` and has nothing in common with `a`, it divides `b`.

```heather
theorem from_product({ d, a, b: ℕ }, h: Coprime(d, a), g: Divides(d, a * b)): Divides(d, b) { Coprime::divides_of_mul(h, g) }
```

**The Chinese remainder theorem.** Sun Tzu asked for a number with rest 2 mod 3, 3 mod 5 and 2 mod 7.

```heather
theorem sun_tzu_again: chinese_list([(2, 3), (3, 5), (2, 7)]) = 23 { Refl() }
theorem two_moduli({ m, n: ℕ }, h: Coprime(m, n), a, b: ℕ): ∃ x: ℕ, x % m = a % m ∧ x % n = b % n { chinese_remainder(h, a, b) }
```

**Primes.** `is_prime` tries divisors up to the square root, and `Prime::by_test` uses it. That takes less than a second for numbers around
a billion. `sieve(n)` is good for `n` up to ten thousand.

```heather
theorem prime_example: Prime(65537) { Prime::by_test(Refl()) }
theorem euclids_lemma({ p, a, b: ℕ }, h: Prime(p), g: Divides(p, a * b)): Divides(p, a) ∨ Divides(p, b) { h.divides_mul(g) }
theorem always_another(n: ℕ): ∃ p: ℕ, n < p ∧ Prime(p) { infinitely_many_primes(n) }
```

**Factors.**

```heather
theorem factors_example: prime_factors(360) = [2, 2, 2, 3, 3, 5] { Refl() }
theorem same_factors(xs, ys: List<ℕ>, left: AllPrime(xs), right: AllPrime(ys), same: Nat::product(xs) = Nat::product(ys)): Perm(ℕ, xs, ys) { unique_factorization(xs, ys, left, right, same) }
```

**Numbers mod `n`.** `+ - * ^` and numerals work for every `n`, `ring` proves equations, and `rw` rewrites. Closed
numbers are evaluated.

```heather
theorem product_example: (3: Mod(7)) * 5 = 1 { Refl() }
theorem square({ n: ℕ }, x, y: Mod(n)): (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 { by ring }
theorem difference({ n: ℕ }, x, y, z: Mod(n), h: x = y + z): x - z = y { by ring(h) }
```

`Mod::of_nat(a)` is `a` mod `n`, and `Mod::of_nat_eq` and `Mod::of_nat_inj` go between `a % n = b % n` and an equation in `Mod(n)`.

**Inverses.** `Invertible(x)` says that there is a `y` with `x * y = 1`, and `x.inverse` computes it.

```heather
theorem inverse_example: Mod::inverse((3: Mod(7))) = 5 { Refl() }
theorem inverse_right({ n: ℕ }, pos: 0 < n, { x: Mod(n) }, h: Invertible(x)): x * x.inverse = 1 { Mod::mul_inverse(pos, h) }
```

**Euler and Fermat.**

```heather
theorem eulers_theorem({ n: ℕ }, { a: Mod(n) }, h: Invertible(a)): a ^ totient(n) = 1 { euler(h) }
theorem fermats_theorem({ p: ℕ }, h: Prime(p), x: Mod(p)): x ^ p = x { h.fermat(x) }
```

**Fields.** `Field<K>` is for fields where a number is zero or it isn't. `x⁻¹` and `x / y` need `¬(x ≈ 0)` in scope, and `ring` works with them.
`Mod::field(h)` is the instance for a prime.

```heather
theorem cancel<K: Field>(x, y: K, h: ¬(y ≈ 0)): x / y * y ≈ x { by ring }

inst fn mod_seven → Field<Mod(7)> { Mod::field(Prime::by_test(Refl())) }
theorem in_seven(x, y: Mod(7), h: ¬(y = 0)): x / y * y = x { by ring }
```

**The order of an element.** `x ^ k = 1` exactly when the order of `x` divides `k`.

```heather
theorem order_example: order((2: Mod(7))) = 3 { Refl() }
theorem which_powers({ n: ℕ }, pos: 0 < n, { x: Mod(n) }, h: Invertible(x), k: ℕ): x ^ k = 1 ↔ Divides(order(x), k) { order_divides(pos, h, k) }
```

**RSA.** For every message, also one that isn't coprime to the modulus.

```heather
theorem rsa_again({ p, q, e, d: ℕ }, hp: Prime(p), hq: Prime(q), apart: ¬(p = q), key: e * d % ((p - 1) * (q - 1)) = 1, x: Mod(p * q)): (x ^ e) ^ d = x { rsa(hp, hq, apart, key, x) }
```

**Fast products mod `n`.** `redc` divides by `r` mod `n`, and never by `n`. With `r = 2^32` that is a shift.

```heather
theorem montgomery({ n, r, inverse: ℕ }, h: Divides(r, n * inverse + 1), t: ℕ): (redc(n, r, inverse, t) * r) % n = t % n { redc_mod(h, t) }
```

`redc_word` and `barrett_word` are the same on words. The conditions say when a word is enough: `MontgomeryWords` for `n` and its inverse.

**Dividing by a constant.** `reciprocal(d, w)` finds the factor and the shift that are right for every number of `w` bits.

```heather
theorem tenth(x: u32): (x.as_u64() * 0xCCCCCCCD >> 35).as_u32() = x / 10 { u32_div_ten(x) }
```

**Limbs.** Five words hold a number mod `2^255 - 19`.

```heather
theorem limbs_example(xs, ys: List<ℕ>, h: len(ys) = 5): value_25519(mul_mod_limbs(2 ^ 51, 19, xs, ys)) = value_25519(xs) * value_25519(ys) { mul_25519(xs, ys, h) }
```

## Rules here

- `ℕ` has two products that are equal but not the same to the checker ([issue](../../../issues/nat-times-sealed-in-refl.md)). Statements say `a * b`.
  Functions that should be evaluated say `mul(a, b)`, and `Nat::mul_eq` goes between them.
- A comment `workaround: [[slug]]` marks what an open issue would make shorter.
