# Number theory

`import std::number;` gives all of it, and each file can be imported alone. [One page](../../../examples/mathematics/numbers.hthr) computes things that somebody would really want: the day of the week, a mistyped digit,
a shared secret, a point on Bitcoin's curve.

| File | What is there |
| --- | --- |
| [division](division.hthr) | the quotient and the rest, and how products are ordered |
| [divides](divides.hthr) | `d ∣ n` |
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
| [fractions](fractions.hthr) | fractions in lowest terms: `x.reduced()` |
| [order](order.hthr) | the order of an element |
| [certificate](certificate.hthr) | a short reason why a large number is prime, which the kernel checks |
| [known_primes](known_primes.hthr) | the primes of Curve25519, P-256, secp256k1, Poly1305 and others |
| [rsa](rsa.hthr) | RSA gives the message back |
| [montgomery](montgomery.hthr), [barrett](barrett.hthr) | a product mod `n` without a division |
| [reciprocal](reciprocal.hthr) | dividing by a constant with a multiplication |
| [words](words.hthr) | the last three on machine words, and when a word is enough |
| [word_ring](word_ring.hthr) | a word of `w` bits is a number mod `2 ^ w`, with the same `+` and `*` |
| [limbs](limbs.hthr) | multiplication mod `2^255 - 19` and `2^130 - 5` ([design](../../../docs/native/field-arithmetic-design.md)) |

[integers](integers.hthr) carries facts between `ℕ` and `Int`, and [subtract](subtract.hthr) is a step that Montgomery's
and Barrett's methods share.

## An example of each

**Divisibility.** `d ∣ n` says that `n % d = 0`, so it can be evaluated. `Divides::factor(h)` gives the `k` with `n = d * k`, and
`Divides::of(k, h)` goes back.

```heather
theorem sum_of_multiples({ d, m, n: ℕ }, h: d ∣ m, g: d ∣ n): d ∣ m + n { Divides::add(h, g) }
```

**The gcd.** `bezout` gives the two factors in `Int`.

```heather
theorem gcd_example: gcd(1071, 462) = 21 { Refl() }
theorem bezout_example: ↑1071 * -3 + ↑462 * 7 = ↑gcd(1071, 462) { bezout::identity(1071, 462) }
```

**Coprime numbers.** If `d` divides `a * b` and has nothing in common with `a`, it divides `b`.

```heather
theorem from_product({ d, a, b: ℕ }, h: Coprime(d, a), g: d ∣ a * b): d ∣ b { Coprime::divides_of_mul(h, g) }
```

**The Chinese remainder theorem.** Sun Tzu asked for a number with rest 2 mod 3, 3 mod 5 and 2 mod 7.

```heather
theorem sun_tzu_again: Chinese::list([(2, 3), (3, 5), (2, 7)]) = 23 { Refl() }
theorem two_moduli({ m, n: ℕ }, h: Coprime(m, n), a, b: ℕ): ∃ x: ℕ, x % m = a % m ∧ x % n = b % n { Chinese::remainder(h, a, b) }
```

**Primes.** `is_prime` tries divisors up to the square root, and `Prime::by_test` uses it. That takes less than a second for numbers around
a billion. `sieve(n)` is good for `n` up to ten thousand.

```heather
theorem prime_example: Prime(65537) { Prime::by_test(Refl()) }
theorem euclids_lemma({ p, a, b: ℕ }, h: Prime(p), g: p ∣ a * b): p ∣ a ∨ p ∣ b { h.divides_mul(g) }
theorem always_another(n: ℕ): ∃ p: ℕ, n < p ∧ Prime(p) { infinitely_many_primes(n) }
```

**Large primes.** From a billion on, a prime needs a certificate: a number, and some primes of `n - 1`. `scripts/prime-certificate '2 ** 89 - 1'` finds it, and Heather checks it without trusting the script. For
`2 ^ 255 - 19`, that takes 2.4 million steps of the kernel. `Prime::curve25519` and others are there by name.

```heather
theorem large_example: Prime(2 ^ 61 - 1) { Prime::by_certificate([(2 ^ 61 - 1, 3, [1321, 331, 151, 61])], Refl()) }
theorem inverse_by_power(x: Mod(2 ^ 255 - 19), h: ¬(x = 0)): x * x ^ (2 ^ 255 - 19 - 2) = 1 { Prime::curve25519.mul_pow(h) }
```

**Factors.**

```heather
theorem factors_example: prime_factors(360) = [2, 2, 2, 3, 3, 5] { Refl() }
theorem same_factors(xs, ys: List<ℕ>, left: AllPrime(xs), right: AllPrime(ys), same: xs.prod(λ x => x) = ys.prod(λ x => x)): Perm(ℕ, xs, ys) { unique_factorization(xs, ys, left, right, same) }
```

**Numbers mod `n`.** `+ - * ^` and numerals work for every `n`, `ring` proves equations, and `rw` rewrites. Closed
numbers are evaluated.

```heather
theorem product_example: (3: Mod(7)) * 5 = 1 { Refl() }
theorem square({ n: ℕ }, x, y: Mod(n)): (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 { by ring }
theorem difference({ n: ℕ }, x, y, z: Mod(n), h: x = y + z): x - z = y { by ring(h) }
```

`(↑a: Mod(n))` is `a` mod `n`, and `Mod::of_nat_eq` and `Mod::of_nat_inj` go between `a % n = b % n` and an equation in `Mod(n)`.

**Inverses.** `Invertible(x)` says that there is a `y` with `x * y = 1`, and `x.inverse()` computes it.

```heather
theorem inverse_example: Mod::inverse((3: Mod(7))) = 5 { Refl() }
theorem inverse_right({ n: ℕ }, pos: 0 < n, { x: Mod(n) }, h: Invertible(x)): x * x.inverse() = 1 { Mod::mul_inverse(pos, h) }
```

**Euler and Fermat.**

```heather
theorem eulers_theorem({ n: ℕ }, { a: Mod(n) }, h: Invertible(a)): a ^ totient(n) = 1 { euler(h) }
theorem fermats_theorem({ p: ℕ }, h: Prime(p), x: Mod(p)): x ^ p = x { h.fermat(x) }
```

**Fields.** `Field<K>` is for fields where a number is zero or it isn't. `x⁻¹` and `x / y` need `x # 0` in scope, and `ring` works with them.
`Mod::field(h)` is the instance for a prime.

```heather
theorem cancel<K: Field>(x, y: K, h: y # 0): x / y * y ≈ x { by ring }

inst fn mod_seven → Field<Mod(7)> { Mod::field(Prime::by_test(Refl())) }
theorem in_seven(x, y: Mod(7), h: y # 0): x / y * y = x { by ring }
```

**The order of an element.** `x ^ k = 1` exactly when the order of `x` divides `k`.

```heather
theorem order_example: (2: Mod(7)).order() = 3 { Refl() }
theorem which_powers({ n: ℕ }, pos: 0 < n, { x: Mod(n) }, h: Invertible(x), k: ℕ): x ^ k = 1 ↔ x.order() ∣ k { Mod::order::divides(pos, h, k) }
```

**RSA.** For every message, also one that isn't coprime to the modulus.

```heather
theorem rsa_again(key: SecretKey, message: Mod(key.public().n)): key.decrypt(key.public().encrypt(message)) = message { key.decrypt_encrypt(message) }
```

**Fast products mod `n`.** `Montgomery::redc` divides by `r` mod `n`, and never by `n`. With `r = 2^32` that is a shift.

```heather
theorem montgomery({ n, r, inverse: ℕ }, h: r ∣ n * inverse + 1, t: ℕ): (Montgomery::redc(n, r, inverse, t) * r) % n = t % n { Montgomery::redc_mod(h, t) }
```

`Montgomery::redc_word` and `Barrett::word` are the same on words. The conditions say when a word is enough: `MontgomeryWords` for `n` and its inverse.

**Words are numbers mod `2 ^ w`.** What is computed once mod 256 holds for bytes: `x.residue()` takes `+` and `*` along, and no two words have the same one. Mod 256, 171 is the inverse of 3.

```heather
theorem undo_three(x: u8): x * 3 * 171 = x { third() }
```

**Dividing by a constant.** `reciprocal(d, w)` finds the factor and the shift that are right for every number of `w` bits.

```heather
theorem tenth(x: u32): (x.as_u64() * 0xCCCCCCCD >> 35).as_u32() = x / 10 { u32_div_ten(x) }
```

**Limbs.** Five words hold a number mod `2^255 - 19`.

```heather
theorem limbs_example(xs, ys: List<ℕ>, h: len(ys) = 5): value_25519(mul_mod_limbs(2 ^ 51, 19, xs, ys)) = value_25519(xs) * value_25519(ys) { mul_25519(xs, ys, h) }
```

## Rules here

- A comment `workaround: [[slug]]` marks what an open issue would make shorter.
