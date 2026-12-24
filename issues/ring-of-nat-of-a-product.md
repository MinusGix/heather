---
title: ring and linarith don't open K.of_nat(m * n)
status: closed
labels: [tactics,arith,casts]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

`ring` and `linarith` open `K.of_nat(m + n)`. They open a product only if it is written `mul(m, n)`, which nobody writes:

```heather
import std::core; import std::num; import std::num::facts; import std::algebra;

theorem a<K: OrderedRing>(m, n: ℕ): K.of_nat(m + n) ≈ K.of_nat(m) + K.of_nat(n) { by ring }                 // checks
theorem b<K: OrderedRing>(m, n: ℕ): K.of_nat(mul(m, n)) ≈ K.of_nat(m) * K.of_nat(n) { by ring }             // checks
theorem c<K: OrderedRing>(m, n: ℕ): K.of_nat(m * n) ≈ K.of_nat(m) * K.of_nat(n) { by ring }
theorem d<K: OrderedRing>(m, n: ℕ, h: m <= 2 * n): K.of_nat(m) <= 2 * K.of_nat(n) { by linarith(K.of_nat_le(h)) }
theorem e<K: OrderedRing>(m, n: ℕ): K.of_nat(m * n) ≈ K.of_nat(m) * K.of_nat(n) { K.of_nat_mul(m, n) }
```

`c`, `d` and `e` are refused. For `e` the message is a type mismatch between `K.of_nat(m * n)` and `K.of_nat(mul(m, n))`: the library's theorem is about `mul`, and
`*` on ℕ doesn't compute to it ([[nat-times-sealed-in-refl]]).

It also makes `linarith` take one number for two. This fails, and the message shows the same term twice:

```heather
theorem f<K: OrderedRing>(c, d: ℕ, h: K.of_nat(c * d) <= 5, g: K.of_nat(c * d) ≈ K.of_nat(c) * K.of_nat(d)):
    K.of_nat(c) * K.of_nat(d) <= 5 { by linarith(h, g) }
```

    linarith failed: no sum of these gives K.of_nat(c) * K.of_nat(d) <= 5
      K.of_nat(c * d) <= 5
      K.of_nat(c * d) <= K.of_nat(c) * K.of_nat(d)

It checks with `mul(c, d)`, and with any `f: ℕ → K` in place of `K.of_nat`. So the reader for `K.of_nat` gives one of the two another name.

A count is a number in ℕ and a cost is in `K`, so nearly every proof in `lib/std/cost` crosses this. `growth.hthr` writes `mul(c, factor)` in its
definitions because of it.

Maps between number types in general are [[cast-carrier-reader]].

## Done when

All six check.

## Log

- 2026-12-24: All six check, since `ℕ` has one product. Tests in `crates/k1-cli/tests/products.hthr`.
