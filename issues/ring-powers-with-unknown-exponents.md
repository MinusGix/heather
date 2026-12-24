---
title: `ring` doesn't multiply out `(x * y) ^ k` or `(x ^ j) ^ k`
status: open
labels: [tactics,ring]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem product({ n: ℕ }, x, y: Mod(n), k: ℕ): (x * y) ^ k = x ^ k * y ^ k { by ring }
// the two sides differ by -(x ^ k) * (y ^ k) + (Mod::mul(x, y) ^ k)
theorem twice({ n: ℕ }, x: Mod(n), j, k: ℕ): (x ^ j) ^ k = x ^ (j * k) { by ring }
```

`x ^ (j + k)` and `x ^ (k + 2)` work. For a monomial below a power, the exponents can be multiplied. The second also needs `j * k` as an exponent, which is the sealed product ([[nat-times-sealed-in-refl]]).

A lemma does it by `rw` only for a type's own `=`: `rw(Semiring::pow_add(x, a, b))` in a goal `… = …` over `Mod(n)` says "no theorem says that this respects `≈`", although `≈` is `=` there. So `lib/std/number/modular.hthr` states `pow_twice` and `one_pow` again for `Mod(n)`.

## Done when

Both check by `ring`, and `rw` takes a law of a class in a goal with `=` when the instance's `≈` is `=`.
