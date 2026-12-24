---
title: A theorem can't follow a function that recurses by `decreases`
status: open
labels: [language,proofs]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

A function with `decreases` has no proof that goes the same way:

```heather
fn half(n: ℕ) → ℕ decreases n { if n = 0 { 0 } else { half(n / 2) } }

theorem half_zero(n: ℕ): half(n) = 0 decreases n {
    if h: n = 0 { … } else { … half_zero(n / 2) }
}
// error: decreases on theorem is not supported yet
```

`lib/std/number` has six such functions (`gcd`, `bezout`, `factor_from`, `prime_factors`, `sieve_from`, `fast_pow`), and each proof is either `Nat::strong_induction(λ n => …, λ n smaller => …, n)` with the statement written once more, or a recursion on a number that is only there to bound it (`gap`, `size`, `room` in `prime.hthr` and `sieve.hthr`).

Three smaller things stand in the way of the second form:

- A theorem calls itself only under a `match` on its own argument that comes first. `theorem t(gap, n: ℕ): 0 <= n { match nat_le_dec(5, n) { Inl(h) => nonneg(n), Inr(h) => match gap { 0 => nonneg(n), k + 1 => t(k, n) } } }` says "unknown name `t`".
- `theorem A::rec(n: ℕ): 0 = 0 { match n { 0 => Refl(), k + 1 => A::rec(k) } }` says "unknown name `A::rec`". `rec(k)` works.
- What the recursion goes over can't be implicit: `theorem imp({ n: ℕ }, h: 0 <= n): 0 = 0 { match n { 0 => Refl(), k + 1 => imp(nonneg(k)) } }`.

The best form is probably an induction along the function, where each case has the branch of the function and the claim for its recursive calls: `induction half(n)`.

## Done when

`half_zero` can be written in one of these ways, and the three smaller examples check.
