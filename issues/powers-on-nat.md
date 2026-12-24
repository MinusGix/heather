---
title: omega on Nat doesn't know that 2 ^ (k + 1) is 2 * 2 ^ k
status: open
labels: [tactics,arith,omega]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

In a class `ring` knows that `x ^ (k + 1)` is `x * x ^ k`. On ℕ nothing does:

```heather
import std::core; import std::num; import std::num::facts; import std::algebra;

theorem a<K: CommRing>(k: ℕ, x: K): x ^ (k + 1) ≈ x * x ^ k { by ring }                 // checks
theorem b(k: ℕ): 2 ^ (k + 1) = 2 * 2 ^ k { by ring }
theorem c(k, n: ℕ, h: n < 2 ^ Succ(k)): n < 2 * 2 ^ k { by omega }
theorem d(b, k, n: ℕ, h: n < b ^ Succ(k)): n < b ^ k * b { by omega }
```

`b` says "ring expected a Nat polynomial". `c` gives a false counterexample, `[2 ^ k = 0, 2 ^ Succ(k) = 1, n = 0]`, and `d` as well.

Teaching `omega` the step has no effect either, though the same works for a function of one's own:

```heather
theorem two_pow_succ(k: ℕ): 2 ^ Succ(k) = 2 * 2 ^ k { let q := 2 ^ k; (by omega: mul(q, 2) = 2 * q) }
register omega two_pow_succ;
theorem e(k, n: ℕ, h: n < 2 ^ Succ(k)): n < 2 * 2 ^ k { by omega }                      // still refused
```

`let double := two_pow_succ(k); by omega` works. `lib/std/cost/log2.hthr` has that line in most of its proofs.

## What should happen

- `ring` on ℕ reads `^` as it does in a class.
- `omega` reads `b ^ (k + m)` with a number `m` as `b ^ k` times a number if `b` is one, and as an unknown product otherwise.
- `register omega` works for a theorem about `^`, or says that it can't.

`omega` that knows `0 < 2 ^ k` would be the next wish: the false counterexample above has `2 ^ k = 0`.

## Log

- 2026-12-24: `ring` reads `x ^ n` on ℕ now, for a number `n` and for sums with `Succ` or `+`, so `b` checks. `c` and `d` are what is left, and they are `omega`'s.
