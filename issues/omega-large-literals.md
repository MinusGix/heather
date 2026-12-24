---
title: `omega` gives up, or finds a wrong counterexample, with large literals
status: closed
labels: [tactics,omega]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem big(n: ℕ, h: n < 2 ^ 32): 3 * n < 15000000000 { by omega }
// omega: counterexample to 3 * n < 15000000000 [n = 86]
theorem product: 3 * 998244353 <= 2994733059 { by omega }
// omega: unproved
theorem rest: 3 * 5 % 7 = 1 { by omega }
// omega: counterexample to 3 * 5 % 7 == 1 [3 * 5 % 7 = 2]
```

All three are true. The second and third check by now with `std::num::facts` in scope. In the first, `n = 86` isn't a counterexample: `3 * 86` is small. Bounds like these say that a sum or a product fits a machine word, so number theory and the compiler need them all the time.

`lib/std/number/words.hthr` proves them with `le_of_leb(_, _, Refl())`, or with a `calc` over `Nat::mul_lt_both`.

See also [[omega-constants-beyond-u64]].

## Done when

The three check, and a counterexample is only printed when it is one.

## Log

- 2026-12-24: With [[nat-times-sealed-in-refl]] done, the second and third check with `std::num::facts` in scope. A factor above 100000 counts with its value: `1000000 * f(n) = f(n) * 1000000` checks, and `1000000 * n + n = 1000001 * n` says "exhausted fuel", where both gave false counterexamples. The first still does.
- 2026-12-24: Numbers above 100000 still go in by their order first, since the small kernel counts up to a number. If that proof fails, `omega` tries once more with their values, also from 2^64 on, and what it proves or shows then is right. A counterexample whose product, quotient or remainder is not the one of its other numbers is no longer shown. The message says what `omega` could not work out. Tests: `crates/k1-cli/tests/products.rs`.
