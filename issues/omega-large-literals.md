---
title: `omega` gives up, or finds a wrong counterexample, with large literals
status: open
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

All three are true, and `n = 86` isn't a counterexample to the first: `3 * 86` is small. Bounds like these say that a sum or a product fits a machine word, so number theory and the compiler need them all the time.

`lib/std/number/words.hthr` proves them with `rw(Nat::mul_eq(…)); le_of_leb(_, _, Refl())`, or with a `calc` over `Nat::mul_lt_both`.

See also [[omega-constants-beyond-u64]].

## Done when

The three check, and a counterexample is only printed when it is one.
