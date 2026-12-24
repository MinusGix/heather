---
title: (Nat::semiring).sum_congr(…) fails with a bare type mismatch
status: open
labels: [elaborator,classes,diagnostics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::algebra::ring::sums;
import std::algebra::ring::naturals;
import std::num;

theorem t(n: ℕ, f, g: ℕ → ℕ, h: ∀ i: ℕ, i < n → f(i) = g(i)): ∑ i < n, f(i) = ∑ i < n, g(i) { (Nat::semiring).sum_congr(n, h) }
```

> type mismatch

That is all, without the two types. `Semiring::sum_congr(n, h)` checks, and so does `K.sum_congr(n, h)` for an unknown `K: Semiring`. `(Nat::semiring).mul_one(x)` works too, since `mul_one` is a
field of the class and `sum_congr` a theorem beside it.

So after `(Nat::semiring).`, a theorem in the namespace of the class should be found as it is after `K.`, or the message should say to write `Semiring::sum_congr`.

## Done when

The example checks, and no "type mismatch" comes without the two types.
