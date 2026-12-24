---
title: Notation for `a ≡ b (mod n)`
status: open
labels: [notation,mathematics]
area: language
milestone: [math-number-theory]
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/number` writes `a % n = b % n`. Every textbook writes `a ≡ b (mod n)`. It has three arguments and needs a pattern as
`|_| <=` has.

`d ∣ n` is done (2026-12-24): the class `Divisibility` in `std::num::nat` owns the sign, with instances for `ℕ` and `Int`. For `ℕ` it
is `n % d = 0`, which computes and which `omega` reads. Polynomials can have an instance of their own, `∃ k, n ≈ d * k`.

## Done when

`lib/std/number` states its congruences with `≡ … (mod n)`, or it is written down why `a % n = b % n` stays.
