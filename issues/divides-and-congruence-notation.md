---
title: Notation for `d ∣ n` and `a ≡ b (mod n)`
status: open
labels: [notation,mathematics]
area: language
milestone: [math-number-theory]
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/number` writes `Divides(d, n)` and `a % n = b % n`. Every textbook writes `d ∣ n` and `a ≡ b (mod n)`, and with long arguments the prefix form is hard to read: `Divides(gcd(a, b), n * inverse + 1)`.

A class can give a symbol to one of its members (`mul as *`), so `fn Divides as ∣(d, n: ℕ)` would be the same for a function. `≡ … (mod n)` has three arguments and needs a pattern as `|_| <=` has.

`Divides` for any commutative semiring (`∃ k, n ≈ d * k`) would let polynomials and `Int` share the symbol. For ℕ it is `n % d = 0`, which computes and which `omega` reads.

## Done when

`lib/std/number/divides.hthr` states its theorems with `∣`.
