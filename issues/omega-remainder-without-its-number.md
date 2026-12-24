---
title: omega doesn't know that a number is its quotient and its remainder
status: closed
labels: [omega,tactics,proofs]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;

theorem zero(x: ℕ, h: x / 2 = 0, g: x % 2 = 0): x = 0 { by omega }
```

    error: omega: counterexample to x == 0 [x = 1, x % 2 = 0, x / 2 = 0]

The counterexample is false: `1 % 2` is 1. `omega` knows the bounds of `x / 2` and that `x % 2` is below 2, but not that the two make up `x`. With the
fact `2 * (x / 2) + x % 2 = x` as a hypothesis it finds the proof. It finds `(64 * i + j) / 64 = i` from `j < 64` alone, and not `(64 * i + j) % 64 = j`.

`Nat::div_add_mod(x, 2)` from `std::number::division` is that fact, and
[bit_levels.hthr](../lib/std/data/tree/bit_levels.hthr) (`place_parts`) states it for each number by hand.

[[omega-div-mod-expansion]] had this for the old kernel: `x % k` became `x - k * (x / k)`.

## Done when

`zero` checks, and so does `theorem rest(i, j: ℕ, h: j < 64): (64 * i + j) % 64 = j { by omega }`. The calls of `place_parts` in `bit_levels.hthr` are gone.

## Log

- 2026-12-24: The fact about `mod(n, d)` in `std::num::facts` now has `div(n, d) * d + mod(n, d) = n` too, and `std::core` brings these facts along. `place_parts` and its 14 calls are gone from `bit_levels.hthr`, and `place_word`, `place_bit` and `same_place` are `by omega`. std and x86 take as many steps as before.
