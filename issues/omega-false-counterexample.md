---
title: omega shows a false counterexample when it runs out of cases
status: closed
labels: [tactics, diagnostics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`omega` takes every `∨` apart in turn, which makes 2ⁿ cases for n of them, and gives up at a limit. Then it
shows the numbers of its last attempt as a counterexample, though that attempt didn't use the `∨`s that were left:

```
theorem hyps9(a, …, i: Nat, ha: a == 0 ∨ a == 2, …, hi: i == 0 ∨ i == 2): a + … + i != 17 { by omega }

error: omega: counterexample to a + b + c + d + e + f + g + h + i != 17 [i = 0, …, b = 0, a = 17]
```

`a = 17` breaks `ha`, and the claim is true. There are two such places, and both can be reached without anything
new in the library:

- **Hypotheses**, from nine of them (`omega_in` in `crates/elab-v2-arena/src/tactics.rs`).
- **Facts from `register omega`**, from six of them (`settle` in `crates/elab-v2-arena/src/tactics/facts.rs`).

It also takes apart what has nothing to do with the goal. With twelve such hypotheses, `f != 1` takes
100,000 kernel steps, though it needs one of them.

## What was done on 2026-12-24

A failed attempt has numbers for all unknowns. `settle` tests every `∨` on them. If one is false, its
cases are next. If all are true, the numbers are a counterexample, and it stops. At the limit it says "gave up after 512
cases". Hypotheses take the same path as facts, and `omega_in` is gone. The goal `f != 1` above takes 2,500 steps.

There was another cause. `omega` leaves out assumptions that share no unknown with the goal, but a fact can link them. In
`h: sresize(x, m) = sresize(y, m)` nothing says `toNat(x)`, only the fact about `sresize` does. So before it shows numbers it
now tries once more with all assumptions. `BitVec::sresize_inj` needs that.

## What is left

Of numbers above 100,000 (`LARGE` in `facts.rs`) `omega` only uses the order. So it doesn't know that 2³¹ + 2³¹ is
2³², and shows numbers that fit its own reading and not the claim:

```
theorem t(x: BitVec(32)): BitVec::toNat(BitVec::magnitude(x)) <= pow(2, 31) { by omega }

error: omega: counterexample to BitVec::magnitude(x).toNat() <= 2 ^ 31 [x.toNat() = 257, …]
```

This is true, and 257 is no counterexample. A model that gives a large number another value than its own shouldn't be shown
as one. With a fact such as `2 * pow(2, n) == pow(2, n + 1)` for two powers that occur, the claim would be proved.

## Log

- 2026-12-24: Seen again with a false claim: i + 32 <= n on u64 doesn't give i.toNat() + 32 <= n.toNat(), since i + 32 can wrap. omega refuses it, but shows i.toNat() = 480 and (i + 32).toNat() = 0, which no u64 does. With u8 it shows 224 and 0, which is right. It looks like the same cause: 2^64 is above LARGE, and 480 + 32 = 0 fits if it is taken as 512.
- 2026-12-24: A product of two unknowns is one unknown for omega, and it doesn't say so. `theorem t(n, k, m: Nat, h: n * k + n <= m): n * Succ(k) <= m { by omega }` is true, and omega shows `n * Succ(k) = 1, m = 0, n = 0, n * k = 0`, where the first number isn't the product. This shape comes up in every loop that takes n places a round (lib/std/data/lanes). `have next: n * k + n = n * Succ(k) := by ring;` before it is enough. omega could multiply by Succ(k) itself, or check a counterexample's products and say that it doesn't know them.
- 2026-12-24: Numbers above 100000 still go in by their order first, since the small kernel counts up to a number. If that proof fails, `omega` tries once more with their values, also from 2^64 on, and what it proves or shows then is right. A counterexample whose product, quotient or remainder is not the one of its other numbers is no longer shown. The message says what `omega` could not work out. Tests: `crates/k1-cli/tests/products.rs`.
