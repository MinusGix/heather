---
title: "omega on words: open functions, masks, borrows and shifts"
status: open
labels: [performance, proofs, bitvec, metaprogramming, lost-in-cutover]
area: tactics
created: 2026-09-27
updated: 2026-12-24
milestone: [tac-arith]
---

`omega` knows the sums and bounds of words, but doesn't open a function on words:

```heather
fn double(x: u64) → u64 { x + x }
fn times256(x: u64) → u64 { double(double(double(double(double(double(double(double(x)))))))) }
theorem t(x: u64, h: x.toNat() < 256): times256(x).toNat() = 256 * x.toNat() { by omega }
```

    error: omega: counterexample to times256(x).toNat() == 256 * x.toNat() [times256(x).toNat() = 1, x.toNat() = 0]

The old `bv_omega` opened it. `by bv_decide` proves this one, but only with `x < 256` as the fact and `mul(256, x.toNat())` for the
product, and it needs a fixed width and no other numbers in the claim.
Functions on `Nat` are opened by `omega` today.

Two more shapes that the old one read and `omega` doesn't:

| Goal | Today |
|---|---|
| `i < 4, j < 4 ⊢ ((j - i) & 3).toNat() = (j.toNat() + 4 - i.toNat()) % 4` | false "counterexample" |
| `(g << 3 \| l).toNat() = 8 * g.toNat() + l.toNat()` from `l < 8` and `g` small | false "counterexample" |

The hash table with four slots needs the first, packed fields need the second.

Wanted: a mask `x & (2^k - 1)` is read as `x.toNat() % 2^k`, `a - b` as `(a + 2^n - b) % 2^n`, a shift as a product or a quotient,
and a function on words by its body. A function that is used many times should get one lemma about `toNat`, which each use
applies. The old tactic opened all 40 additions of five nested `times256` and was slow for that reason.

The text before the move to K1: `git show legacy-final-2026-12:issues/bv-omega-definition-summaries.md`.

## From merged issues

- [[bv-omega-word-arithmetic-modulo]]: A borrow should be a case of the division, not a refusal. The coefficients reach `2^64` times a small number, so they need more than 64 bits, and products of two of them more than 128.

## From the audit of 2026-12-24

- The audit counts `bv_omega` 589 times in 79 files. Its simple sums work with `omega` today: `a < 100, b < 100 ⊢ (a + b).toNat() = a.toNat() + b.toNat()` on `u32`.
