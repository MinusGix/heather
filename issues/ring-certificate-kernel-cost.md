---
title: "ring: use the fast normal form on Nat"
status: closed
labels: [proofs,arithmetic,performance]
area: tactics
created: 2026-10-12
updated: 2026-12-24
milestone: [tac-arith]
---

Two ways in which `ring` got expensive. The second is gone:

- **On `Nat`** it rewrites with the laws one step at a time and stops early: `(a0 + … + a11) * (a0 + … + a11)` multiplied out
  gives "ring exhausted its rewrite or kernel budget". The same claim in any `CommRing` passes at once, because there one
  program in Heather puts both sides in normal form (`lib/std/tactic/arith/ring.hthr`) and the kernel runs it. `Nat` should
  go the same way, which also gives it function calls as unknowns ([[k1-ring-opaque-atoms]]).
- **With many unknowns** (done): a product was a list of exponents for all of them, and each comparison walked the list. Now it
  is a list of pairs, unknown and exponent. The larger cost was another one: merging two sums copied what wasn't computed yet, so in
  the small kernel each unknown that came to the front made it three to four times slower. The case `ring, many unknowns` in
  `crates/k1-bench` watches both.

What is left is `Nat`.

## Why it fails on `Nat`

No steps run out, although the message says so. `nat_ring` in `crates/k1-tactics/src/ring.rs` writes numbers as `1 + 1 + …` and terms as
repeated summands. So `size` counts the factors that each side would have when multiplied out, and refuses more than 48 before any work begins:

| Claim | Factors | |
| --- | --- | --- |
| `k + 47 = 47 + k` | 48 | passes |
| `k + 48 = 48 + k` | 49 | refused |
| `(k + 3) * (k + 3) = …` | 4 · 4 products of 2, so 32 | passes |
| `(k + 4) * (k + 4) = (k + 4) * (k + 4)` | 5 · 5 products of 2, so 50 | refused, with the same term on both sides |

A larger bound only moves the border, since the proof grows with the numbers themselves.

The program in `ring.hthr` keeps a coefficient as one number, but `same_of_norm` is about a `CommRing`, and `ℕ` has no `-`. Three pieces should be enough:

1. In the library, the value of a `RingExpr` without `RSub` and `RNeg` in `ℕ`, and by induction that `OfNat` of it is its value in `Int` with
   `OfNat` of the atoms. `OfNat` is injective, so equal normal forms give `a = b` in `ℕ`.
2. In the elaborator, `nat_ring` reads the goal as `RingExpr`, as is done for `≈`, and applies that.
3. The message for the bound says "too large", as long as the bound is there.

The smallest example: on `Nat`, `(k + 5) * (k + 5) = k * k + 10 * k + 25` fails with this message, and `(k + 2) * (k + 3)
= k * k + 5 * k + 6` passes. `sin_den::eq` in `lib/std/analysis/functions/rational_points.hthr` proves an identity on
`Nat` through its image in a field for this reason.

The text before the move to K1: `git show legacy-final-2026-12:issues/ring-certificate-kernel-cost.md`.

## Log

- 2026-12-24: Done for `Nat`. `NatExpr` in `ring.hthr` is an expression with `+`, `*` and numbers; it has the same value in `Int`, where the fast normal form is, and `OfNat` is injective. `(k + 5) * (k + 5) = …` and the same with `k + 1000000` cost 2,000 steps each. The old way through single laws stays for modules below `ring.hthr` (`std::num::nat` alone), and says what to import. std costs 0.5 M steps less in the kernel. `sin_den::eq` goes by `ring` on ℕ now.
- 2026-12-24: With one product on ℕ that computes, the kernel took `1000003 * k` apart a million times to compare it with its expression. If there is a number above 64, the proof now goes through `add_is` and `mul_is`, one step at a time.
