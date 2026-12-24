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

What is left is `Nat`, and that is in the elaborator (`crates/elab-v2-arena/src/tactics/algebra.rs`).

The smallest example: on `Nat`, `(k + 5) * (k + 5) = k * k + 10 * k + 25` fails with this message, and `(k + 2) * (k + 3)
= k * k + 5 * k + 6` passes. `sin_den::eq` in `lib/std/analysis/functions/rational_points.hthr` proves an identity on
`Nat` through its image in a field for this reason.

The text before the move to K1: `git show legacy-final-2026-12:issues/ring-certificate-kernel-cost.md`.

## Log

- 2026-12-24: Done for `Nat`. `NatExpr` in `ring.hthr` is an expression with `+`, `*` and numbers; it has the same value in `Int`, where the fast normal form is, and `OfNat` is injective. `(k + 5) * (k + 5) = …` and the same with `k + 1000000` cost 2,000 steps each. The old way through single laws stays for modules below `ring.hthr` (`std::num::nat` alone), and says what to import. std costs 0.5 M steps less in the kernel. `sin_den::eq` goes by `ring` on ℕ now.
