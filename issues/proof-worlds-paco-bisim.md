---
title: Coinductive proofs about infinite runs that may use their hypothesis under bind and trans
status: open
labels: [stdlib,itrees,coinduction,proofs]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-24
updated: 2026-12-24
---

A proof that two infinite runs agree should be able to use its own hypothesis under the usual lemmas, such as symmetry, `bind` and, for `Bisim`, transitivity. In Rocq this is parameterized coinduction (paco, `euttG`).

Today such a proof can't be written step by step. `Bisim` in `lib/std/codata/coitree/core.hthr` is agreement at every depth, and `Eutt` in `eutt.hthr` is agreement of traces in both directions. A new law goes by induction on the depth, with a relation between two states that has to be guessed first. `StackSync` in `rec.hthr` is such a relation, written for one theorem.

The previous toolchain had `Eutt` as a coinductive relation, with proofs by corecursion ([[codata-up-to-friends-round-2]]). It didn't have what is asked for here.

## Sketch

1. For a relation `r`, define agreement "up to `r`": one step, then either agreement again or `r`. At the empty relation this is `Bisim` (or `Eutt`).
2. Close `r` under reflexivity, symmetry and `bind`, and prove once that the closure adds nothing. For `Bisim`, close it under transitivity too. For `Eutt`, transitivity is only allowed with `Bisim` on one side. With all of `Eutt::trans`, the false `spin ≈ CTau(CRet(0))` would prove itself.
3. Let `calc` with `≈` work inside, so that the proof reads as a chain after its first step.

With the definitions of today, step 1 can be an induction on depth: assume agreement at depth `n` for all pairs in `r`, and show it at `n + 1`. That may be enough, without a new coinductive type. Try it on `Bisim::mrec_bind`.

[[eutt-tactics]] would be the surface.

## Done when

`Bisim::mrec_bind` or `Eutt::iter_cong` is proved again through this, shorter than now and without a relation made for it alone.

The text before the move to K1: `git show legacy-final-2026-12:issues/proof-worlds-paco-bisim.md`.
