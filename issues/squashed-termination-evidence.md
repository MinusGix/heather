---
title: Run a search whose proof of ending is squashed
status: open
labels: [kernel,delam,design,sprop,research]
area: kernel
created: 2026-10-26
updated: 2026-12-24
---

A search can't run when the proof that it ends is squashed. The smallest case:

```text
(f: Nat → Bool) → Squash(Exists(λ n => f(n) = true)) → Exists(λ n => f(n) = true)
```

Somewhere there is an `n`, so trying 0, 1, 2, … finds one. But the recursion needs a proof that it ends, `Acc` is ordinary data here, and nothing goes from `Squash(…)` to an `Acc`. Rocq proves this because its `Acc` lives in `Prop` and may still drive a recursion in `Type`. Baillon, Forster, Kirst, Mahboubi and Pédrot (`docs/papers/LIPIcs.FSCD.2026.5.pdf`, §9 and §10) show that the statement is as strong as that rule. That Heather can't prove it is a conjecture, not a checked fact.

## Who would use it

- **Choice for countable types** ([[default-inhabited-nonempty]]): from "some element has the decidable property `p`" pick one, by going through an enumeration.
- **An evaluator from a proof that evaluation ends**, if that proof was squashed. Today such a proof has to stay ordinary data.

Nobody needs it now.

## What is known about the rule

Felicissimo, Leray, Pujet, Tabareau, Tanter and Winterhalter, *Definitional Proof Irrelevance Made Accessible* (`docs/papers/LIPIcs.LICS.2026.41.pdf`):

- `Acc` may be irrelevant and drive recursion, if unfolding the recursion is an *equation* and not a computation. As a computation it makes conversion undecidable: under a false hypothesis everything unfolds forever.
- Proofs that do use it as a computation can be translated away.
- Compiled code runs the recursion as usual, since the evidence is erased.

For Heather the equation is the trouble. If it is an `Id`, a closed proof of it doesn't compute, and `J` gets stuck on it. If it is an `SEq`, it can't be used on ordinary types, because `SEq` has no step into them. So it needs an equality that is irrelevant and still moves values between types by computing on the types. That is a change of the kernel far larger than this issue. K1's present answer, recursion on ordinary `Acc`, is `docs/kernel/k1-decreases-acc-design.md`.

Rocq4All has an irrelevant accessibility predicate with a formal rule for unfolding (`docs/surveys/rocq4all-survey.md` §3.5).

## Done when

A concrete use is named, with the smallest rule that serves it. Then decide whether to wait for the stronger equality, or to allow the computation only at closed instances.

The text before the move to K1: `git show legacy-final-2026-12:issues/squashed-termination-evidence.md`.
