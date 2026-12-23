---
title: Two proofs of an equality are equal when equality can be decided
status: open
labels: [library,logic]
area: mathematics
milestone: [none]
created: 2026-11-25
updated: 2026-12-23
---

If equality on a type can be decided, then two proofs of the same equality are
equal (Hedberg's theorem). The library doesn't have it, and the checker
doesn't give it for free:

```heather
theorem uip2(a: Nat, p: a = a): p = Refl() { Refl() }
```

```
error: `Refl()` proves an equality only when both sides compute to the same value
```

Who needs it: a proof about a family indexed by codes, for example the steps
of a small typed language. Matching on two steps out of the same source leaves
an equality between two codes. The goal still travels along that equality, and
only this theorem says it is `Refl()`.

It is a short proof from `J`: decide `a = b`, which gives a map from `a = b` to
itself that always answers the same, and compare every proof with that answer.

## Done when

The theorem stands beside `DecEq` in `lib/std/core/bool.hthr`, for any type
with a decision `(a, b: A) → a = b ∨ ¬(a = b)`, and is used once at `Nat` and
once at a type declared with `inductive`.

The text before the move to K1: `git show legacy-final-2026-12:issues/uip-from-decidable-equality.md`.
