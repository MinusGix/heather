---
title: "Conditions whose proofs do not matter: take a plain proof for `∥P∥`"
status: open
labels: [elaboration, sprop, language, lost-in-cutover]
area: language
created: 2026-11-14
updated: 2026-12-24
milestone: [none]
---

Two calls that differ only in the proof of a condition should count as the same call. For most functions they do, because the proof is never looked at. For an unknown function they don't:

```heather
theorem same(n: Nat, F: (0 < n) → Nat, h, k: 0 < n): F(h) = F(k) { Refl() }
```

    `Refl()` proves an equality only when both sides compute to the same value

If the parameter is `∥0 < n∥`, the squashed proposition, it checks. Two values of `record Bounded { n: Nat, h: ∥0 < n∥ }` with the same `n` are then the same as well. So this is the type to give to a condition. But today it is awkward to call:

```heather
fn at9(xs: List<Nat>, i: Nat, h: ∥i < len(xs)∥) → Nat { i }
fn u(xs: List<Nat>, i: Nat, h: i < len(xs)) → Nat { at9(xs, i, h) }
```

    type mismatch
    expected: Squash(i < len(xs))
       found: i < len(xs)

`Squash::mk(h)` has to be written, and leaving the argument out finds nothing. The old checker took a proof of `P` where `∥P∥` was expected, also one that it had found itself.

The other way is missing too: `omega` with `h: ∥0 < n∥` in scope doesn't see it ("counterexample to 0 < n [n = 0]"), though the squash can be left for anything that can be decided.

## What should happen

- `at9(xs, i, h)`, `at9(xs, i)` with `h` in scope, and `h: ∥P∥ := by omega` check.
- `omega` and the search in scope read `∥P∥` as `P` if `P` can be decided ([[infer-through-squash-hypothesis]]).
- Then the library's conditions, such as the bound of `xs[i]`, can take squashed proofs, which would also settle [[element-of-element-bound-k1]].

Minus decided on 2026-11-14 that the type `∥P∥` is written as it is, with no extra mark on the parameter. The rule from a squashed contradiction to a real one, open at that time, is in the kernel now.

## Done when

The three calls check, and `Vec`'s and `List`'s bounds are squashed or there is a reason here why not.

The text before the move to K1: `git show legacy-final-2026-12:issues/strict-conditions.md`.
