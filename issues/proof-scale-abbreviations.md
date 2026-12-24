---
title: "A `let` in a claim should be known in the proof"
status: open
labels: [frontend,ergonomics,design]
area: language
created: 2026-08-15
updated: 2026-12-24
---

A long expression that a theorem and its proof both use has to be written again in the proof, or to become a definition of its own:

```heather
theorem s(a, b: Nat): let f := |x: Nat| x + 1; f(a) + f(b) = a + b + 2 {
    have q: f(a) = a + 1 := Refl();
    by omega
}
```

    unknown name `f`

The `let` in front of the claim works for the claim. The proof doesn't know the name. With several theorems about one thing, a `priv fn` serves, and `section` shares the parameters.

## What should happen

A name given in the claim is known in the proof. It is only an abbreviation: `omega` and `Refl()` see through it, as they do through a `let` in a proof.

Not needed for this: a `where` after a declaration. The old issue weighed it, and nobody asked for it since.

## Done when

`s` checks, and the name prints as `f` in the goal, not as its value.

The text before the move to K1: `git show legacy-final-2026-12:issues/proof-scale-abbreviations.md`.
