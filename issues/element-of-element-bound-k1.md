---
title: A test about `xs[i]` doesn't bound a second `xs[i]`
status: open
labels: [elaborator,proofs]
area: language
created: 2026-12-22
updated: 2026-12-22
---

In `if i.toNat() < len(xs) && j.toNat() < len(xs[i]) { xs[i][j] } else { 0 }`, the two `xs[i]` have different proofs that `i` is in range. The one in the
arm can use the whole test, the first can't. The terms then differ in a proof, and `omega` takes them for different numbers:

    counterexample to j.toNat() < len(xs[i]) [len(xs[i]) = 0, len(xs[i]) = 1, j.toNat() = 0]

It works when `i < len(xs)` is a hypothesis, or when `xs[i]` gets a name first.

`omega` could read two terms as one if they differ only in proofs of the same proposition, given an equation for that. For `at` it is a theorem, since it doesn't
use its proof. Bounds that are strict propositions would solve it everywhere, because then the kernel sees no difference.

## Done when

The first line checks.
