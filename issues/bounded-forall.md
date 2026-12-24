---
title: "`∀ i < n, P(i)`, as in `∑ i < n, f(i)`"
status: open
labels: [syntax,notation,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

"For all `i` below `n`" is what most statements about positions, sums and matrices say. It has to be written in two parts, and `lib/std` does it in three ways, about 230 times:

```heather
∀ i: ℕ, i < n → f(i) ≈ g(i)                 // theorems about sums
(i: Nat) → i < n → f(i) < n                 // older files
∀ i, j: ℕ, ∀ row: i < m, ∀ column: j < n, A[i, j] ≈ B[i, j]      // where the body needs the proof
```

A sum has a form for it already, `∑ i < n, f(i)`. The same for `∀`:

```heather
theorem t(f, g: ℕ → ℕ, n: ℕ, same: ∀ i < n, f(i) = g(i)): ∑ i < n, f(i) = ∑ i < n, g(i)
same: λ A B => ∀ i < m, ∀ j < n, A[i, j] ≈ B[i, j],
```

- `∀ i < n, P` is `∀ i: ℕ, i < n → P`, the same term. So nothing that is proved changes, and a proof is still `λ i inside => …`.
- `<=` works too. `i` has the type of `n`.
- The body knows `i < n`, as the body of `∑ i < n` does ([[sum-body-knows-its-range]]). So `A[i, j]` finds its proofs.
- `∃ i < n, P` is `∃ i: ℕ, i < n ∧ P`, or `∃ i: ℕ, ∃ inside: i < n, P` if something in `P` uses the proof.
- Goals show it this way.

It goes with `∀ x ∈ xs, P(x)` in [[list-membership-notation]]. Minus agreed on 24 December 2026.

## What is there (2026-12-24)

All of the above, also with `∈`. `crates/k1-cli/tests/ranges.hthr` has it in theorems, in structures and in functions to `Sort`.

- **After `∃` the rest knows `i < n` too** (decided by Minus, 2026-12-24, question 415). `∃ i < len(xs), xs[i] = 1` is `∃ i: ℕ, ∃ inside: i < len(xs), xs[i] = 1`, since `xs[i]` uses the proof.
  Where nothing uses it, the statement is `∃ i: ℕ, i < n ∧ P` as before, so nothing in the library changed. Both are proved by `⟨i, inside, h⟩`, taken apart by `let ⟨i, inside, h⟩ := …`, and
  shown as `∃ i < n, P`. A lemma about `∧`, such as `And::left`, only fits the second.
- `_` finds the proof of a range, which has no name: `∀ i < n, f(i, _) = g(i, _)` for `f, g: (i: ℕ) → i < n → A`. Goals show it that way as well.
- One name for each range: `∀ i < n, ∀ j < n, …`. `∀ i, j < n, …` is refused and the message says that.
- `∀ x ∈ xs` takes the type of `x` from the function that has the sign `∈`.

What is left is the library, about 230 places in three spellings. `lib/std/finite` and `lib/std/graph` have it, in 53 places. Two shapes stay as they were there:

- Two names at once, as in `∀ a, b: V, a ∈ s → g.edge(a, b) → b ∈ s`. `∀ a ∈ s, ∀ b: V, …` is another statement, since the proof of `a ∈ s` comes before `b` in it.
- A bound from below, `∀ a: K, k <= a → …`. There is no `∀ a >= k, …`.

## Done when

The two lines above check, and `lib/std/algebra/ring/sums.hthr` states its theorems this way.

## Log

- 2026-12-24: From the matrices: about thirty premises in the [determinant](../docs/library/matrices/5-determinant.hthr) are written `∀ j: ℕ, j < n → A.entry(p, j) ≈ B.entry(p, j)`, and need `entry` only because the premise of an arrow isn't known to what follows. With `∀ j < n, A[p, j] ≈ B[p, j]` they are what one writes on paper. `∀ i, j < n, …` for two at once would be good too.
