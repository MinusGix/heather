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
- `∃ i < n, P` is `∃ i: ℕ, i < n ∧ P`.
- Goals show it this way.

It goes with `∀ x ∈ xs, P(x)` in [[list-membership-notation]]. Minus agreed on 24 December 2026.

## What is there (2026-12-24)

All of the above, also with `∈`. `crates/k1-cli/tests/ranges.hthr` has it in theorems, in structures and in functions to `Sort`.

- **After `∃` the body doesn't know `i < n`.** `∃ i < len(xs), xs[i] = 1` is refused, since it is `∃ i, i < len(xs) ∧ xs[i] = 1`, and the second half of an `∧` can't use a proof of the first.
  An `∃` over the proof, `∃ i: ℕ, ∃ inside: i < len(xs), xs[i] = 1`, can. Making `∃ i < n` mean that would help here, and it would no longer be the statement with `∧` that
  the library proves in most places.
- One name for each range: `∀ i < n, ∀ j < n, …`. `∀ i, j < n, …` is refused and the message says that.
- `∀ x ∈ xs` takes the type of `x` from the function that has the sign `∈`.

**Decided: after `∃` it knows too** (Minus, 2026-12-24, question 415). A proposal for how: the body is read with `inside: i < n` in scope. If it uses the proof, the statement is `∃ i, ∃ inside: i < n, P`. If not, it stays
`∃ i, i < n ∧ P`, so nothing in the library changes. The proof is `⟨i, inside, h⟩` for both, and goals show `∃ i < n, P` for both.

What is left besides is the library, about 230 places in three spellings. `lib/std/finite` and `lib/std/graph` have it, in 53 places. Two shapes stay as they were there:

- Two names at once, as in `∀ a, b: V, a ∈ s → g.edge(a, b) → b ∈ s`. `∀ a ∈ s, ∀ b: V, …` is another statement, since the proof of `a ∈ s` comes before `b` in it.
- A bound from below, `∀ a: K, k <= a → …`. There is no `∀ a >= k, …`.

## Done when

The two lines above check, and `lib/std/algebra/ring/sums.hthr` states its theorems this way.

## Log

- 2026-12-24: From the matrices: about thirty premises in the [determinant](../docs/library/matrices/5-determinant.hthr) are written `∀ j: ℕ, j < n → A.entry(p, j) ≈ B.entry(p, j)`, and need `entry` only because the premise of an arrow isn't known to what follows. With `∀ j < n, A[p, j] ≈ B[p, j]` they are what one writes on paper. `∀ i, j < n, …` for two at once would be good too.
