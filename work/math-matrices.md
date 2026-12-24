---
title: Write matrix proofs once for any size
reviewed: 2026-12-24
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
The [design](../docs/library/matrices-design.md) has three trials that check. In them, a matrix is a function of two numbers with its size in the type. `(A * B) * C ≈ A * (B * C)`, `(A * B)ᵀ ≈ Bᵀ * Aᵀ` and `dot(A * x, y) ≈ dot(x, Aᵀ * y)` are proved for any sizes, without casts, over a semiring. A program with three loops on rows in one list is proved to compute the product.

## Remaining
The library files in `lib/std/linear`, elimination over a field with an answer that proves itself, and the backwards pass of a linear layer as a user.

## Resume
Write the first file for Minus from `docs/library/matrices/1-function.hthr`. Delete the trials when the library has what they show.

## Handoff
See [[finite-linear-algebra]]. The design lists five things that the language lacks. The most important is [[rw-between-two-types]]. Questions 233 to 235 are for Minus.
