---
title: Write matrix proofs once for any size
reviewed: 2026-12-24
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
[lib/std/linear](../lib/std/linear/README.md) has matrices of any size over a semiring: `(A * B) * C ≈ A * (B * C)`, `(A * B)ᵀ ≈ Bᵀ * Aᵀ` and `dot(A * x, y) ≈ dot(x, Aᵀ * y)`, without casts, and that the powers of a matrix count the ways through a graph. The [design](../docs/library/matrices-design.md) has trials for blocks, and for a program with three loops on rows in one list that is proved to compute the product.

## Remaining
Elimination over a field with an answer that proves itself, `Rows` and blocks in the library, and the backwards pass of a linear layer as a user.

## Resume
Minus reads `lib/std/linear/matrix.hthr` first, and the others are written like it. Then elimination, as in the design.

## Handoff
See [[finite-linear-algebra]]. The design lists what the language lacks. The most important is [[rw-between-two-types]]. Questions 233 to 235 are for Minus, and the file follows what they recommend.
