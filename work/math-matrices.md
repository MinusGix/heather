---
title: Write matrix proofs once for any size
reviewed: 2026-12-24
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
[lib/std/linear](../lib/std/linear/README.md) has matrices of any size over a semiring: `(A * B) * C ≈ A * (B * C)`, `(A * B)ᵀ ≈ Bᵀ * Aᵀ` and `dot(A * x, y) ≈ dot(x, Aᵀ * y)`, without casts, and that the powers of a matrix count the ways through a graph. `solve` finds an `x` with `A * x ≈ b` or a `y` that shows that there is none, `A.inverse` does the same for the inverse, and a matrix with an inverse is a square. `matmul_32` in [bench/programs/matmul](../bench/programs/matmul/matmul.hthr) is a program on rows in one list, with the theorem that it computes the product, and [compiled.hthr](../bench/programs/matmul/compiled.hthr) says it of the machine code.

## Remaining
The dimension of a space, blocks, and the backwards pass of a linear layer as a user. The determinant waits for an answer to a question.

## Resume
[The design](../docs/library/matrices-design.md) says what the dimension needs: a class for a space over `K`, and that a linear map is a matrix.

## Handoff
See [[finite-linear-algebra]]. The design lists what the language lacks. The most important is [[rw-between-two-types]]. Questions 233 to 235 are for Minus, and the file follows what they recommend.
