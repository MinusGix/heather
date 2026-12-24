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
Spaces, bases and the dimension are a [trial](../docs/library/matrices/4-spaces.hthr), and go into the library when Minus has read it. Then blocks, and the backwards pass of a linear layer as a user. The [determinant](../docs/library/matrices/5-determinant.hthr) is a trial too: it is multiplicative over any commutative ring, `det(Aᵀ) ≈ det(A)`, and over a field it says whether there is an inverse. `find_det` computes it with elimination.

## Resume
[The design](../docs/library/matrices-design.md) says how spaces and the dimension are done, in "Spaces and the dimension".

## Handoff
See [[finite-linear-algebra]]. The design lists what the language lacks. `A * B` and `Aᵀ` are there since 2026-12-24. The most important that is left is [[matrix-symbols]] for `c * v` in a space, and `A[i, j]`, which is question 233. Questions 233 to 236 are for Minus, and the file follows what they recommend.
