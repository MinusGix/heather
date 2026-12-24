---
title: Write matrix proofs once for any size
reviewed: 2026-12-24
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
[lib/std/linear](../lib/std/linear/README.md) has one `Matrix<K, m, n>`, kept row after row, for proofs and for programs, and `Vector<K, n>` as a type of its own. `(A * B) * C ≈ A * (B * C)`, `(A * B)ᵀ ≈ Bᵀ * Aᵀ` and `(A * x).dot(y) ≈ x.dot(Aᵀ * y)` need no casts. `solve(A, b)` finds an `x` with `A * x ≈ b` or a `y` that shows that there is none, `A.inverse` does the same for the inverse, and a matrix with an inverse is a square. The [determinant](../lib/std/linear/determinant.hthr) is multiplicative over any commutative ring and says over a field whether there is an inverse. `Matrix::mul_into` is the product as a program, for any size and any `K` with `0`, `+` and `*`. [`matmul_32`](../bench/programs/matmul/matmul.hthr) is one line on top of it, and [compiled.hthr](../bench/programs/matmul/compiled.hthr) says of its machine code that it computes the product.

[The page of examples](../examples/mathematics/matrices.hthr) writes `[[1, 2], [3, 4]]`, `solve(A, b).finds([3, 4])` and `solve(line, heights).impossible_by([1, -2, 1, 0])`.

Tested: with claude/next 3a713335c, `scripts/test` gave 1297 passed, 0 failed, 12 ignored. Only the lists of unfinished proofs in `crates/k1-cli/tests/unfinished`, which that run wrote, and documents changed after it.

## Remaining
- Spaces, bases and the dimension are a [trial](../docs/library/matrices/4-spaces.hthr), and go into the library when Minus has read it (question 236).
- [[rw-computes-before-it-says-no]]: the main reason why proofs about places in a matrix cost more than they should ([table](../docs/library/matrices-design.md#what-it-costs)).
- [[read-an-array-whose-size-is-a-word]], so that the program for any size compiles without writing down the size.
- Blocks, and the backwards pass of a linear layer as a user.

## Resume
[The design](../docs/library/matrices-design.md) says what was decided, what it costs, and how spaces and the dimension are done.

## Handoff
See [[finite-linear-algebra]]. The design lists what the language lacks. The most important for somebody who computes with matrices: [[heather-eval]], [[holes-at-int-and-rat-are-refused]], [[numbers-in-a-factor-of-another-type]] and [[goals-at-rat-print-the-names-inside]]. Questions 234 to 236 are for Minus, and the files follow what they recommend.
