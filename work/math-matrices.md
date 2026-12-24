---
title: Write matrix proofs once for any size
reviewed: 2026-12-24
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
[lib/std/linear](../lib/std/linear/README.md) has matrices of any size over a semiring: `(A * B) * C ≈ A * (B * C)`, `(A * B)ᵀ ≈ Bᵀ * Aᵀ` and `dot(A * x, y) ≈ dot(x, Aᵀ * y)`, without casts, and that the powers of a matrix count the ways through a graph. `solve` finds an `x` with `A * x ≈ b` or a `y` that shows that there is none, `A.inverse` does the same for the inverse, and a matrix with an inverse is a square. `matmul_32` in [bench/programs/matmul](../bench/programs/matmul/matmul.hthr) is a program on rows in one list, with the theorem that it computes the product, and [compiled.hthr](../bench/programs/matmul/compiled.hthr) says it of the machine code.

Tested: 814f25c19, which has claude/next 8f2e3dd66 in it. `scripts/test` gave 1194 passed, 4 failed, 17 ignored on 7fd5b753f. One was from here, in `race.rs`. 814f25c19 repairs it, and `race.rs` passes there. The other three fail on 8f2e3dd66 alone too: `core_in_order` and `real_modules_elaborate_alike` in `k1_in_k1.rs` (672 declarations where 669 are expected), and `what_has_no_code_is_refused_with_the_expression_at_fault` in `native_read.rs`.

## Remaining
Spaces, bases and the dimension are a [trial](../docs/library/matrices/4-spaces.hthr), and go into the library when Minus has read it. Then blocks, and the backwards pass of a linear layer as a user. The [determinant](../docs/library/matrices/5-determinant.hthr) is a trial too: it is multiplicative over any commutative ring, `det(Aᵀ) ≈ det(A)`, and over a field it says whether there is an inverse. `find_det` computes it with elimination.

## Resume
[The design](../docs/library/matrices-design.md) says how spaces and the dimension are done, in "Spaces and the dimension".

## Handoff
See [[finite-linear-algebra]]. The design lists what the language lacks. The most important for somebody who computes with matrices: [[heather-eval]], [[holes-at-int-and-rat-are-refused]], [[by-rw-along-a-setoid]] and [[match-computes-the-goal-too-far]]. Questions 234 to 236 are for Minus, and the files follow what they recommend.
