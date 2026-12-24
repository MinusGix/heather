---
title: Finite linear algebra over a ring
status: open
labels: [stdlib,mathematics]
area: mathematics
milestone: [ml-layers]
created: 2026-10-21
updated: 2026-12-24
---

Vectors `Fin n → R` and matrices over a commutative (semi)ring: sums,
scaling, dot product, matrix-vector and matrix-matrix products, transpose,
identity, quadratic forms, Gram matrices, and positive (semi)definiteness
over an ordered field with a certificate that can be checked by evaluation
(an `LDLᵀ` factorisation at `Rat`). ML is the first customer
(`docs/surveys/wick-survey.md` §4.1): layers, NTK Gram matrices, conditioning
constants, and the symmetry results (bracket saturation is a matrix
commutator computation).

Spectral theory (eigenvalues, the finite spectral theorem) is a later step
and needs a constructive treatment over `CReal`; do not assume it here.

## What it assumes from elsewhere

- **[[big-operator-semantics]]** owns the notation for sums. Assumed here:
  finite sums over `Fin n` with reindexing and exchange of order.

## Log

- 2026-10-27: Fin n sums with reindexing and exchange are now owned by [[finite-sums-and-products]].
- 2026-12-24: [Design](../docs/library/matrices-design.md), with three trials that check: the function of two numbers, entries that take proofs, and rows in one list with a program for the product and its theorem. A vector is a matrix with one column, so `dot(A * x, y) ≈ dot(x, Aᵀ * y)` follows from two theorems about the product. Next is the first file in `lib/std/linear`. Missing in the language: [[rw-between-two-types]], [[matrix-symbols]], [[sum-body-knows-its-range]], [[omega-proves-and]], [[ring-without-commutativity]].
- 2026-12-24: The first file is in the library: [lib/std/linear](../lib/std/linear/README.md). `CommSemiring` in `std::algebra::ring::classes` is a semiring with `a * b ≈ b * a`, so the transpose of a product also holds over `ℕ`. New finding: [[calc-along-an-instance-of-setoid]].
- 2026-12-24: Cheaper algorithms for matrices with a known shape are in [[matrices-with-a-known-shape]].
