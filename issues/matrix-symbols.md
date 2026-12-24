---
title: Write A * B for different sizes, Aᵀ and A[i, j]
status: open
labels: [notation,elaborator]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

What one wants to write about matrices, and what there is today ([design](../docs/library/matrices-design.md)):

| Wanted | Today |
| --- | --- |
| `A * B`, for sizes `m × n` and `n × p` | `A.mul(B)`. If both are `n × n`, `A * B` works, since those are a `Semiring` |
| `A * x`, `c * A` | `A.mul(x)`, `A.scale(c)` |
| `Aᵀ` | `A.transpose` |
| `A[i, j]` | `A.entry(i, j)` |

1. **`*` for two types.** A class declares `mul as *: A → A → A`. A function has a symbol with `fn pow as ^(…)`, and only `^`, `∑`, `∏`,
   `++` and `|_| <=` are possible. With `fn Matrix::mul as *<K: Semiring>({ m, n, p: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>) → Matrix<m, p, K>`
   the error is

   > a function can't be written as `*`

   `A * B` could take such a function if the operands have the types that it names, here `Matrix`, and otherwise the operator of the class.
   Where both fit, they agree: `A * B = A.mul(B)` is `Refl()` for `n × n`.
2. **`ᵀ` after a value**, declared as `fn Matrix::transpose as ᵀ(…)`. Today `Aᵀ` is read as a name.
3. **`A[i, j]`** is `A[(i, j)]`: `Operator::Index` takes any type of position. The parser says "expected ] after index, found `,`".
   The bound is then `i < m ∧ j < n`, for which see [[omega-proves-and]]. A sum over `k` also needs [[sum-body-knows-its-range]].
4. **Goals** should show the same. They print `Matrix::mul(A, B)` and `A.entry(i, j)`.

## Done when

`(A * B) * C ≈ A * (B * C)` and `(A * B)ᵀ ≈ Bᵀ * Aᵀ` can be written like that for three sizes, and the goal shows them so.

## Log

- 2026-12-24: `lib/std/linear/matrix.hthr` is written, with `A.mul(B)`, `A.transpose` and `A.at(i, j)`. About goals: if a field of an instance is a function with a name, goals show that name, `Matrix::add(A, B)`. With `λ A B => …` in its place they show `A + B`. So `+` has a `λ` there, and `*` for square matrices shows as `Matrix::mul(A, B)`.
- 2026-12-24: A space over `K` needs the same: `c * v` for a number `c: K` and a vector `v: V`. A class can declare `scale as *: K → V → V` today, and then `c * v` is refused with "expected: `K`, found: `V`", since both sides are read with one type. The [fourth trial](../docs/library/matrices/4-spaces.hthr) writes `v.scale(c)`, with the vector first, because a method is looked up by the first argument.
- 2026-12-24: For `A[i, j]`, only the parser is missing. `omega` proves `i < m ∧ j < n`, and a sum knows its range. `A[(i, j)]` with an `Operator::Index` over pairs is a test in `crates/k1-cli/tests/notation.hthr`. For vectors, `dot` is `∑ i < n, x[i] * y[i]` now. As soon as `A[i, j]` can be written, `A.at(i, j)` can go. It leaves its proofs in the term, which broke `std_reads_back` twice ([[printed-statement-shows-a-found-proof]]).
