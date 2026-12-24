# Linear algebra

`import std::linear;` brings all of it. [Small examples](../../../examples/mathematics/matrices.hthr) that somebody would really compute are on one page.

```heather
import std::linear;

theorem four_at_once<K: Semiring>({ m, n, p, q, r: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>, C: Matrix<K, p, q>, D: Matrix<K, q, r>):
    A * B * C * D ≈ A * B * (C * D)
{
    Matrix::mul_assoc(_, _, _)
}
```

| File | What is there |
| --- | --- |
| [matrix.hthr](matrix.hthr) | `Matrix<K, m, n>`, `A * B`, `Aᵀ`, and that the matrices of size `n × n` are a semiring |
| [vector.hthr](vector.hthr), [apply.hthr](apply.hthr) | `Vector<K, n>` and `x.dot(y)`. `A * x`, and that it is the product with `x.column()` |
| [power.hthr](power.hthr) | `A.fast_pow(k)`: `A ^ k` for a large `k`, computed. What one step doesn't change, no power changes |
| [paths.hthr](paths.hthr) | The powers of a matrix count the ways through a graph |
| [solve.hthr](solve.hthr) | `solve(A, b)` finds `x` with `A * x ≈ b`, or proves that there is none. An example with two unknowns and fractions is at the end |
| [inverse.hthr](inverse.hthr) | `A.inverse`, or a proof that there is none. `Matrix::solution_iff`: with an inverse `B`, `A * x ≈ b ↔ x ≈ B * b` |
| [unknowns.hthr](unknowns.hthr) | With more unknowns than equations, `A * x ≈ 0` has an answer apart from 0. So a matrix with an inverse is a square |
| [determinant.hthr](determinant.hthr) | `det(A)`, `det(A * B) ≈ det(A) * det(B)`, and `A` has an inverse exactly if `det(A)` isn't 0. `find_det(A)` computes it with elimination |
| [diagonal.hthr](diagonal.hthr) | `A.is_diagonal()`, and then `A * B ≈ A.scale_rows(B)` |
| [short.hthr](short.hthr) | `A.short()`: the same numbers, written as short as possible. `solve` uses it for fractions |
| [program.hthr](program.hthr) | Matrices in programs: `out[i, j] := x`, and the product `Matrix::mul_into(to, a, b)` with its proof. `import std::linear::program;` |

`matmul_32` in [bench/programs/matmul](../../../bench/programs/matmul/matmul.hthr) is that program for 32 × 32 words, and
`matmul_32(to, a, b) = a * b` is its theorem.

- Write `A ≈ B` if `K` is any `Setoid`, a fraction or a real number: the entries are `≈`. For `ℕ`, `Int`, words and `Mod(n)`, `Matrix::eq_of_same(h)` makes `A = B` of it.
- `[[1, 2], [3, 4]]` and `[5, 6]` write down numbers.
- A new matrix is `Matrix::build(λ i j row column => …)`, with `row: i < m` and `column: j < n`. `Matrix::build_at` says what its entries are.
- `A[i, j]` and `x[i]` ask for a position inside, and `omega` looks whether it is. There is nothing outside. `A.same_row(same)` is `A[i, j] = A[k, j]` for `same: i = k`, where `rw(same)` can't change the
  proof along with the number ([issue](../../../issues/rw-changes-a-proof-in-bars.md)).
- `(A * B)[i, j]` doesn't compute for a variable `A`. `rw(Matrix::mul_at)` makes the sum of it, and `transpose_at`, `add_at`, `scalar_at` and the others do the same.
- `rw(h)` with `h: A ≈ B` goes through products, transposes and `dot`, and `rw(Matrix::mul_assoc)` finds its place. For a function of your own, prove
  `f_congr` and write `register rw f_congr;`.
- `A * B` is the product for all sizes that fit, and `Aᵀ` the transpose. `A ^ k` is for square matrices.
- `Matrix::by_test(Refl())` proves `A ≈ B` for matrices that are written down, and `if A ≈ B { … }` compares them. This works for numbers in `ℕ`, `Int`,
  `Rat` and `Mod(n)`.
- `(solve(A, b)).finds(x)` is proved by `Refl()`. For numbers mod 7, `solve` needs `inst fn seven → DecidableField<Mod(7)> { Mod::decidable_field(prime) }`.
- For matrices of integers or fractions, name the matrices that a theorem is about, `Matrix::mul_assoc(A, B, C)`. With `_` it says "type mismatch"
  ([issue](../../../issues/holes-at-int-and-rat-are-refused.md)). For a variable `K`, `_` is fine.
- To prove `A ≈ B`, start with `λ i j row column =>`, and use the theorems about sums: `K.sum_congr`, `K.sum_swap`, `K.mul_sum`,
  `K.sum_mul`, `K.sum_add` and `K.sum_single`. In `K.sum_congr(n, λ k low => …)`, `low` proves `k < n`.

[The design](../../../docs/library/matrices-design.md) says why a matrix is one block, what that costs, and what comes next.
