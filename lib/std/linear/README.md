# Linear algebra

`import std::linear;` brings all of it. [Small examples](../../../examples/mathematics/matrices.hthr) that somebody would really compute are on one page.

```heather
import std::linear;

theorem four_at_once<K: Semiring>({ m, n, p, q, r: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>, C: Matrix<p, q, K>, D: Matrix<q, r, K>):
    A * B * C * D ≈ A * B * (C * D)
{
    Matrix::mul_assoc(_, _, _)
}
```

| File | What is there |
| --- | --- |
| [matrix.hthr](matrix.hthr) | `Matrix<m, n, K>` and `Vector<n, K>`, `A * B`, `Aᵀ`, `dot`, and that the matrices of size `n × n` are a semiring |
| [power.hthr](power.hthr) | `A.fast_pow(k)`: `A ^ k` for a large `k`, computed. What one step doesn't change, no power changes |
| [paths.hthr](paths.hthr) | The powers of a matrix count the ways through a graph |
| [solve.hthr](solve.hthr) | `solve(A, b)` finds `x` with `A * x ≈ b`, or proves that there is none. An example with two unknowns and fractions is at the end |
| [inverse.hthr](inverse.hthr) | `A.inverse`, or a proof that there is none. `Matrix::solution_iff`: with an inverse `B`, `A * x ≈ b ↔ x ≈ B * b` |
| [unknowns.hthr](unknowns.hthr) | With more unknowns than equations, `A * x ≈ 0` has an answer apart from 0. So a matrix with an inverse is a square |
| [rows.hthr](rows.hthr) | `Rows<m, n, K>`, a matrix in memory, for programs. `R.matrix` is the matrix that it means. `import std::linear::rows;` |

`matmul_32` in [bench/programs/matmul](../../../bench/programs/matmul/matmul.hthr) is a program on `Rows` with the theorem that it computes the product.

- Write `A ≈ B`, not `A = B`. It says that all entries are the same.
- `Matrix::of([[1, 2], [3, 4]])` and `Vector::of([5, 6])` write down numbers.
- `A[i, j]` and `x[i]` ask for a position inside, and `omega` looks whether it is. A sum over `i < n` knows that. After `∀ j: ℕ, j < n →` it isn't
  known, and there one writes `A.entry(i, j)` or gives the premise a name, `∀ low: j < n,` ([issue](../../../issues/all-and-some-below-a-bound.md)).
- `rw(h)` with `h: A ≈ B` goes through products, transposes and `dot`, and `rw(Matrix::mul_assoc)` finds its place. For a function of your own, prove
  `f_congr` and write `register rw f_congr;`.
- `A * B` is the product for all sizes that fit, and `Aᵀ` the transpose. `A ^ k` is for square matrices.
- `Matrix::by_test(Refl())` proves `A ≈ B` for matrices that are written down, and `if A ≈ B { … }` compares them. This works for numbers in `ℕ`, `Int`,
  `Rat` and `Mod(n)`.
- `(solve(A, b)).is(x) = true` is proved by `Refl()`. For numbers mod 7, `solve` needs `inst fn seven → DecidableField<Mod(7)> { Mod::decidable_field(prime) }`.
- For matrices of integers or fractions, name the matrices that a theorem is about, `Matrix::mul_assoc(A, B, C)`. With `_` it says "type mismatch"
  ([issue](../../../issues/holes-at-int-and-rat-are-refused.md)). For a variable `K`, `_` is fine.
- To prove `A ≈ B`, start with `λ i j row column =>`, and use the theorems about sums: `K.sum_congr`, `K.sum_swap`, `K.mul_sum`,
  `K.sum_mul`, `K.sum_add` and `K.sum_single`.

[The design](../../../docs/library/matrices-design.md) says why a matrix is a function, how programs keep one, and what comes next.
