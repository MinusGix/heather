# Linear algebra

`import std::linear;` brings all of it.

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
| [paths.hthr](paths.hthr) | The powers of a matrix count the ways through a graph |

- Write `A ≈ B`, not `A = B`. It says that all entries are the same.
- `A.at(i, j)` and `x[i]` ask for a position inside. In a sum, `x[k]` works, since the body of `∑ k < n` knows that `k < n`.
  For a matrix write `A.entry(i, k)` there. `at` is a function that keeps the proof, and a sum needs a term for every `k`.
- `A * B` is the product for all sizes that fit, and `Aᵀ` the transpose. `A ^ k` is for square matrices.
- `rw(h)` with `h: A ≈ B` works inside products. Each `Matrix::mul_assoc` in `by rw(…)` regroups one product.
- To prove `A ≈ B`, start with `λ i j row column =>`, and use the theorems about sums: `K.sum_congr`, `K.sum_swap`, `K.mul_sum`,
  `K.sum_mul`, `K.sum_add` and `K.sum_single`. `rw(Matrix::at)` opens the entries where a step has to see an `if`.

[The design](../../../docs/library/matrices-design.md) says why a matrix is a function, how programs keep one, and what comes next.
